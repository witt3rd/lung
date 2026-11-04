import Lean
import Lung.Jnl
import Lung.InboxPort
import LungSpec.Heartbeat
/-! # The instance index (rung-fleet props 5.3, 7.1; decision 0007 addendum A.1)

Every run records where it lives (its journal, its inbox, its role) under `$LUNG_HOME/instances/`. The index lists them with the lock read from the OS
(**running** while a writer holds it, **stopped** after; a stopped or crashed instance stays listed, with its journal) and the liveness state from the heartbeat (below).
`stop` writes a stop request into the instance's inbox (the machine takes it as a cancel, recorded with its reason); `watch` reads a journal
without the lock (an observer never writes). Handler, with a recorded suite (`lung-check`). -/
namespace Lung.Instances
open Lean

structure Instance where
  id : String
  role : String
  journal : String
  inbox : String
  started : Nat
  deriving Repr, Inhabited

def home : IO System.FilePath := do
  pure (System.FilePath.mk ((← IO.getEnv "LUNG_HOME").getD (((← IO.getEnv "HOME").getD ".") ++ "/.lung")) / "instances")

def Instance.toJson (i : Instance) : Json :=
  Json.mkObj [("id", i.id), ("role", i.role), ("journal", i.journal), ("inbox", i.inbox), ("started", i.started)]

def Instance.ofJson (j : Json) : Option Instance := do
  some { id := ← (j.getObjVal? "id").toOption.bind (·.getStr?.toOption), role := ← (j.getObjVal? "role").toOption.bind (·.getStr?.toOption),
         journal := ← (j.getObjVal? "journal").toOption.bind (·.getStr?.toOption), inbox := ← (j.getObjVal? "inbox").toOption.bind (·.getStr?.toOption),
         started := (← (j.getObjVal? "started").toOption.bind (·.getNat?.toOption)) }

/-- Record an instance (the same journal path keeps one entry: its id is derived from the path). -/
def register (dir : System.FilePath) (role journal inbox : String) : IO Instance := do
  IO.FS.createDirAll dir
  let abs : System.FilePath ← try IO.FS.realPath ((System.FilePath.mk journal).parent.getD ".") catch _ => pure "."
  let full := (abs / (System.FilePath.mk journal).fileName.getD journal).toString
  let i : Instance := { id := s!"{role}-{(hash full).toNat % 100000}", role, journal := full, inbox, started := (← IO.monoMsNow) }
  IO.FS.writeFile (dir / s!"{i.id}.json") i.toJson.compress
  pure i

/-- All instances with their state (running or stopped); reads only. -/
def list (dir : System.FilePath) (live : String → IO Bool := Jnl.writerLive) : IO (Array (Instance × Bool)) := do
  unless ← dir.pathExists do return #[]
  let mut out := #[]
  for en in ← dir.readDir do
    if en.fileName.endsWith ".json" then
      if let .ok j := Json.parse (← IO.FS.readFile en.path) then
        if let some i := Instance.ofJson j then out := out.push (i, ← live i.journal)
  pure (out.qsort fun a b => a.1.id < b.1.id)

/-! ## The heartbeat (decision 0010; the decisions are `LungSpec.Heartbeat`, this is only I/O)

A sidecar thread rewrites `<journal>.beat` every period, so a long model call in the agent loop cannot silence it. `ls` reads the beat and the lock,
and the spec's `state` decides; a member with no readable beat is unknown, which alarms like dead. -/
open LungSpec.Heartbeat

def wallMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
def envMs (k : String) (d : Nat) : IO Nat := do pure (((← IO.getEnv k).bind String.toNat?).getD d)
def bounds : IO Bounds := do pure { deadAfter := ← envMs "LUNG_DEAD_MS" 30000, stallAfter := ← envMs "LUNG_STALL_MS" 600000 }

/-- The beat a journal's writer last wrote; none when absent or unreadable. -/
def readBeat (journal : String) : IO (Option Beat) := do
  try pure (Beat.parse (← IO.FS.readFile (journal ++ ".beat"))) catch _ => pure none

/-- Set when the process is leaving, by any road: the sidecar then ends (a dedicated thread would otherwise keep a failed process alive, beating). -/
initialize leaving : IO.Ref Bool ← IO.mkRef false

/-- Start the sidecar for a journal this process holds; returns what to call on a clean exit (stop the thread, write the final `ended` beat).
A process that dies never calls it, which is what makes `ended` mean something. -/
def startBeat (jr : Jnl.Journal) (journal : String) : IO (IO Unit) := do
  let period ← envMs "LUNG_BEAT_MS" 10000
  let seq ← IO.mkRef 0
  let prog ← IO.mkRef ((← jr.count.get), (← wallMs))
  let emit (ended : Bool) : IO Unit := do
    let (c, t) ← prog.get
    let x := mkBeat (← seq.modifyGet fun q => (q, q + 1)) (← wallMs) (← jr.count.get) c t ended (← jr.head)
    prog.set (x.count, x.progressAt)
    IO.FS.writeFile (journal ++ ".beat.tmp") (x.render ++ "\n")
    IO.FS.rename (journal ++ ".beat.tmp") (journal ++ ".beat")
  emit false
  let task ← IO.asTask (prio := .dedicated) do
    let mut waited := 0
    while !(← leaving.get) do
      IO.sleep 100
      waited := waited + 100
      if waited ≥ period then
        waited := 0
        try emit false catch _ => pure ()      -- a beat that cannot be written goes stale: that is the truth
  pure do leaving.set true; let _ ← IO.wait task; emit true

/-- `ls`: one row per member, the spec's state for each, exit 1 if any alarms (dead, stalled or unknown, and not retired). -/
def lsRows (dir : System.FilePath) : IO UInt32 := do
  let now ← wallMs
  let items ← (← list dir).toList.mapM fun (i, live) => do
    pure (i.id, i.journal, ({ beat := ← readBeat i.journal, lockHeld := live, now, owner := ← (dir / s!"{i.id}.retired").pathExists } : View))
  let (rows, code) := report (← bounds) items
  rows.forM IO.println
  pure code.toUInt32

/-- The owner retires a member: the only way a member with no clean end stops alarming. -/
def retire (dir : System.FilePath) (id : String) : IO Bool := do
  let known := (← list dir).any (·.1.id == id)
  if known then IO.FS.writeFile (dir / s!"{id}.retired") ""
  pure known

/-- Ask an instance to stop: an inbox item whose id says so, carrying the reason. Refused for an instance that is not running. -/
def stop (dir : System.FilePath) (id reason : String) (live : String → IO Bool := Jnl.writerLive) : IO (Except String Unit) := do
  match (← list dir live).find? (·.1.id == id) with
  | none => pure (.error s!"no instance {id}")
  | some (_, false) => pure (.error s!"{id} is not running")
  | some (i, true) =>
    let ib := InboxPort.dirBackend i.inbox
    let _ ← ib.send (LungSpec.stopId (← IO.monoNanosNow)) reason
    pure (.ok ())

/-- The suite: registered instances are listed; running is read from the lock; a stopped one stays listed; stop reaches a running one only. -/
def conformance (live : String → IO Bool := Jnl.writerLive) (quiet := false) : IO Bool := do
  let d : System.FilePath := s!"/tmp/lung-instances-{← IO.monoNanosNow}"
  let jp := s!"{d}/a.journal"
  IO.FS.createDirAll d
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c || quiet do IO.eprintln s!"[instances conformance] FAILED: {what}"
    pure c
  let i ← register (d / "idx") "solo" jp s!"{jp}.inbox"
  ok := (← chk "a registered instance is listed" ((← list (d / "idx") live).size == 1)) && ok
  ok := (← chk "no writer: stopped" ((← list (d / "idx") live)[0]!.2 == false)) && ok
  ok := (← chk "stop is refused for a stopped instance" (match ← stop (d / "idx") i.id "x" live with | .error _ => true | .ok _ => false)) && ok
  let b ← Jnl.fileLogFenced jp
  b.acquire
  ok := (← chk "a held lock reads as running" ((← list (d / "idx") live)[0]!.2 == true)) && ok
  ok := (← chk "stop reaches a running instance" (match ← stop (d / "idx") i.id "enough" live with | .ok _ => true | .error _ => false)) && ok
  ok := (← chk "the stop request is in the inbox" ((← (InboxPort.dirBackend i.inbox).list).any (·.id.startsWith "stop-"))) && ok
  b.release
  ok := (← chk "after release it is stopped again, and still listed" ((← list (d / "idx") live)[0]!.2 == false)) && ok
  ok := (← chk "an unknown id is refused" (match ← stop (d / "idx") "nope" "x" live with | .error _ => true | .ok _ => false)) && ok
  pure ok

def selfTest : IO UInt32 := do
  let good ← conformance
  let blind ← conformance (fun _ => pure false) (quiet := true)      -- an index that cannot see a live writer must be rejected
  if blind then IO.eprintln "instances conformance: the suite accepted an index blind to live writers (it cannot fail)"; return 1
  if good then IO.println "instances conformance: the index lists, reads liveness from the lock, keeps stopped instances, and stop reaches only running ones: ok"; return 0
  return 1

end Lung.Instances
