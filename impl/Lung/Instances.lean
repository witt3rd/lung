import Lean.Data.Json
import Std.Time
import Lung.Jnl
import Lung.InboxPort
import LungSpec.Heartbeat
import LungSpec.Instances
import LungSpec.InstancesRead
import LungSpec.RoleGuard
import LungSpec.Off
/-! # The instance index (rung-fleet props 5.3, 7.1; decision 0007 addendum A.1)

Every run records where it lives (its journal, its inbox, its role) under `$LUNG_HOME/instances/`. The index lists them with the lock read from the OS
(**running** while a writer holds it, **stopped** after; a stopped or crashed instance stays listed, with its journal) and the liveness state from the heartbeat (below).
`stop` writes a stop request into the instance's inbox (the machine takes it as a cancel, recorded with its reason); `watch` reads a journal
without the lock (an observer never writes). Handler, with a recorded suite (`lung-check`): what an entry says, which id a new run takes, and what `stop`/`retire`/`watch` accept are `LungSpec.Instances`'s. -/
namespace Lung.Instances
open Lean LungSpec.Instances LungSpec.InstancesRead

def home : IO System.FilePath := do
  pure (System.FilePath.mk (LungSpec.RoleGuard.lungHomeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")) / "instances")

/-- Is the owner's off switch set right now (`LungSpec.Off.isOff`: `LUNG_QUEUE=off`, or the file `queue.off` beside the index, in `$LUNG_HOME`)? Read at every model call and every member spawn. -/
def offActive : IO Bool := do
  let home := LungSpec.RoleGuard.lungHomeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  pure (LungSpec.Off.isOff (← IO.getEnv "LUNG_QUEUE") (← (System.FilePath.mk home / "queue.off").pathExists))

/-- Every readable entry of the index (no liveness): the files `LungSpec.InstancesRead.indexFiles` names, read, and what `readEntries` makes of them. -/
def entries (dir : System.FilePath) : IO (Array Instance) := do
  unless ← dir.pathExists do return #[]
  let names := indexFiles ((← Lung.Inbox.sortedEntries dir).toList.map (·.fileName))
  let texts ← names.mapM fun (n : String) => IO.FS.readFile (dir / n)
  pure (readEntries texts).toArray

/-- Record an instance (the same journal path keeps one entry; a journal never takes another's: `LungSpec.Instances.pickId`). -/
def register (dir : System.FilePath) (role journal inbox : String) : IO Instance := do
  IO.FS.createDirAll dir
  let abs : System.FilePath ← try IO.FS.realPath ((System.FilePath.mk journal).parent.getD ".") catch _ => pure "."
  let full := (abs / (System.FilePath.mk journal).fileName.getD journal).toString
  let held ← entries dir
  let some id := pickId role full (fun id => (held.find? (·.id == id)).map (·.journal)) | throw (IO.userError s!"the instance index of {role} is full")
  let i : Instance := { id, role, journal := full, inbox, started := (← IO.monoMsNow) }
  IO.FS.writeFile (dir / indexFile i.id) i.toJson.compress
  pure i

/-- All instances with their state (running or stopped); reads only. -/
def list (dir : System.FilePath) (live : String → IO Bool := Jnl.writerLive) : IO (Array (Instance × Bool)) := do
  let mut out := #[]
  for i in ← entries dir do out := out.push (i, ← live i.journal)
  pure (sortRows out)

/-! ## The heartbeat (decision 0010; the decisions are `LungSpec.Heartbeat`, this is only I/O)

A sidecar thread rewrites `<journal>.beat` every period, so a long model call in the agent loop cannot silence it. `ls` reads the beat and the lock,
and the spec's `state` decides; a member with no readable beat is unknown, which alarms like dead. -/
open LungSpec.Heartbeat

def wallMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
def envMs (k : String) (d : Nat) : IO Nat := do pure (LungSpec.RoleGuard.parseNat (← IO.getEnv k) d)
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
  let prog ← IO.mkRef ((← jr.count), (← wallMs))
  let emit (ended : Bool) : IO Unit := do
    let (c, t) ← prog.get
    let x := mkBeat (← seq.modifyGet fun q => (q, q + 1)) (← wallMs) (← jr.count) c t ended (← jr.head)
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
    pure (i.id, i.journal, ({ beat := ← readBeat i.journal, lockHeld := live, now, owner := ← (dir / retiredFile i.id).pathExists } : View))
  let (rows, code) := report (← bounds) items
  rows.forM IO.println
  pure code.toUInt32

/-- The owner retires a member: the only way a member with no clean end stops alarming. -/
def retire (dir : System.FilePath) (id : String) : IO Bool := do
  let isKnown := known (← list dir).toList id
  if isKnown then IO.FS.writeFile (dir / retiredFile id) ""
  pure isKnown

/-- Ask an instance to stop: an inbox item stamped as the owner's stop (`LungSpec.Provenance.stopStamp`), carrying the reason. Refused for an instance that is not running. -/
def stop (dir : System.FilePath) (id reason : String) (live : String → IO Bool := Jnl.writerLive) : IO (Except String Unit) := do
  match stopPlan (← list dir live).toList id with
  | .error msg => pure (.error msg)
  | .ok inbox =>
    let n ← IO.monoNanosNow
    let _ ← (InboxPort.dirBackend inbox).send (LungSpec.Provenance.stopItemId n) (LungSpec.Provenance.stopText n reason)
    pure (.ok ())

/-- `stop-all`: the owner's stop to every unretired running member whose journal is below `dir` (`LungSpec.Off.stopTargets` names them; each gets the plain `stop`'s owner-stamped
envelope). Returns the ids asked. -/
def stopAll (dir : System.FilePath) (below : String) (live : String → IO Bool := Jnl.writerLive) : IO (List String) := do
  let rows := (← list dir live).toList
  let below ← try IO.FS.realPath below catch _ => pure (System.FilePath.mk below)
  let mut retired : List String := []
  for (i, _) in rows do if ← (dir / retiredFile i.id).pathExists then retired := i.id :: retired
  let ids := (LungSpec.Off.stopTargets below.toString (fun id => retired.contains id) rows).map (·.id)
  for id in ids do let _ ← stop dir id "stop-all" live
  pure ids

/-- The suite: registered instances are listed; running is read from the lock; a stopped one stays listed; stop reaches a running one only. -/
def conformance (live : String → IO Bool := Jnl.writerLive) (quiet := false) : IO Bool := do
  let d : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-instances-{← IO.monoNanosNow}"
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
  ok := (← chk "the stop request is in the inbox" ((← (InboxPort.dirBackend i.inbox).list).any (·.id.startsWith "halt-"))) && ok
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
