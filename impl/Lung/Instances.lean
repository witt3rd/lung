import Lean
import Lung.Jnl
import Lung.InboxPort
/-! # The instance index (rung-fleet props 5.3, 7.1; decision 0007 addendum A.1)

Every run records where it lives (its journal, its inbox, its role) under `$LUNG_HOME/instances/`. The index lists them with a state read from the
OS lock on the journal: **running** while a writer holds it, **stopped** after (a stopped or crashed instance stays listed, with its journal).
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

/-- Ask an instance to stop: an inbox item whose id says so, carrying the reason. Refused for an instance that is not running. -/
def stop (dir : System.FilePath) (id reason : String) (live : String → IO Bool := Jnl.writerLive) : IO (Except String Unit) := do
  match (← list dir live).find? (·.1.id == id) with
  | none => pure (.error s!"no instance {id}")
  | some (_, false) => pure (.error s!"{id} is not running")
  | some (i, true) =>
    let ib := InboxPort.dirBackend i.inbox
    let _ ← ib.send s!"stop-{← IO.monoNanosNow}" reason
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
