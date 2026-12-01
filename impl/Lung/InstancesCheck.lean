import Lung.Instances
import Std.Data.HashMap
/-! # Instance index boundary and FS conformance checks -/
namespace Lung.InstancesCheck

/-- Two journal paths (in `d`) whose hashes fall in the same bucket of the index, found by search (the hash is Lean's own: deterministic). -/
def collidingPair (d : System.FilePath) : IO (String × String) := do
  let abs ← IO.FS.realPath d
  let mut seen : Std.HashMap Nat String := {}
  for i in [0:20000] do
    let p := (abs / s!"j{i}.journal").toString
    let b := (hash p).toNat % 100000
    match seen[b]? with
    | some q => return (q, p)
    | none => seen := seen.insert b p
  throw (IO.userError "no colliding pair found")

/-- The suite: registered instances are listed; running is read from the lock; a stopped one stays listed; stop reaches a running one only. -/
def conformance (live : String → IO Bool := Lung.Jnl.writerLive) (quiet := false) : IO Bool := do
  let d : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-instances-{← IO.monoNanosNow}"
  let jp := s!"{d}/a.journal"
  IO.FS.createDirAll d
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c || quiet do IO.eprintln s!"[instances conformance] FAILED: {what}"
    pure c
  let i ← Lung.Instances.register (d / "idx") "solo" jp s!"{jp}.inbox"
  ok := (← chk "a registered instance is listed" ((← Lung.Instances.list (d / "idx") live).size == 1)) && ok
  ok := (← chk "no writer: stopped" ((← Lung.Instances.list (d / "idx") live)[0]!.2 == false)) && ok
  ok := (← chk "stop is refused for a stopped instance" (match ← Lung.Instances.stop (d / "idx") i.id "x" live with | .error _ => true | .ok _ => false)) && ok
  let b ← Lung.Jnl.fileLogFenced jp
  b.acquire
  ok := (← chk "a held lock reads as running" ((← Lung.Instances.list (d / "idx") live)[0]!.2 == true)) && ok
  ok := (← chk "stop reaches a running instance" (match ← Lung.Instances.stop (d / "idx") i.id "enough" live with | .ok _ => true | .error _ => false)) && ok
  ok := (← chk "the stop request is in the inbox" ((← (Lung.InboxPort.dirBackend i.inbox).list).any (·.id.startsWith "halt-"))) && ok
  b.release
  ok := (← chk "after release it is stopped again, and still listed" ((← Lung.Instances.list (d / "idx") live)[0]!.2 == false)) && ok
  ok := (← chk "an unknown id is refused" (match ← Lung.Instances.stop (d / "idx") "nope" "x" live with | .error _ => true | .ok _ => false)) && ok
  pure ok

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[instances check] FAILED: {what}"
    pure c
  let d : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-instcheck-{← IO.monoNanosNow}"
  IO.FS.createDirAll d
  let (p, q) ← collidingPair d
  let idx := d / "idx"
  let a ← Lung.Instances.register idx "solo" p s!"{p}.inbox"
  let b ← Lung.Instances.register idx "solo" q s!"{q}.inbox"
  let rows ← Lung.Instances.list idx (fun _ => pure false)
  ok := (← chk "two journals whose hashes collide are two entries (neither overwrites the other)" (rows.size == 2 && a.id != b.id)) && ok
  ok := (← chk "both journals are listed" (rows.any (·.1.journal == p) && rows.any (·.1.journal == q))) && ok
  let a2 ← Lung.Instances.register idx "solo" p s!"{p}.inbox"
  ok := (← chk "registering the same journal again keeps its one entry and its id" ((← Lung.Instances.list idx (fun _ => pure false)).size == 2 && a2.id == a.id)) && ok
  let good ← conformance
  let blind ← conformance (fun _ => pure false) (quiet := true)      -- an index that cannot see a live writer must be rejected
  if blind then IO.eprintln "instances conformance: the suite accepted an index blind to live writers (it cannot fail)"; ok := false
  if good then IO.println "instances conformance: the index lists, reads liveness from the lock, keeps stopped instances, and stop reaches only running ones: ok" else ok := false
  IO.println s!"[instances check] ids {a.id} {b.id}: {if ok then "ok" else "FAILED"}"
  return if ok then 0 else 1

end Lung.InstancesCheck
