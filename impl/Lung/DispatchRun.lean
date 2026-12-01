import LeanJson.Compat
import Std.Time
import Lung.Dispatch
import Lung.PoolQueue
import LungSpec.DispatchRunRead
import LungSpec.DispatchRunWorld
/-! # The run supervisor's ports: the worker as a process, the lease as the queue's renewal

`Lung.Dispatch.driveRun` drives `VbmDispatcher.Run`. This module makes its ports real: the worker is a process started in a session of its own (so stopping it stops everything it started), the clock raises the world's events
(`beat` every period, `deadline` at the run's deadline), the worker's exit is the event `workerReported` when the REPORT FILE it was told to write (`LUNG_REPORT_FILE`: a channel that carries nothing else, written atomically) decodes as the typed report and `workerGone` when it is missing or does not decode (nothing is
read from the worker's words: its stdout and stderr are for people, and go where the supervisor's go), the lease is renewed and the item finished through the queue port, and cleanup is the caller's. It decides nothing: every decision is `Run.step`, `LungSpec.DispatchRunWorld` (the stop's grace, the look at the world, the wait) or `LungSpec.DispatchRunRead` (the report's reading, the clock, the queue's answers, the worker's command line and the signals). The periods, the poll interval and
the grace before a kill are the caller's DATA: no default here. Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchRun
open LeanJson.Compat VbmDispatcher Lung.Dispatch LungSpec.DispatchRunRead LungSpec.DispatchRunWorld

structure Spec where
  conn : Lung.PoolQueue.Conn
  queue : String
  msg : Nat
  gen : Nat
  /-- The lease length in seconds, asked at every renewal. -/
  lease : Nat
  /-- A beat every this many ms; the poll interval; the grace after SIGTERM before SIGKILL (all ms, the host's data). -/
  beatMs : Nat
  pollMs : Nat
  killAfterMs : Nat
  /-- Absolute wall-clock deadline in ms since the epoch; none: no deadline. -/
  deadlineMs : Option Nat
  /-- The worker's command (argv), where it runs, what it adds to its environment, and where its session leader writes its pid. -/
  command : Array String
  cwd : String
  env : Array (String × Option String) := #[]
  pidFile : String
  /-- Where the worker writes its typed report (told to it as `LUNG_REPORT_FILE`). Removed before the worker starts, so an earlier delivery's report is never read as this one's. -/
  reportFile : String
  /-- What cleanup does (the caller's: today the claim's own teardown). -/
  cleanup : IO Unit
  /-- The finish's body, from the worker's report, the last JSON line the worker printed (its own numbers) and the run's wall seconds. Default: the report itself. -/
  finishBody : Report → Option Json → Nat → String := fun r _ _ =>
    let citationJ (c : VbmWork.Citation) : Json := Json.mkObj [("call", c.call), ("span", c.span)]
    let outcomeJ : VbmWork.Outcome → Json
      | .done cs => Json.mkObj [("outcome", "done"), ("citations", Json.arr (cs.map citationJ).toArray)]
      | .doneWithAssumptions as cs => Json.mkObj [("outcome", "done_with_assumptions"), ("assumptions", Json.arr (as.map Json.str).toArray), ("citations", Json.arr (cs.map citationJ).toArray)]
      | .blocked k why cs => Json.mkObj [("outcome", "blocked"), ("kind", k.name), ("reason", why), ("citations", Json.arr (cs.map citationJ).toArray)]
      | .needsClarification q d cs => Json.mkObj [("outcome", "needs_clarification"), ("question", q), ("default", d), ("citations", Json.arr (cs.map citationJ).toArray)]
    (Json.mkObj [("outcome", outcomeJ r.outcome), ("landed", match r.landed with | some s => Json.str s | none => Json.null)]).compress
  /-- Told the body after the finish was attempted (the caller keeps it as evidence). -/
  onFinish : String → IO Unit := fun _ => pure ()
  /-- Told every event of the run as the machine takes it (the telemetry spool's feed; the default tells nobody). -/
  onEvent : RunEvent → IO Unit := fun _ => pure ()

abbrev Child := IO.Process.Child { stdin := .null, stdout := .inherit, stderr := .inherit : IO.Process.StdioConfig }

structure Live where
  child : Child
  lastBeat : IO.Ref Nat
  startMs : Nat
  lastJson : IO.Ref (Option Json)
  exited : IO.Ref Bool
  deadlineFired : IO.Ref Bool

def nowMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

/-- Start the worker in a new session; the session leader writes its pid first, then becomes the worker. -/
def start (sp : Spec) : IO Live := do
  try IO.FS.removeFile sp.reportFile catch _ => pure ()
  let plan := spawnPlan sp.command sp.env sp.pidFile sp.reportFile
  let child ← IO.Process.spawn { cmd := plan.cmd, args := plan.args, cwd := some sp.cwd, env := plan.env, stdin := .null, stdout := .inherit, stderr := .inherit }
  let t0 ← nowMs
  pure { child, lastBeat := ← IO.mkRef t0, startMs := t0, lastJson := ← IO.mkRef none, exited := ← IO.mkRef false, deadlineFired := ← IO.mkRef false }

/-- The typed report the worker wrote (a file that is missing, or does not decode, is no report), and the JSON it was read from (the worker's own numbers ride in it). -/
def readReport (file : String) : IO (Option Report × Option Json) := do
  let (r, j) := reportRead (← (try pure (some (← IO.FS.readFile file)) catch _ => pure none))
  pure (r, j)

/-- Signal the worker's whole session: TERM, then KILL after the grace. -/
def stopSession (sp : Spec) (w : Live) : IO Unit := do
  -- the pid the supervisor itself holds (it spawned the process, and `setsid` makes it the group's leader), never the pid FILE: the file is written by the worker's shell a moment after it starts, and a stop
  -- that arrives before it exists (a deadline under load, a lease lost early) would signal nobody and wait out the whole run (measured: a 6 s worker not stopped by a 0.5 s deadline)
  let pid := pidOf (toString w.child.pid)
  if let some args := termArgs pid then
    let _ ← IO.Process.output { cmd := "kill", args }
  let mut waited := 0
  let mut gone := false
  while !gone do
    let some _ := graceLook sp.killAfterMs waited | break
    match ← w.child.tryWait with
    | some _ => gone := true
    | none => IO.sleep sp.pollMs.toUInt32; waited := graceNext waited sp.pollMs
  if let some _ := hardStop gone then
    if let some args := killNowArgs pid then let _ ← IO.Process.output { cmd := "kill", args }
    let _ ← w.child.wait

/-- The next world event, if one has arrived: the worker's exit, the deadline, a beat; in that order (`worldStep`). -/
def worldEvent (sp : Spec) (w : Live) : IO (Option RunEvent) := do
  let exited ← w.exited.get
  let mut gone := none
  if !exited then
    if let some _ ← w.child.tryWait then gone := some (← readReport sp.reportFile)
  let l := worldLook exited (← w.deadlineFired.get) (← w.lastBeat.get) gone (← nowMs) sp.deadlineMs sp.beatMs
  w.exited.set l.world.exited
  w.deadlineFired.set l.world.fired
  w.lastBeat.set l.world.lastBeat
  if let some j := l.json then w.lastJson.set j
  pure l.event

/-- Wait for a world event (`waitStep`: the answer, or sleep and look again). -/
partial def waitWorld (sp : Spec) (w : Live) : IO (Option RunEvent) := do
  let ev ← worldEvent sp w
  if let some a := waitStep ev (← w.exited.get) then pure a else do IO.sleep sp.pollMs.toUInt32; waitWorld sp w

/-- The same ports, each event they answer with told to `f` first (the answer is handed on unchanged). -/
def observe (f : RunEvent → IO Unit) (p : RunPorts) : RunPorts :=
  let tell (x : IO RunEvent) : IO RunEvent := do let e ← x; f e; pure e
  let tellO (x : IO (Option RunEvent)) : IO (Option RunEvent) := do let e ← x; e.forM f; pure e
  { renew := tell p.renew, stopWorker := tell p.stopWorker, finish := fun r => tell (p.finish r), cleanup := tell p.cleanup, poll := tellO p.poll, wait := tellO p.wait }

/-- The ports over a started worker. -/
def portsOf (sp : Spec) (w : Live) : RunPorts where
  renew := do
    pure (renewEvent (← Lung.PoolQueue.renew sp.conn sp.queue sp.msg sp.gen sp.lease))
  stopWorker := do
    stopSession sp w
    w.exited.set true
    pure .workerStopped
  finish := fun r => do
    let body := sp.finishBody r (← w.lastJson.get) (wallSeconds (← nowMs) w.startMs)
    let ev := finishEvent (← Lung.PoolQueue.finish sp.conn sp.queue sp.msg sp.gen body)
    sp.onFinish body
    pure ev
  cleanup := do sp.cleanup; pure .cleaned
  poll := worldEvent sp w
  wait := waitWorld sp w

/-- Emit a non-beat `RunEvent` JSON line with delivery ids to stderr (`LungSpec.DispatchRunRead.runEventLine`). -/
def emitRunEventLine (sp : Spec) (e : RunEvent) : IO Unit := do
  if let some line := runEventLine (← nowMs) sp.queue sp.msg sp.gen e then
    IO.eprintln line

/-- Supervise one claimed item to the end: start the worker and drive the run machine. -/
def supervise (sp : Spec) : IO RunPhase := do
  let w ← start sp
  let emit := fun e => do emitRunEventLine sp e; sp.onEvent e
  superviseRun (observe emit (portsOf sp w))

end Lung.DispatchRun
