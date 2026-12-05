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
  /-- The finish's body, from the worker's report, the last JSON line the worker printed (its own numbers) and the run's wall seconds. Default: the report itself (`LungSpec.DispatchRunRead.defaultFinishBody`). -/
  finishBody : Report → Option Json → Nat → String := defaultFinishBody
  /-- Told the body after the finish was attempted (the caller keeps it as evidence). -/
  onFinish : String → IO Unit := fun _ => pure ()
  /-- Told every event of the run as the machine takes it (the telemetry spool's feed; the default tells nobody). -/
  onEvent : RunEvent → IO Unit := fun _ => pure ()

abbrev Child := IO.Process.Child workerStdio

abbrev Live := LiveState Child IO.Ref

private def ioHooks : DispatchHooks IO IO.Process.Child IO.Ref IO.Process.Output UInt32 where
  removeFile := IO.FS.removeFile
  spawn := IO.Process.spawn
  now := Std.Time.Timestamp.now
  mkRef := fun x => IO.mkRef x
  getRef := ST.Ref.get
  setRef := ST.Ref.set
  readFile := IO.FS.readFile
  childPid := fun c => toString c.pid
  runOutput := IO.Process.output
  tryWait := fun c => c.tryWait
  waitChild := fun c => c.wait
  sleep := fun ms => IO.sleep ms
  eprintln := IO.eprintln

private def cfgOf (sp : Spec) : DispatchCfg IO Lung.PoolQueue.Err where
  renew := Lung.PoolQueue.renew sp.conn
  finish := Lung.PoolQueue.finish sp.conn
  queue := sp.queue
  msg := sp.msg
  gen := sp.gen
  lease := sp.lease
  beatMs := sp.beatMs
  pollMs := sp.pollMs
  killAfterMs := sp.killAfterMs
  deadlineMs := sp.deadlineMs
  command := sp.command
  cwd := sp.cwd
  env := sp.env
  pidFile := sp.pidFile
  reportFile := sp.reportFile
  cleanup := sp.cleanup
  finishBody := sp.finishBody
  onFinish := sp.onFinish
  onEvent := sp.onEvent

def nowMs : IO Nat := nowMsM Std.Time.Timestamp.now

/-- Start the worker in a new session; the session leader writes its pid first, then becomes the worker. -/
def start (sp : Spec) : IO Live :=
  dispatchStartM ioHooks (cfgOf sp)

/-- The typed report the worker wrote (a file that is missing, or does not decode, is no report), and the JSON it was read from (the worker's own numbers ride in it). -/
def readReport (file : String) : IO (Option Report × Option Json) :=
  readReportFromM IO.FS.readFile file

/-- Signal the worker's whole session: TERM, then KILL after the grace. -/
def stopSession (sp : Spec) (w : Live) : IO Unit :=
  -- the pid the supervisor itself holds (it spawned the process, and `setsid` makes it the group's leader), never the pid FILE: the file is written by the worker's shell a moment after it starts, and a stop
  -- that arrives before it exists (a deadline under load, a lease lost early) would signal nobody and wait out the whole run (measured: a 6 s worker not stopped by a 0.5 s deadline)
  dispatchStopSessionM ioHooks (cfgOf sp) w

/-- The next world event, if one has arrived: the worker's exit, the deadline, a beat; in that order (`worldStep`). -/
def worldEvent (sp : Spec) (w : Live) : IO (Option RunEvent) :=
  dispatchWorldEventM ioHooks (cfgOf sp) w

/-- Wait for a world event (`waitWorldLiveM`: the answer, or sleep and look again). -/
def waitWorld (sp : Spec) (w : Live) : IO (Option RunEvent) :=
  dispatchWaitWorldM ioHooks (cfgOf sp) w

/-- The same ports, each event they answer with told to `f` first (the answer is handed on unchanged). -/
abbrev observe : (RunEvent → IO Unit) → RunPorts → RunPorts := observeRunPortsM

/-- The effect callbacks over a started worker. -/
def envOf (sp : Spec) (w : Live) : RunPortsEnv IO Lung.PoolQueue.Err :=
  dispatchEnvOfM ioHooks (cfgOf sp) w

/-- The ports over a started worker. -/
def portsOf (sp : Spec) (w : Live) : RunPorts := portsOfM (envOf sp w)

/-- Emit a non-beat `RunEvent` JSON line with delivery ids to stderr (`LungSpec.DispatchRunRead.runEventLine`). -/
def emitRunEventLine (sp : Spec) (e : RunEvent) : IO Unit :=
  dispatchEmitRunEventLineM ioHooks (cfgOf sp) e

/-- Supervise one claimed item to the end: start the worker and drive the run machine. -/
def supervise (sp : Spec) : IO RunPhase :=
  dispatchSuperviseM ioHooks (throw (IO.userError "the run asked for more than one action at once")) (cfgOf sp)

end Lung.DispatchRun
