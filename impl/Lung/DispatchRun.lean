import Lean.Data.Json
import Std.Time
import VbmDispatcherWire
import Lung.Dispatch
import Lung.PoolQueue
/-! # The run supervisor's ports: the worker as a process, the lease as the queue's renewal

`Lung.Dispatch.driveRun` drives `VbmDispatcher.Run`. This module makes its ports real: the worker is a process started in a session of its own (so stopping it stops everything it started), the clock raises the world's events
(`beat` every period, `deadline` at the run's deadline), the worker's exit is the event `workerReported` when its last stdout line decodes as the typed report and `workerGone` when it does not (nothing is read from the worker's words:
a line that is not the typed report is no report), the lease is renewed and the item finished through the queue port, and cleanup is the caller's. It decides nothing: every decision is `Run.step`. The periods, the poll interval and
the grace before a kill are the caller's DATA: no default here. Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchRun
open Lean VbmDispatcher Lung.Dispatch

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
  /-- What cleanup does (the caller's: today the claim's own teardown). -/
  cleanup : IO Unit
  /-- The finish's body, from the worker's report, the last JSON line the worker printed (its own numbers) and the run's wall seconds. Default: the report itself. -/
  finishBody : Report → Option Json → Nat → String := fun r _ _ => (VbmDispatcher.Wire.reportJ r).compress
  /-- Told the body after the finish was attempted (the caller keeps it as evidence). -/
  onFinish : String → IO Unit := fun _ => pure ()

abbrev Child := IO.Process.Child { stdin := .null, stdout := .piped, stderr := .inherit : IO.Process.StdioConfig }

structure Live where
  child : Child
  out : Task (Except IO.Error String)
  lastBeat : IO.Ref Nat
  startMs : Nat
  lastJson : IO.Ref (Option Json)
  exited : IO.Ref Bool
  deadlineFired : IO.Ref Bool

def nowMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

/-- Start the worker in a new session; the session leader writes its pid first, then becomes the worker. -/
def start (sp : Spec) : IO Live := do
  let child ← IO.Process.spawn { cmd := "setsid", args := #["sh", "-c", "echo $$ > \"$1\"; shift; exec \"$@\"", "sh", sp.pidFile] ++ sp.command, cwd := some sp.cwd, env := sp.env,
                                  stdin := .null, stdout := .piped, stderr := .inherit }
  let out ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let t0 ← nowMs
  pure { child, out, lastBeat := ← IO.mkRef t0, startMs := t0, lastJson := ← IO.mkRef none, exited := ← IO.mkRef false, deadlineFired := ← IO.mkRef false }

/-- The worker's last non-empty stdout line, as the typed report (a line that does not decode is no report). -/
def reportOfOutput (text : String) : Option Report :=
  match ((text.splitOn "\n").filter (· ≠ "")).getLast? with
  | none => none
  | some l => (Json.parse l >>= VbmDispatcher.Wire.reportOf).toOption

/-- Signal the worker's whole session: TERM, then KILL after the grace. -/
def stopSession (sp : Spec) (w : Live) : IO Unit := do
  let pid := ((← (try IO.FS.readFile sp.pidFile catch _ => pure "")).trimAscii.toString)
  unless pid.isEmpty do
    let _ ← IO.Process.output { cmd := "kill", args := #["-TERM", "--", s!"-{pid}"] }
  let mut waited := 0
  let mut gone := false
  while !gone && waited < sp.killAfterMs do
    match ← w.child.tryWait with
    | some _ => gone := true
    | none => IO.sleep sp.pollMs.toUInt32; waited := waited + sp.pollMs
  unless gone do
    unless pid.isEmpty do let _ ← IO.Process.output { cmd := "kill", args := #["-KILL", "--", s!"-{pid}"] }
    let _ ← w.child.wait

/-- The next world event, if one has arrived: the worker's exit, the deadline, a beat; in that order. -/
def worldEvent (sp : Spec) (w : Live) : IO (Option RunEvent) := do
  if (← w.exited.get) then return none
  match ← w.child.tryWait with
  | some _ =>
    w.exited.set true
    let text ← match ← IO.wait w.out with | .ok t => pure t | .error _ => pure ""
    w.lastJson.set (match ((text.splitOn "\n").filter (· ≠ "")).getLast? with | some l => (Json.parse l).toOption | none => none)
    pure (some (match reportOfOutput text with | some r => .workerReported r | none => .workerGone))
  | none =>
    let now ← nowMs
    match sp.deadlineMs with
    | some d => if now ≥ d && !(← w.deadlineFired.get) then w.deadlineFired.set true; return some .deadline
    | none => pure ()
    if now - (← w.lastBeat.get) ≥ sp.beatMs then w.lastBeat.set now; return some .beat
    pure none

partial def waitWorld (sp : Spec) (w : Live) : IO (Option RunEvent) := do
  match ← worldEvent sp w with
  | some e => pure (some e)
  | none => if (← w.exited.get) then pure none else do IO.sleep sp.pollMs.toUInt32; waitWorld sp w

/-- The ports over a started worker. -/
def portsOf (sp : Spec) (w : Live) : RunPorts where
  renew := do
    match ← Lung.PoolQueue.renew sp.conn sp.queue sp.msg sp.gen sp.lease with
    | .ok true => pure .renewed
    | .ok false => pure .renewRefused
    | .error _ => pure .renewUnreachable
  stopWorker := do
    stopSession sp w
    w.exited.set true
    pure .workerStopped
  finish := fun r => do
    let body := sp.finishBody r (← w.lastJson.get) (((← nowMs) - w.startMs) / 1000)
    let ev ← match ← Lung.PoolQueue.finish sp.conn sp.queue sp.msg sp.gen body with
      | .ok true => pure RunEvent.finished
      | .ok false => pure RunEvent.finishRefused
      | .error _ => pure RunEvent.finishUnreachable
    sp.onFinish body
    pure ev
  cleanup := do sp.cleanup; pure .cleaned
  poll := worldEvent sp w
  wait := waitWorld sp w

/-- Supervise one claimed item to the end: start the worker and drive the run machine. -/
def supervise (sp : Spec) : IO RunPhase := do
  let w ← start sp
  superviseRun (portsOf sp w)

end Lung.DispatchRun
