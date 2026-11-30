import LeanJson.Compat
import Lung.DispatchRun
import LungSpec.JsonBridge
import LungSpec.PoolEvent
import LungSpec.DispatchRunCliRead
import LungSpec.RunSpecRead
/-! # `lung-dispatch run SPEC.json`: supervise one claimed item

Reads one typed JSON spec, starts the item's work as a worker in a session of its own, renews the item's lease from the first instant (the worker's own preparation is under the lease too), and finishes the item ONCE with the event `LungSpec.PoolEvent.event` composes from the
worker's typed report (the file it was told to write), the numbers it reported about itself and the static facts the spec carries (`base`). The spec's every field is required; a worker that writes no typed report is `workerGone` and finishes nothing (the lease lapses and the queue offers the item
again). Exit 0 when the run closed, 2 for a spec that does not decode. Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchRunCli
open LeanJson.Compat VbmDispatcher

/-- The worker's own numbers, as it printed them (the reading is `LungSpec.RunSpecRead.telemetryOf`). -/
abbrev telemetryOf := LungSpec.RunSpecRead.telemetryOf

/-- Bind the decoded spec (`LungSpec.RunSpecRead.read`) to the supervisor's. `summaryFile` receives the event that was finished with, whatever the store said. -/
def bind (conn : Lung.PoolQueue.Conn) (d : LungSpec.RunSpecRead.RunSpec) (onEvent : RunEvent → IO Unit := fun _ => pure ()) : Lung.DispatchRun.Spec :=
  { conn, onEvent, queue := d.queue, msg := d.msg, gen := d.gen, lease := d.lease, beatMs := d.beatMs, pollMs := d.pollMs, killAfterMs := d.killAfterMs, deadlineMs := d.deadlineMs,
    command := d.worker.command, cwd := d.worker.cwd, env := d.worker.env, pidFile := d.worker.pidFile, reportFile := d.worker.reportFile, cleanup := pure (),
    finishBody := fun r tj wall => (LungSpec.RunSpecRead.eventOf d.base r (tj.map LungSpec.JsonBridge.ofLean) wall).compress,
    onFinish := fun body => IO.FS.writeFile d.summaryFile (body ++ "\n") }

def specOf (conn : Lung.PoolQueue.Conn) (j : Json) : Except String Lung.DispatchRun.Spec :=
  match LungSpec.RunSpecRead.read j with
  | .error r => .error r.text
  | .ok d => .ok (bind conn d)

def main (conn : Lung.PoolQueue.Conn) (args : List String) (onEvent : RunEvent → IO Unit := fun _ => pure ()) : IO UInt32 := do
  match args with
  | [path] =>
    let some text ← (try pure (some (← IO.FS.readFile path)) catch _ => pure none) | IO.eprintln (LungSpec.DispatchRunCliRead.unreadable path); pure LungSpec.DispatchRunCliRead.exitRefused
    match LungSpec.DispatchRunCliRead.readText text with
    | .error why => IO.eprintln (LungSpec.DispatchRunCliRead.refused why); pure LungSpec.DispatchRunCliRead.exitRefused
    | .ok d =>
      -- the summary is written only by a finish: its absence afterwards is how this says the run ended WITHOUT one (a worker that left no typed report, was stopped, or passed the deadline: the machine finishes nothing then and the lease lapses)
      try IO.FS.removeFile d.summaryFile catch _ => pure ()
      let _ ← Lung.DispatchRun.supervise (bind conn d onEvent)
      unless ← System.FilePath.pathExists d.summaryFile do IO.eprintln (LungSpec.DispatchRunCliRead.endedWithout d.msg d.gen d.worker.reportFile)
      pure LungSpec.DispatchRunCliRead.exitClosed
  | _ => IO.eprintln LungSpec.DispatchRunCliRead.usage; pure LungSpec.DispatchRunCliRead.exitRefused

end Lung.DispatchRunCli
