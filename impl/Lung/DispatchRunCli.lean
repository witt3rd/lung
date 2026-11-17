import Lean.Data.Json
import Lung.DispatchRun
import LungSpec.PoolEvent
import LungSpec.RunSpecRead
/-! # `lung-dispatch run SPEC.json`: supervise one claimed item

Reads one typed JSON spec, starts the item's work as a worker in a session of its own, renews the item's lease from the first instant (the worker's own preparation is under the lease too), and finishes the item ONCE with the event `LungSpec.PoolEvent.event` composes from the
worker's typed report (the file it was told to write), the numbers it reported about itself and the static facts the spec carries (`base`). The spec's every field is required; a worker that writes no typed report is `workerGone` and finishes nothing (the lease lapses and the queue offers the item
again). Exit 0 when the run closed, 2 for a spec that does not decode. Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchRunCli
open Lean VbmDispatcher

/-- The worker's own numbers, as it printed them (the reading is `LungSpec.RunSpecRead.telemetryOf`). -/
abbrev telemetryOf := LungSpec.RunSpecRead.telemetryOf

/-- Bind the decoded spec (`LungSpec.RunSpecRead.read`) to the supervisor's. `summaryFile` receives the event that was finished with, whatever the store said. -/
def specOf (conn : Lung.PoolQueue.Conn) (j : Json) : Except String Lung.DispatchRun.Spec :=
  match LungSpec.RunSpecRead.read j with
  | .error r => .error r.text
  | .ok d =>
    .ok { conn, queue := d.queue, msg := d.msg, gen := d.gen, lease := d.lease, beatMs := d.beatMs, pollMs := d.pollMs, killAfterMs := d.killAfterMs, deadlineMs := d.deadlineMs,
          command := d.worker.command, cwd := d.worker.cwd, env := d.worker.env, pidFile := d.worker.pidFile, reportFile := d.worker.reportFile, cleanup := pure (),
          finishBody := fun r tj wall => (LungSpec.PoolEvent.event d.base r (telemetryOf tj) wall).compress,
          onFinish := fun body => IO.FS.writeFile d.summaryFile (body ++ "\n") }

def main (conn : Lung.PoolQueue.Conn) (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let some text ← (try pure (some (← IO.FS.readFile path)) catch _ => pure none) | IO.eprintln s!"dispatch: cannot read {path}"; pure 2
    match Json.parse text >>= specOf conn with
    | .error why => IO.eprintln s!"dispatch: {why}"; pure 2
    | .ok sp =>
      -- the summary is written only by a finish: its absence afterwards is how this says the run ended WITHOUT one (a worker that left no typed report, was stopped, or passed the deadline: the machine finishes nothing then and the lease lapses)
      let sumFile := match Json.parse text with | .ok j => (j.getObjValAs? String "summaryFile").toOption | .error _ => none
      if let some f := sumFile then (try IO.FS.removeFile f catch _ => pure ())
      let _ ← Lung.DispatchRun.supervise sp
      if let some f := sumFile then
        unless ← System.FilePath.pathExists f do IO.eprintln s!"dispatch: the run ended without finishing item {sp.msg} (delivery {sp.gen}): its worker left no typed report at {sp.reportFile}, or was stopped or past the deadline; nothing was finished and the lease will lapse"
      pure 0
  | _ => IO.eprintln "usage: lung-dispatch run SPEC.json"; pure 2

end Lung.DispatchRunCli
