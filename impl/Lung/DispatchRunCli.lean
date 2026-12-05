import LeanJson.Compat
import Lung.DispatchRun
import LungSpec.PoolEvent
import LungSpec.DispatchRunCliRead
import LungSpec.RunSpecRead
/-! # `lung-dispatch run SPEC.json`: supervise one claimed item

Reads one typed JSON spec, starts the item's work as a worker in a session of its own, renews the item's lease from the first instant (the worker's own preparation is under the lease too), and finishes the item ONCE with the event `LungSpec.PoolEvent.event` composes from the
worker's typed report (the file it was told to write), the numbers it reported about itself and the static facts the spec carries (`base`). The spec's every field is required; a worker that writes no typed report is `workerGone` and finishes nothing (the lease lapses and the queue offers the item
again). Exit 0 when the run closed, 2 for a spec that does not decode. Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchRunCli
open LeanJson.Compat VbmDispatcher

def main (conn : Lung.PoolQueue.Conn) (args : List String) (onEvent : RunEvent → IO Unit := fun _ => pure ()) : IO UInt32 :=
  LungSpec.DispatchRunCliRead.runM args
    (fun path => try pure (some (← IO.FS.readFile path)) catch _ => pure none)
    -- the summary is written only by a finish: its absence afterwards is how this says the run ended WITHOUT one (a worker that left no typed report, was stopped, or passed the deadline: the machine finishes nothing then and the lease lapses)
    (fun path => try IO.FS.removeFile path catch _ => pure ())
    (fun d => do
      let sp : Lung.DispatchRun.Spec :=
        LungSpec.DispatchRunCliRead.bindSpec d (fun p s => IO.FS.writeFile p s)
          fun queue msg gen lease beatMs pollMs killAfterMs deadlineMs command cwd env pidFile reportFile finishBody onFinish =>
            { conn, onEvent, queue, msg, gen, lease, beatMs, pollMs, killAfterMs, deadlineMs,
              command, cwd, env, pidFile, reportFile, cleanup := pure (), finishBody, onFinish }
      let _ ← Lung.DispatchRun.supervise sp)
    (fun path => System.FilePath.pathExists path)
    IO.eprintln

end Lung.DispatchRunCli
