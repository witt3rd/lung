import Lean.Data.Json
import Lung.DispatchRun
import LungSpec.PoolEvent
/-! # `lung-dispatch run SPEC.json`: supervise one claimed item

Reads one typed JSON spec, starts the item's work as a worker in a session of its own, renews the item's lease from the first instant (the worker's own preparation is under the lease too), and finishes the item ONCE with the event `LungSpec.PoolEvent.event` composes from the
worker's typed report (the file it was told to write), the numbers it reported about itself and the static facts the spec carries (`base`). The spec's every field is required; a worker that writes no typed report is `workerGone` and finishes nothing (the lease lapses and the queue offers the item
again). Exit 0 when the run closed, 2 for a spec that does not decode. Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.DispatchRunCli
open Lean VbmDispatcher

private def req (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with | .ok v => .ok v | .error _ => .error s!"the run spec has no {k}"
private def nat (j : Json) (k : String) : Except String Nat := do
  match (← req j k).getNat? with | .ok n => pure n | .error _ => throw s!"the run spec's {k} is not a whole number"
private def str (j : Json) (k : String) : Except String String := do
  match (← req j k).getStr? with | .ok s => pure s | .error _ => throw s!"the run spec's {k} is not a string"
private def strs (j : Json) (k : String) : Except String (Array String) := do
  match (← req j k).getArr? with
  | .ok a => a.mapM fun x => match x.getStr? with | .ok s => pure s | .error _ => throw s!"the run spec's {k} holds a non-string"
  | .error _ => throw s!"the run spec's {k} is not a list"

/-- The worker's own numbers, as it printed them: a field it did not print is none. -/
def telemetryOf (j : Option Json) : LungSpec.PoolEvent.Telemetry :=
  match j with
  | none => {}
  | some j =>
    let n (k : String) : Option Nat := match j.getObjVal? k with | .ok v => v.getNat?.toOption | .error _ => none
    { spent := n "spent", rounds := n "rounds", calls := n "calls", promptTokens := n "promptTokens", cachedTokens := n "cachedTokens",
      commit := match j.getObjVal? "commit" with | .ok (.str s) => some s | _ => none }

/-- Decode the spec into the supervisor's. `summaryFile` receives the event that was finished with, whatever the store said. -/
def specOf (conn : Lung.PoolQueue.Conn) (j : Json) : Except String Lung.DispatchRun.Spec := do
  let w ← req j "worker"
  let env ← match (← req w "env").getObj? with
    | .ok o => o.toList.toArray.mapM fun (k, v) => match v with
        | .str s => pure (k, some s) | .null => pure (k, none) | _ => throw s!"the worker's environment variable {k} is neither a string nor null"
    | .error _ => throw "the worker's env is not an object"
  let base ← req j "base"
  let summary ← str j "summaryFile"
  pure { conn, queue := ← str j "queue", msg := ← nat j "msg", gen := ← nat j "gen", lease := ← nat j "lease", beatMs := ← nat j "beatMs", pollMs := ← nat j "pollMs",
         killAfterMs := ← nat j "killAfterMs", deadlineMs := (match j.getObjVal? "deadlineMs" with | .ok v => v.getNat?.toOption | .error _ => none),
         command := ← strs w "command", cwd := ← str w "cwd", env, pidFile := ← str w "pidFile", reportFile := ← str w "reportFile", cleanup := pure (),
         finishBody := fun r tj wall => (LungSpec.PoolEvent.event base r (telemetryOf tj) wall).compress,
         onFinish := fun body => IO.FS.writeFile summary (body ++ "\n") }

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
