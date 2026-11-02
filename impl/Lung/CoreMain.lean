import Lung.Interp
import Lung.Models
import Lung.Instructions
import Lung.Jnl
/-! `lung-core`: the interpreter over the proved machine, as an executable (decision 0007). One agent, one prompt, the Python
tool; no journal yet (the journal and recovery move onto the machine's effects next). Feature-flagged by being a separate
binary: `lung-agent` is unchanged. -/
open LungSpec LungSpec.System Lean

def sysText : String :=
  "You work by calling the `python` tool, which runs Python in a sandbox (your files are the working directory; the rest of the " ++
  "machine is read-only and there is no network) and returns its stdout, the value of its last expression and any error. " ++
  "Variables persist between calls. Helpers are predefined: read(path), write(path, content), edit(path, old, new), grep, find, ls, " ++
  "sh(cmd). Keep each call small. You may call several tools in one reply. When the task is done, answer in plain text.\n\n"

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--selftest" then return ← Lung.Jnl.selfTest
  let prompt := args.headD "Reply with exactly one word: pong."
  let base := (← IO.getEnv "LUNG_BASE_URL").getD "https://openrouter.ai/api/v1"
  let route ← Lung.Models.resolve (← Lung.Models.thisKind)
  let key := (← IO.getEnv "LUNG_API_KEY").getD ((← IO.getEnv "OPENROUTER_API_KEY").getD "")
  IO.eprintln s!"[model] {route.describe}"
  let lim ← Lung.resolveLimits base key route.model route.copilot
  let work : System.FilePath := (← IO.getEnv "LUNG_WORKDIR").getD (← IO.currentDir).toString
  let state : System.FilePath := (← IO.getEnv "LUNG_PY_STATE").getD ((← IO.getEnv "HOME").getD "." ++ "/.lung/py/core")
  let sandbox ← Lung.Py.Sandbox.new { store := state, workdir := work, timeoutMs := lim.pyMs }
  let store ← IO.mkRef #[sysText]
  let calls ← IO.mkRef #[]
  let env : Lung.Interp.Env := { store, calls, sandbox, lim, model := route.model, base, key, cp := route.copilot, sysText }
  let p := Lung.Interp.soloProfile lim
  let t0 : Turn := { agent := agentInit p }
  let first ← Lung.Interp.put env prompt
  let report ← IO.mkRef none
  let _ ← Lung.Interp.drive p env t0 [.deliver .owner ⟨1, first⟩] report
  match ← report.get with
  | some r => IO.println s!"report from agent: {r}"; return 0
  | none => IO.eprintln "no report"; return 1
