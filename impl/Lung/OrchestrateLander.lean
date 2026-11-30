import LeanJson.Compat
import VbmOrchestrator
import LungSpec.OrchestrateLanderRead
import LungSpec.LanderSteps
/-! # The orchestrator's lander port: `land-direct --validate` and `--push SHA`, as typed events

The lander's last stdout line is a typed JSON summary (vbm-land `docs`, "Two steps, and a summary a program can read"): a `result` from a closed set, the `exit` code, and typed fields. This
module runs the lander and maps that summary to the machine's events; nothing in it reads prose. The `reason` and the failing stage's whole `log`, and the process's stderr, are CARRIED as the
text of a report (a person or the agent reads them); no decision depends on a word of them. A summary that is missing, is not JSON, names an unknown result or disagrees with the process's exit
code is the lander being unavailable, never guessed at. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateLander
open LeanJson.Compat VbmOrchestrator

export LungSpec.OrchestrateLanderRead (LandResult LandResult.ofName? Summary Summary.ofJson optStr reportOf blank carried toValidate toPush)

/-- Run the lander in `dir` and read its typed summary; the process's stderr rides along as text. -/
def runLander (dir : String) (args : Array String) (command : Array String := #[".land/land-direct"]) : IO (Except String Summary × String) := do
  let (cmd, pre) := LungSpec.OrchestrateLanderRead.commandOf command
  let out ← IO.Process.output { cmd, args := pre ++ args, cwd := some dir }
  pure (LungSpec.OrchestrateLanderRead.readOutput out.stdout out.exitCode.toNat, out.stderr)

/-- The validate port: `land-direct --validate COMMIT` in the worktree. -/
def validatePort (dir : String) (commit : String) (command : Array String := #[".land/land-direct"]) : IO Event := do
  let (r, err) ← runLander dir (LungSpec.OrchestrateLanderRead.validateArgs commit) command
  let log ← if let some p := LungSpec.LanderSteps.logPathOf r then (do pure (some (← IO.FS.readFile p))) <|> pure none else pure none
  pure (.validated (LungSpec.OrchestrateLanderRead.validateOf r log err))

/-- The push port: `land-direct --push SHA`, exactly the commit validate returned. -/
def pushPort (dir : String) (sha : String) (command : Array String := #[".land/land-direct"]) : IO Event := do
  let (r, err) ← runLander dir (LungSpec.OrchestrateLanderRead.pushArgs sha) command
  pure (.pushed (LungSpec.OrchestrateLanderRead.pushOf r err))

end Lung.OrchestrateLander
