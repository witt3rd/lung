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

private def tryReadFile (p : String) : IO (Except IO.Error String) :=
  (do pure (.ok (← IO.FS.readFile p))) <|> pure (.error (.userError "readFile failed"))

/-- Read a file if present and readable, returning `none` otherwise. -/
def readLogOpt (p : String) : IO (Option String) :=
  LungSpec.LanderSteps.readLogOptM tryReadFile p

/-- Run the lander in `dir` and read its typed summary; the process's stderr rides along as text. -/
def runLander (dir : String) (args : Array String) (command : Array String := LungSpec.OrchestrateLanderRead.defaultCommandArgs) : IO (Except String Summary × String) :=
  LungSpec.LanderSteps.runLanderM IO.Process.output dir args command

/-- The validate port: `land-direct --validate COMMIT` in the worktree. -/
def validatePort (dir : String) (commit : String) (command : Array String := LungSpec.OrchestrateLanderRead.defaultCommandArgs) : IO Event :=
  LungSpec.LanderSteps.validatePortM IO.Process.output readLogOpt dir commit command

/-- The push port: `land-direct --push SHA`, exactly the commit validate returned. -/
def pushPort (dir : String) (sha : String) (command : Array String := LungSpec.OrchestrateLanderRead.defaultCommandArgs) : IO Event :=
  LungSpec.LanderSteps.pushPortM IO.Process.output dir sha command

end Lung.OrchestrateLander
