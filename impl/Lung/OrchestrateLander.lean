import LeanJson.Compat
import VbmOrchestrator
import LungSpec.OrchestrateLanderRead
import LungSpec.LanderSteps
import LungSpec.AcceptanceStore
import Lung.PoolQueue
/-! # The orchestrator's lander port: `land-direct --validate` and `--push SHA`, as typed events

The lander's last stdout line is a typed JSON summary (vbm-land `docs`, "Two steps, and a summary a program can read"): a `result` from a closed set, the `exit` code, and typed fields. This
module runs the lander and maps that summary to the machine's events; nothing in it reads prose. The `reason` and the failing stage's whole `log`, and the process's stderr, are CARRIED as the
text of a report (a person or the agent reads them); no decision depends on a word of them. A summary that is missing, is not JSON, names an unknown result or disagrees with the process's exit
code is the lander being unavailable, never guessed at. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateLander
open LeanJson.Compat VbmOrchestrator

export LungSpec.OrchestrateLanderRead (LandResult LandResult.ofName? Summary Summary.ofJson optStr reportOf blank carried toValidate toPush)

/-- Read a file if present and readable, returning `none` otherwise. -/
abbrev readLogOpt : String → IO (Option String) :=
  LungSpec.LanderSteps.ioReadLogOpt

/-- Run the lander in `dir` and read its typed summary; the process's stderr rides along as text. -/
abbrev runLander (dir : String) (args : Array String) (command : Array String := LungSpec.OrchestrateLanderRead.defaultCommandArgs) : IO (Except String Summary × String) :=
  LungSpec.LanderSteps.ioRunLander dir args command

/-- The validate port: `land-direct --validate COMMIT` in the worktree. -/
abbrev validatePort (dir : String) (commit : String) (command : Array String := LungSpec.OrchestrateLanderRead.defaultCommandArgs) : IO Event :=
  LungSpec.LanderSteps.ioValidatePort dir commit command

/-- The push port: `land-direct --push SHA`, exactly the commit validate returned. -/
abbrev pushPort (dir : String) (sha : String) (command : Array String := LungSpec.OrchestrateLanderRead.defaultCommandArgs) : IO Event :=
  LungSpec.LanderSteps.ioPushPort dir sha command

open LungSpec.TaskAcceptance

/-- Publication port for the trusted coordinator, not the worker's run-spec command.
The caller owns the private clone, fixed executable, ledger connection and remote
observer. A transport failure after reservation leaves an intent to reconcile;
only observing the remote can establish landing, never the lander's report. -/
def acceptedPublication (db : Lung.PoolQueue.Conn) (dir executable : String)
    (observe : Subject → IO RemoteEvidence) (a : Assessment) (x : Subject) : IO (Option Observation) := do
  let ports : Coordinator IO := {
    query := fun sql params => do
      try return (← Lung.PoolQueue.run db sql params).toOption
      catch _ => return none
    push := fun args => do
      try discard <| runLander dir args.toArray #[executable]
      catch _ => pure ()
    observe := fun subject => do
      try observe subject
      catch _ => return .unavailable }
  release (coordinatorPorts ports a) x

end Lung.OrchestrateLander
