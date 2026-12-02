import LungSpec.OrchestrateWorkspacePlan
import Lung.OrchestrateWorkspace
/-! # The orchestrator's harness commit: the change a finished run left in its worktree, committed

`commitWork` is the commit step at the end of `scripts/task`, ported as a port whose every step is `git` and whose only inputs are typed: the worktree, an optional excludes file, the task id, the
subject, and the run's evidence name. Every pure decision (the commit message, the `git` argument vectors, and the empty-status check) lives in `LungSpec.OrchestrateWorkspacePlan` with theorems;
this module only runs `git` and sequences its results. Identity is the environment's: no `-c user.name` is passed, exactly as `scripts/task` leaves it. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateCommit
open LungSpec.OrchestrateWorkspacePlan
open Lung.OrchestrateWorkspace

/-- The commit message (`LungSpec.OrchestrateWorkspacePlan.commitMessage`). -/
abbrev message := LungSpec.OrchestrateWorkspacePlan.commitMessage

/-- Commit what a finished run left in its worktree: `.ok none` when there is nothing to commit (a typed answer, not an error), else the new HEAD's full sha. Every failure is git's own words. -/
def commitWork (workdir : String) (excludesFile : Option String) (taskId : String) (subject : String) (agentRun : Option String) : IO (Except String (Option String)) := do
  match ← git workdir commitStatusArgs with
  | .error e => return .error e
  | .ok status =>
    if commitEmptyStatus status then return .ok none
    match ← git workdir (commitAddArgs excludesFile) with
    | .error e => return .error e
    | .ok _ =>
      match ← git workdir (commitArgs taskId subject agentRun) with
      | .error e => return .error e
      | .ok _ =>
        match ← git workdir revParseHeadArgs with
        | .error e => return .error e
        | .ok sha => return .ok (some (LungSpec.OrchestrateWorkspacePlan.trimmed sha))

end Lung.OrchestrateCommit
