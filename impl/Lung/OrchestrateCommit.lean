import Lung.OrchestrateWorkspace
/-! # The orchestrator's harness commit: the change a finished run left in its worktree, committed

`commitWork` is the commit step at the end of `scripts/task`, ported as a port whose every step is `git` and whose only inputs are typed: the worktree, an optional excludes file, the task id, the
subject, and the run's evidence name. Nothing here decides on the text of a commit message or of git's output; `git status --porcelain` is git's own machine format, so "it printed nothing" is the
typed answer "nothing to commit" (`.ok none`, not an error), and every other step's verdict is git's exit code (a non-zero one is returned with git's own words). The message is `feat: ` and the
subject's FIRST LINE whole (never cut to a length), a blank line, `Task-ID: <id>`, and `Agent-Run: <run>` only when a run's evidence has a name. Identity is the environment's: no `-c user.name`
is passed, exactly as `scripts/task` leaves it. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateCommit
open Lung.OrchestrateWorkspace

/-- The commit message: the subject's first line whole under `feat: `, then `Task-ID:`, then `Agent-Run:` only when there is a run to name. -/
def message (taskId : String) (subject : String) (agentRun : Option String) : String :=
  let firstLine := (subject.splitOn "\n").headD ""
  let run := match agentRun with
    | some r => s!"\nAgent-Run: {r}"
    | none => ""
  s!"feat: {firstLine}\n\nTask-ID: {taskId}{run}"

/-- Commit what a finished run left in its worktree: `.ok none` when there is nothing to commit (a typed answer, not an error), else the new HEAD's full sha. Every failure is git's own words. -/
def commitWork (workdir : String) (excludesFile : Option String) (taskId : String) (subject : String) (agentRun : Option String) : IO (Except String (Option String)) := do
  match ← git workdir #["status", "--porcelain"] with
  | .error e => return .error e
  | .ok status =>
    if (trimmed status).isEmpty then return .ok none
    let addArgs : Array String := match excludesFile with
      | some f => #["-c", s!"core.excludesFile={f}", "add", "-A"]
      | none => #["add", "-A"]
    match ← git workdir addArgs with
    | .error e => return .error e
    | .ok _ =>
      match ← git workdir #["commit", "-q", "-m", message taskId subject agentRun] with
      | .error e => return .error e
      | .ok _ =>
        match ← git workdir #["rev-parse", "HEAD"] with
        | .error e => return .error e
        | .ok sha => return .ok (some (trimmed sha))

end Lung.OrchestrateCommit
