import VbmOrchestrator
import LungSpec.OrchestrateWorkspacePlan
/-! # The orchestrator's workspace port: a worktree to work in, and its teardown

`prepare` makes the task's worktree (a fresh branch `agent/<id>` of the project's clone at its remote's base) and the directory that is both the run's scratch and its kept evidence; it may run a prebuild
command the host profile names (data: its exit code alone says whether the workspace is ready). `cleanup` keeps the evidence that must be made from the worktree (`change.patch`: ALL the work relative to the
base, committed or not, built with a throwaway index so the worktree's own index and branch are never touched), removes the worktree, and, only when the task landed, the branch (a branch with work that did not
land is kept: the artifact rule). It is idempotent and safe after a prepare that failed half way. Every step is `git` or the file system, decided by exit codes; nothing reads prose. The scratch directory IS the
kept evidence directory (the agent and the lander write there), so nothing is copied at the end. Every decision and orchestration (`execM`, `gitM`, `prepareM`, `keepPatchM`, `cleanupM`) lives in
`LungSpec.OrchestrateWorkspacePlan`, with its theorems; this module only binds `IO.Process` and `IO.FS`. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateWorkspace
open VbmOrchestrator
open LungSpec.OrchestrateWorkspacePlan

abbrev Spec := LungSpec.OrchestrateWorkspacePlan.Spec
abbrev Workspace := LungSpec.OrchestrateWorkspacePlan.Workspace
abbrev trimmed := LungSpec.OrchestrateWorkspacePlan.trimmed

/-- Run a command; stdout and stderr and the exit code, never an exception for a non-zero exit. -/
abbrev exec : String → Array String → (cwd : Option String := none) →
    (env : Array (String × Option String) := #[]) → IO (UInt32 × String × String) :=
  @LungSpec.OrchestrateWorkspacePlan.ioExec

/-- `git` in `dir`: its stdout, or its stderr when it failed. -/
abbrev git : String → Array String → (env : Array (String × Option String) := #[]) →
    IO (Except String String) :=
  @LungSpec.OrchestrateWorkspacePlan.ioGit

/-- Make the workspace. The record is handed to `onMade` as soon as it names something that cleanup may have to remove, so a failure half way still leaves cleanup able to run. -/
abbrev prepare : Spec → (Workspace → IO Unit) → IO (Except String Workspace) :=
  LungSpec.OrchestrateWorkspacePlan.ioPrepare

/-- The evidence that has to be made from the worktree: ALL the work relative to the base, committed, uncommitted and untracked, in `change.patch`. A throwaway index: the worktree's own index and branch are untouched. -/
abbrev keepPatch : Workspace → IO Unit :=
  LungSpec.OrchestrateWorkspacePlan.ioKeepPatch

/-- Tear the workspace down. Idempotent; each step is tried on its own. `landed`: the branch goes only once its commit is on the base. The lines it returns are what could not be undone, for a person. -/
abbrev cleanup : Workspace → Bool → IO (List String) :=
  LungSpec.OrchestrateWorkspacePlan.ioCleanup

end Lung.OrchestrateWorkspace
