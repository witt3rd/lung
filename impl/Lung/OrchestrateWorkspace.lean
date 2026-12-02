import VbmOrchestrator
import LungSpec.OrchestrateWorkspacePlan
/-! # The orchestrator's workspace port: a worktree to work in, and its teardown

`prepare` makes the task's worktree (a fresh branch `agent/<id>` of the project's clone at its remote's base) and the directory that is both the run's scratch and its kept evidence; it may run a prebuild
command the host profile names (data: its exit code alone says whether the workspace is ready). `cleanup` keeps the evidence that must be made from the worktree (`change.patch`: ALL the work relative to the
base, committed or not, built with a throwaway index so the worktree's own index and branch are never touched), removes the worktree, and, only when the task landed, the branch (a branch with work that did not
land is kept: the artifact rule). It is idempotent and safe after a prepare that failed half way. Every step is `git` or the file system, decided by exit codes; nothing reads prose. The scratch directory IS the
kept evidence directory (the agent and the lander write there), so nothing is copied at the end. Every decision (the layout, the command lines, what an exit code means, each refusal) is `LungSpec.OrchestrateWorkspacePlan`, with its theorems; this module only runs processes and touches the file system. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateWorkspace
open VbmOrchestrator
open LungSpec.OrchestrateWorkspacePlan

abbrev Spec := LungSpec.OrchestrateWorkspacePlan.Spec
abbrev Workspace := LungSpec.OrchestrateWorkspacePlan.Workspace
abbrev trimmed := LungSpec.OrchestrateWorkspacePlan.trimmed

/-- Run a command; stdout and stderr and the exit code, never an exception for a non-zero exit. -/
def exec (cmd : String) (args : Array String) (cwd : Option String := none) (env : Array (String × Option String) := #[]) : IO (UInt32 × String × String) := do
  let o ← IO.Process.output { cmd, args, cwd, env }
  pure (o.exitCode, o.stdout, o.stderr)

/-- `git` in `dir`: its stdout, or its stderr when it failed. -/
def git (dir : String) (args : Array String) (env : Array (String × Option String) := #[]) : IO (Except String String) := do
  let (c, o, e) ← exec "git" (inDir dir args) none env
  pure (gitResult c o e)

-- `Spec.workspace` is `LungSpec.OrchestrateWorkspacePlan.Spec.workspace` (via `export`/`open`).

/-- Make the workspace. The record is handed to `onMade` as soon as it names something that cleanup may have to remove, so a failure half way still leaves cleanup able to run. -/
def prepare (sp : Spec) (onMade : Workspace → IO Unit) : IO (Except String Workspace) := do
  match cloneCheck sp.repo (← System.FilePath.pathExists sp.repo) with
  | .error e => return .error e
  | .ok () => pure ()
  let base ← match baseOf sp.remote sp.baseBranch sp.repo (← git sp.repo (baseArgs sp.remote sp.baseBranch)) with
    | .error e => return .error e
    | .ok b => pure b
  let ws := sp.workspace base
  IO.FS.createDirAll ws.scratch
  IO.FS.createDirAll sp.root
  onMade ws
  match madeOf (layout sp.root sp.keep sp.id) (← git sp.repo (worktreeAddArgs (layout sp.root sp.keep sp.id) base)) with
  | .error e => return .error e
  | .ok () => pure ()
  match prebuildCommand sp.prebuild with
  | none => pure (.ok ws)
  | some (c, rest) =>
    let (code, out, err) ← exec c rest (some ws.path)
    match prebuildResult code out err with
    | .ok () => pure (.ok ws)
    | .error e => pure (.error e)

/-- The evidence that has to be made from the worktree: ALL the work relative to the base, committed, uncommitted and untracked, in `change.patch`. A throwaway index: the worktree's own index and branch are untouched. -/
def keepPatch (ws : Workspace) : IO Unit := do
  let env := keepEnv ws.scratch
  let r1 ← git ws.path (readTreeArgs ws.base) env
  let r2 ← if r1.isOk then git ws.path addAllArgs env else pure r1
  let r3 ← if r2.isOk then git ws.path (diffCachedArgs ws.base) env else pure r2
  let patch ← if r3.isOk then pure r3.toOption else pure (patchFrom (← git ws.path (diffArgs ws.base)))
  if let some p := patch then IO.FS.writeFile (patchPath ws.scratch) p
  try IO.FS.removeFile (keepIndex ws.scratch) catch _ => pure ()

/-- Tear the workspace down. Idempotent; each step is tried on its own. `landed`: the branch goes only once its commit is on the base. The lines it returns are what could not be undone, for a person. -/
def cleanup (ws : Workspace) (landed : Bool) : IO (List String) := do
  let mut problems := []
  if ← System.FilePath.pathExists ws.path then
    keepPatch ws
    let _ ← git ws.repo (removeArgs ws.path)
    problems := problems ++ leftover ws.path (← System.FilePath.pathExists ws.path)
  if branchGoes landed then
    let _ ← git ws.repo (branchDeleteArgs ws.branch)
  pure problems

end Lung.OrchestrateWorkspace
