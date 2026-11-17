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

/-- What the host profile and the task give the port. -/
structure Spec where
  /-- The project's clone (its remote-tracking base is current: the dispatcher syncs it). -/
  repo : String
  id : String
  remote : String := "origin"
  baseBranch : String := "main"
  /-- Where this host puts task worktrees. -/
  root : String
  /-- Where evidence is kept: `keep/<id>` is the run's scratch AND its kept evidence. -/
  keep : String
  /-- A command, run in the worktree, that makes it ready to work in (a warm build). Its exit code alone decides. -/
  prebuild : Option (Array String) := none

structure Workspace where
  repo : String
  path : String
  branch : String
  /-- The run's scratch and evidence directory. -/
  scratch : String
  base : String
  deriving Repr

def trimmed (s : String) : String := LungSpec.OrchestrateWorkspacePlan.trimmed s

/-- Run a command; stdout and stderr and the exit code, never an exception for a non-zero exit. -/
def exec (cmd : String) (args : Array String) (cwd : Option String := none) (env : Array (String × Option String) := #[]) : IO (UInt32 × String × String) := do
  let o ← IO.Process.output { cmd, args, cwd, env }
  pure (o.exitCode, o.stdout, o.stderr)

/-- `git` in `dir`: its stdout, or its stderr when it failed. -/
def git (dir : String) (args : Array String) (env : Array (String × Option String) := #[]) : IO (Except String String) := do
  let (c, o, e) ← exec "git" (inDir dir args) none env
  pure (gitResult c o e)

/-- The workspace a spec names, before anything is made. -/
def Spec.workspace (sp : Spec) (base : String) : Workspace :=
  let l := layout sp.root sp.keep sp.id
  { repo := sp.repo, path := l.path, branch := l.branch, scratch := l.scratch, base }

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
  let ok ← do
    match ← git ws.path (readTreeArgs ws.base) env with
    | .error _ => pure false
    | .ok _ =>
      match ← git ws.path addAllArgs env with
      | .error _ => pure false
      | .ok _ =>
        match patchFrom (← git ws.path (diffCachedArgs ws.base) env) with
        | none => pure false
        | some patch => IO.FS.writeFile (patchPath ws.scratch) patch; pure true
  unless ok do
    -- plumbing refused: the diff of the checkout against the base, still no write to the worktree's index
    match patchFrom (← git ws.path (diffArgs ws.base)) with
    | some patch => IO.FS.writeFile (patchPath ws.scratch) patch
    | none => pure ()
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
