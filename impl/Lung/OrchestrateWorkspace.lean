import VbmOrchestrator
/-! # The orchestrator's workspace port: a worktree to work in, and its teardown

`prepare` makes the task's worktree (a fresh branch `agent/<id>` of the project's clone at its remote's base) and the directory that is both the run's scratch and its kept evidence; it may run a prebuild
command the host profile names (data: its exit code alone says whether the workspace is ready). `cleanup` keeps the evidence that must be made from the worktree (`change.patch`: ALL the work relative to the
base, committed or not, built with a throwaway index so the worktree's own index and branch are never touched), removes the worktree, and, only when the task landed, the branch (a branch with work that did not
land is kept: the artifact rule). It is idempotent and safe after a prepare that failed half way. Every step is `git` or the file system, decided by exit codes; nothing reads prose. The scratch directory IS the
kept evidence directory (the agent and the lander write there), so nothing is copied at the end. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateWorkspace
open VbmOrchestrator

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

def trimmed (s : String) : String := s.trimAscii.toString

/-- Run a command; stdout and stderr and the exit code, never an exception for a non-zero exit. -/
def exec (cmd : String) (args : Array String) (cwd : Option String := none) (env : Array (String × Option String) := #[]) : IO (UInt32 × String × String) := do
  let o ← IO.Process.output { cmd, args, cwd, env }
  pure (o.exitCode, o.stdout, o.stderr)

/-- `git` in `dir`: its stdout, or its stderr when it failed. -/
def git (dir : String) (args : Array String) (env : Array (String × Option String) := #[]) : IO (Except String String) := do
  let (c, o, e) ← exec "git" (#["-C", dir] ++ args) none env
  pure (if c == 0 then .ok o else .error (trimmed e))

/-- The workspace a spec names, before anything is made. -/
def Spec.workspace (sp : Spec) (base : String) : Workspace :=
  { repo := sp.repo, path := s!"{sp.root}/{sp.id}", branch := s!"agent/{sp.id}", scratch := s!"{sp.keep}/{sp.id}", base }

/-- Make the workspace. The record is handed to `onMade` as soon as it names something that cleanup may have to remove, so a failure half way still leaves cleanup able to run. -/
def prepare (sp : Spec) (onMade : Workspace → IO Unit) : IO (Except String Workspace) := do
  unless ← System.FilePath.pathExists sp.repo do return .error s!"the project's clone {sp.repo} does not exist"
  let base ← match ← git sp.repo #["rev-parse", "--verify", s!"{sp.remote}/{sp.baseBranch}^\{commit}"] with
    | .error e => return .error s!"cannot find {sp.remote}/{sp.baseBranch} in {sp.repo}: {e}"
    | .ok b => pure (trimmed b)
  let ws := sp.workspace base
  IO.FS.createDirAll ws.scratch
  IO.FS.createDirAll sp.root
  onMade ws
  match ← git sp.repo #["worktree", "add", "-q", "-b", ws.branch, ws.path, base] with
  | .error e => return .error s!"cannot make the worktree {ws.path}: {e}"
  | .ok _ => pure ()
  match sp.prebuild with
  | none => pure (.ok ws)
  | some cmd =>
    match cmd.toList with
    | [] => pure (.ok ws)
    | c :: rest =>
      let (code, out, err) ← exec c rest.toArray (some ws.path)
      if code == 0 then pure (.ok ws)
      else pure (.error s!"the prebuild failed (exit {code}): {trimmed (out ++ err)}")

/-- The evidence that has to be made from the worktree: ALL the work relative to the base, committed, uncommitted and untracked, in `change.patch`. A throwaway index: the worktree's own index and branch are untouched. -/
def keepPatch (ws : Workspace) : IO Unit := do
  let idx := s!"{ws.scratch}/keep.idx"
  let env : Array (String × Option String) := #[("GIT_INDEX_FILE", some idx)]
  let ok ← do
    match ← git ws.path #["read-tree", ws.base] env with
    | .error _ => pure false
    | .ok _ =>
      match ← git ws.path #["add", "-A"] env with
      | .error _ => pure false
      | .ok _ =>
        match ← git ws.path #["diff", "--cached", "--binary", ws.base] env with
        | .error _ => pure false
        | .ok patch => IO.FS.writeFile s!"{ws.scratch}/change.patch" patch; pure true
  unless ok do
    -- plumbing refused: the diff of the checkout against the base, still no write to the worktree's index
    match ← git ws.path #["diff", "--binary", ws.base] with
    | .ok patch => IO.FS.writeFile s!"{ws.scratch}/change.patch" patch
    | .error _ => pure ()
  try IO.FS.removeFile idx catch _ => pure ()

/-- Tear the workspace down. Idempotent; each step is tried on its own. `landed`: the branch goes only once its commit is on the base. The lines it returns are what could not be undone, for a person. -/
def cleanup (ws : Workspace) (landed : Bool) : IO (List String) := do
  let mut problems := []
  if ← System.FilePath.pathExists ws.path then
    keepPatch ws
    let _ ← git ws.repo #["worktree", "remove", "--force", ws.path]
    if ← System.FilePath.pathExists ws.path then problems := problems ++ [s!"the worktree {ws.path} is still there (git refused to remove it)"]
  if landed then
    let _ ← git ws.repo #["branch", "-D", ws.branch]
  pure problems

end Lung.OrchestrateWorkspace
