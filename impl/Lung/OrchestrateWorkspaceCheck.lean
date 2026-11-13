import Lung.OrchestrateWorkspace
/-! # The workspace port against real git

A scratch remote and a clone of it stand in for a project. The port makes a worktree on its own branch at the base, a second `prepare` of the same task is refused, cleanup keeps the whole change (a tracked
edit and an untracked file) in `change.patch`, removes the worktree, keeps the branch of work that did not land and deletes the branch of work that did, is idempotent, and is safe after a prepare that failed
half way (a prebuild that exits non-zero). The suite shows it can fail: a cleanup that does nothing and a cleanup that deletes the branch of unlanded work are each caught. Test code: not part of what
`lung-agent` executes. -/
namespace Lung.OrchestrateWorkspaceCheck
open Lung.OrchestrateWorkspace

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

def must (dir : String) (args : Array String) : IO Unit := do
  match ← git dir args with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"git {args} in {dir}: {e}")

/-- Every expectation the port must meet, given a cleanup; the lines it returns are the ones that failed. -/
def checks (cleanupFn : Workspace → Bool → IO (List String)) : IO (List String) := do
  let tmp := (← IO.FS.createTempDir).toString
  let mut bad : List String := []
  -- a scratch remote with one commit on main, and the project's clone of it
  let _ ← exec "git" #["init", "-q", "--bare", "-b", "main", s!"{tmp}/origin.git"]
  let _ ← exec "git" #["clone", "-q", s!"{tmp}/origin.git", s!"{tmp}/seed"]
  IO.FS.writeFile s!"{tmp}/seed/a.txt" "one\n"
  must s!"{tmp}/seed" #["add", "a.txt"]
  must s!"{tmp}/seed" #["-c", "user.name=t", "-c", "user.email=t@t", "commit", "-q", "-m", "init"]
  must s!"{tmp}/seed" #["push", "-q", "origin", "HEAD:main"]
  let _ ← exec "git" #["clone", "-q", s!"{tmp}/origin.git", s!"{tmp}/cache"]
  let sp : Spec := { repo := s!"{tmp}/cache", id := "t1", root := s!"{tmp}/wt", keep := s!"{tmp}/kept" }
  let exists? (p : String) : IO Bool := System.FilePath.pathExists p
  let branchExists (b : String) : IO Bool := do pure ((← git sp.repo #["rev-parse", "--verify", "-q", b]).toOption.isSome)
  -- a workspace on its own branch at the base
  match ← prepare sp (fun _ => pure ()) with
  | .error e => bad := bad ++ [s!"prepare failed: {e}"]
  | .ok ws =>
    let head := (← git ws.path #["rev-parse", "HEAD"]).toOption.map trimmed
    if head != some ws.base then bad := bad ++ ["the worktree is not at the base"]
    let br := (← git ws.path #["rev-parse", "--abbrev-ref", "HEAD"]).toOption.map trimmed
    if br != some "agent/t1" then bad := bad ++ [s!"the worktree is on {br}, not agent/t1"]
    unless ← exists? ws.scratch do bad := bad ++ ["no scratch directory"]
    -- work: a tracked edit and an untracked file
    IO.FS.writeFile s!"{ws.path}/a.txt" "two\n"
    IO.FS.writeFile s!"{ws.path}/new.txt" "n\n"
    -- the same task again: refused, not a second worktree
    match ← prepare sp (fun _ => pure ()) with
    | .ok _ => bad := bad ++ ["a second prepare of the same task was accepted"]
    | .error _ => pure ()
    let problems ← cleanupFn ws false
    unless problems.isEmpty do bad := bad ++ [s!"cleanup reported {problems}"]
    if ← exists? ws.path then bad := bad ++ ["the worktree is still there after cleanup"]
    let listed := (← git sp.repo #["worktree", "list", "--porcelain"]).toOption.getD ""
    if has listed ws.path then bad := bad ++ ["the clone still lists the worktree"]
    unless ← branchExists ws.branch do bad := bad ++ ["the branch of work that did not land was deleted"]
    let patch ← (do IO.FS.readFile s!"{ws.scratch}/change.patch") <|> pure ""
    unless has patch "a.txt" && has patch "new.txt" do bad := bad ++ ["change.patch lacks the tracked edit or the untracked file"]
    -- idempotent
    let again ← try cleanupFn ws false catch e => pure [s!"a second cleanup threw: {e}"]
    unless again.isEmpty do bad := bad ++ [s!"a second cleanup: {again}"]
  -- work that landed: the branch goes
  match ← prepare { sp with id := "t2" } (fun _ => pure ()) with
  | .error e => bad := bad ++ [s!"prepare t2 failed: {e}"]
  | .ok ws =>
    let _ ← cleanupFn ws true
    if ← branchExists ws.branch then bad := bad ++ ["the branch of landed work was kept"]
  -- the project's clone is missing: words, not a crash
  match ← prepare { sp with id := "t5", repo := s!"{tmp}/nope" } (fun _ => pure ()) with
  | .ok _ => bad := bad ++ ["a missing clone was accepted"]
  | .error _ => pure ()
  -- a prebuild that fails: the words, and cleanup still safe
  let made ← IO.mkRef (none : Option Workspace)
  match ← prepare { sp with id := "t3", prebuild := some #["sh", "-c", "echo boom >&2; exit 3"] } (fun w => made.set (some w)) with
  | .ok _ => bad := bad ++ ["a failing prebuild was accepted"]
  | .error e =>
    unless has e "boom" do bad := bad ++ [s!"the failing prebuild's words were lost: {e}"]
    match ← made.get with
    | none => bad := bad ++ ["a failed prepare left no workspace for cleanup to remove"]
    | some ws =>
      let p ← cleanupFn ws false
      unless p.isEmpty do bad := bad ++ [s!"cleanup after a failed prepare: {p}"]
      if ← exists? ws.path then bad := bad ++ ["the worktree of a failed prepare was left"]
  -- a prebuild that succeeds ran in the worktree
  match ← prepare { sp with id := "t4", prebuild := some #["sh", "-c", "echo warm > warm.txt"] } (fun _ => pure ()) with
  | .error e => bad := bad ++ [s!"a good prebuild failed: {e}"]
  | .ok ws =>
    unless ← exists? s!"{ws.path}/warm.txt" do bad := bad ++ ["the prebuild did not run in the worktree"]
    let _ ← cleanupFn ws false
  IO.FS.removeDirAll tmp
  pure bad

def selfTest : IO UInt32 := do
  let mut bad := 0
  let honest ← checks cleanup
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[orchestrate-workspace] {l}"
    bad := bad + 1
  -- the suite can fail
  let nothing (_ : Workspace) (_ : Bool) : IO (List String) := pure []
  if (← checks nothing).isEmpty then IO.eprintln "[orchestrate-workspace] a cleanup that does nothing passes (the suite cannot fail)"; bad := bad + 1
  let alwaysBranch (ws : Workspace) (l : Bool) : IO (List String) := do
    let p ← cleanup ws l
    let _ ← git ws.repo #["branch", "-D", ws.branch]
    pure p
  if (← checks alwaysBranch).isEmpty then IO.eprintln "[orchestrate-workspace] a cleanup that deletes the branch of unlanded work passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateWorkspaceCheck
