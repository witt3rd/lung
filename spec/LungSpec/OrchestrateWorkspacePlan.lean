import Lean.Data.Json
/-! # The workspace port's decisions, as proved functions: names, command lines, refusals, what an exit code means

`impl/Lung/OrchestrateWorkspace.lean` (the orchestrator's workspace port: a worktree to work in, `change.patch`, teardown) used to decide these itself; now it only runs `git` and the file system and
hands every answer to the functions here (`Lung.OrchestrateWorkspaceCheck` is the differential suite against real git: unchanged). Nothing here reads prose: a decision is a function of typed data (an exit
code, a Bool the file system answered, a list of words that is a command).
* The LAYOUT of a task: its worktree `<root>/<id>`, its branch `agent/<id>`, its scratch and evidence directory `<keep>/<id>`. Each carries its inputs verbatim, and two tasks of one host never share one
  (`layout_inj`, `layout_path`, `layout_branch`, `layout_scratch`).
* The COMMAND LINES, as words of an argument vector: nothing is a shell string, so an id or a path is never split or quoted (`baseRef`, `worktreeAddArgs`, `readTreeArgs`, `diffCachedArgs`, `diffArgs`, `removeArgs`,
  `branchDeleteArgs`; `worktreeAddArgs_mem` shows the branch, the path and the base each appear whole).
* A `git` call's answer: exit code 0 is its stdout, anything else its trimmed stderr (`gitResult_ok_iff`).
* A PREBUILD: absent or empty it is nothing to run, otherwise its first word is the program and the rest its arguments (`prebuildCommand_cons`, `prebuildCommand_nil`); only exit code 0 says the workspace is ready, and
  a refusal carries the code and the output (`prebuildResult_ok_iff`, `prebuildResult_error`).
* A REFUSAL is typed and carries its cause: a missing clone, a base that cannot be found, a worktree that cannot be made (`baseOf_error`, `madeOf_error`, `cloneCheck_iff`); none is a default.
* TEARDOWN: the branch goes only when the task landed (`branchGoes_iff`); a worktree still on disk after `git worktree remove` is a problem for a person, and one that is gone is none (`leftover_none_iff`).
* `change.patch` is written from the throwaway index's diff when every plumbing step answered, and otherwise from the plain diff of the checkout; a diff that failed writes nothing
  (`patchFrom_none`, `patchFrom_some`).
What is **not** proved: that `git` does what its arguments say (the differential suite runs it); that the file system answers `pathExists` truthfully. -/
namespace LungSpec.OrchestrateWorkspacePlan

/-- Trim ASCII white space off both ends (what a `git` stderr or a ref is read as). -/
def trimmed (s : String) : String := s.trimAscii.toString

/-! ## The layout of a task -/

/-- Where a task lives: its worktree, its branch and its scratch and evidence directory. -/
structure Layout where
  path : String
  branch : String
  scratch : String
  deriving Repr, DecidableEq

/-- The layout of task `id` on a host that puts worktrees under `root` and keeps evidence under `keep`. -/
def layout (root keep id : String) : Layout :=
  { path := s!"{root}/{id}", branch := s!"agent/{id}", scratch := s!"{keep}/{id}" }

theorem layout_path (root keep id : String) : (layout root keep id).path = root ++ "/" ++ id := rfl

theorem layout_branch (root keep id : String) : (layout root keep id).branch = "agent/" ++ id := rfl

theorem layout_scratch (root keep id : String) : (layout root keep id).scratch = keep ++ "/" ++ id := rfl

/-- Two tasks of one host with different ids never share a branch: the branch names the task. -/
theorem layout_inj {root keep a b : String} (h : (layout root keep a).branch = (layout root keep b).branch) : a = b := by
  simp only [layout_branch] at h
  exact (String.append_right_inj "agent/").mp h

/-- Non-vacuity: the layout of a concrete task is exactly what the pool's directories expect. -/
example : layout "/wt" "/kept" "t1" = { path := "/wt/t1", branch := "agent/t1", scratch := "/kept/t1" } := by decide

example : (layout "/wt" "/kept" "t1").branch ≠ (layout "/wt" "/kept" "t2").branch := by decide

/-! ## What `git` answers -/

/-- A `git` call's answer from its exit code alone: stdout when it exited 0, else its trimmed stderr. -/
def gitResult (code : UInt32) (out err : String) : Except String String :=
  if code == 0 then .ok out else .error (trimmed err)

theorem gitResult_ok_iff {code : UInt32} {out err s : String} : gitResult code out err = .ok s ↔ code = 0 ∧ s = out := by
  unfold gitResult
  by_cases h : code = 0
  · simp [h, eq_comm]
  · simp [h]

theorem gitResult_error {code : UInt32} (h : code ≠ 0) (out err : String) : gitResult code out err = .error (trimmed err) := by
  simp [gitResult, h]

example : gitResult 0 "abc\n" "warn" = .ok "abc\n" := rfl
example : gitResult 128 "" "fatal: no" = .error (trimmed "fatal: no") := rfl

/-- `git -C dir args`: the directory is one word of its own, never part of a shell line. -/
def inDir (dir : String) (args : Array String) : Array String := #["-C", dir] ++ args

theorem inDir_dir (dir : String) (args : Array String) : (inDir dir args).toList = "-C" :: dir :: args.toList := by
  simp [inDir]

/-! ## Making the workspace -/

/-- The project's clone must exist: a missing one is refused, by name. -/
def cloneCheck (repo : String) (present : Bool) : Except String Unit :=
  if present then .ok () else .error s!"the project's clone {repo} does not exist"

theorem cloneCheck_iff {repo : String} {present : Bool} : cloneCheck repo present = .ok () ↔ present = true := by
  cases present <;> simp [cloneCheck]

theorem cloneCheck_error (repo : String) : cloneCheck repo false = .error s!"the project's clone {repo} does not exist" := rfl

/-- The ref the base commit is read from: the remote's tracking branch, as a commit. -/
def baseRef (remote baseBranch : String) : String := s!"{remote}/{baseBranch}^\{commit}"

theorem baseRef_eq (remote baseBranch : String) : baseRef remote baseBranch = remote ++ "/" ++ baseBranch ++ "^{commit}" := rfl

/-- The arguments that read the base commit. -/
def baseArgs (remote baseBranch : String) : Array String := #["rev-parse", "--verify", baseRef remote baseBranch]

/-- The base commit, from what `git rev-parse` answered: its trimmed output, or a refusal naming the ref, the clone and the cause. -/
def baseOf (remote baseBranch repo : String) (r : Except String String) : Except String String :=
  match r with
  | .ok b => .ok (trimmed b)
  | .error e => .error s!"cannot find {remote}/{baseBranch} in {repo}: {e}"

theorem baseOf_ok (remote baseBranch repo b : String) : baseOf remote baseBranch repo (.ok b) = .ok (trimmed b) := rfl

theorem baseOf_error (remote baseBranch repo e : String) :
    baseOf remote baseBranch repo (.error e) = .error s!"cannot find {remote}/{baseBranch} in {repo}: {e}" := rfl

/-- The arguments that make the worktree: a new branch at the base, in the path. -/
def worktreeAddArgs (l : Layout) (base : String) : Array String := #["worktree", "add", "-q", "-b", l.branch, l.path, base]

theorem worktreeAddArgs_mem (l : Layout) (base : String) :
    l.branch ∈ worktreeAddArgs l base ∧ l.path ∈ worktreeAddArgs l base ∧ base ∈ worktreeAddArgs l base := by
  simp [worktreeAddArgs]

/-- The outcome of making the worktree: nothing, or a refusal naming the path and the cause. -/
def madeOf (l : Layout) (r : Except String String) : Except String Unit :=
  match r with
  | .ok _ => .ok ()
  | .error e => .error s!"cannot make the worktree {l.path}: {e}"

theorem madeOf_error (l : Layout) (e : String) : madeOf l (.error e) = .error s!"cannot make the worktree {l.path}: {e}" := rfl

theorem madeOf_ok (l : Layout) (s : String) : madeOf l (.ok s) = .ok () := rfl

/-- The prebuild as a command to run: nothing for none or an empty one, else its first word and the rest. -/
def prebuildCommand (p : Option (Array String)) : Option (String × Array String) :=
  match p with
  | none => none
  | some cmd =>
    match cmd.toList with
    | [] => none
    | c :: rest => some (c, rest.toArray)

theorem prebuildCommand_none : prebuildCommand none = none := rfl

theorem prebuildCommand_nil : prebuildCommand (some #[]) = none := rfl

theorem prebuildCommand_cons (c : String) (rest : List String) : prebuildCommand (some (c :: rest).toArray) = some (c, rest.toArray) := by
  simp [prebuildCommand]

/-- A prebuild's exit code alone says whether the workspace is ready; a refusal carries the code and the output. -/
def prebuildResult (code : UInt32) (out err : String) : Except String Unit :=
  if code == 0 then .ok () else .error s!"the prebuild failed (exit {code}): {trimmed (out ++ err)}"

theorem prebuildResult_ok_iff {code : UInt32} {out err : String} : prebuildResult code out err = .ok () ↔ code = 0 := by
  unfold prebuildResult
  by_cases h : code = 0 <;> simp [h]

theorem prebuildResult_error {code : UInt32} (h : code ≠ 0) (out err : String) :
    prebuildResult code out err = .error s!"the prebuild failed (exit {code}): {trimmed (out ++ err)}" := by
  simp [prebuildResult, h]

example : prebuildCommand (some #["sh", "-c", "exit 3"]) = some ("sh", #["-c", "exit 3"]) := by decide
example : prebuildResult 0 "" "" = .ok () := rfl
example : prebuildResult 3 "" "boom" = .error s!"the prebuild failed (exit 3): {trimmed ("" ++ "boom")}" := rfl

/-! ## Keeping the change -/

/-- The throwaway index, in the scratch directory: the worktree's own index is never named. -/
def keepIndex (scratch : String) : String := s!"{scratch}/keep.idx"

/-- Where the change is kept. -/
def patchPath (scratch : String) : String := s!"{scratch}/change.patch"

/-- The environment that points `git` at the throwaway index. -/
def keepEnv (scratch : String) : Array (String × Option String) := #[("GIT_INDEX_FILE", some (keepIndex scratch))]

theorem keepEnv_index (scratch : String) : keepEnv scratch = #[("GIT_INDEX_FILE", some (scratch ++ "/keep.idx"))] := rfl

/-- Read the base into the throwaway index. -/
def readTreeArgs (base : String) : Array String := #["read-tree", base]

/-- Stage everything (tracked edits and untracked files) into the throwaway index. -/
def addAllArgs : Array String := #["add", "-A"]

/-- The binary diff of the throwaway index against the base. -/
def diffCachedArgs (base : String) : Array String := #["diff", "--cached", "--binary", base]

/-- The binary diff of the checkout against the base, the fallback when the plumbing refused. -/
def diffArgs (base : String) : Array String := #["diff", "--binary", base]

/-- The text to write into `change.patch` from a `git diff`'s answer: its stdout, and nothing when it failed (a failed diff never writes an empty or partial patch). -/
def patchFrom (r : Except String String) : Option String :=
  match r with
  | .ok p => some p
  | .error _ => none

theorem patchFrom_some (p : String) : patchFrom (.ok p) = some p := rfl

theorem patchFrom_none (e : String) : patchFrom (.error e) = none := rfl

example : keepIndex "/k/t1" = "/k/t1/keep.idx" := by decide
example : patchPath "/k/t1" = "/k/t1/change.patch" := by decide
example : patchFrom (.ok "d") = some "d" := by decide

/-! ## Tearing down -/

/-- The arguments that remove the worktree, whatever is in it. -/
def removeArgs (path : String) : Array String := #["worktree", "remove", "--force", path]

/-- The arguments that delete the task's branch. -/
def branchDeleteArgs (branch : String) : Array String := #["branch", "-D", branch]

/-- The branch goes only when the task landed: a branch with work that did not land is kept (the artifact rule). -/
def branchGoes (landed : Bool) : Bool := landed

theorem branchGoes_iff {landed : Bool} : branchGoes landed = true ↔ landed = true := Iff.rfl

/-- What could not be undone: the worktree is still there after `git worktree remove`. -/
def leftover (path : String) (stillThere : Bool) : List String :=
  if stillThere then [s!"the worktree {path} is still there (git refused to remove it)"] else []

theorem leftover_none_iff {path : String} {t : Bool} : leftover path t = [] ↔ t = false := by
  cases t <;> simp [leftover]

theorem leftover_names_path (path : String) : leftover path true = [s!"the worktree {path} is still there (git refused to remove it)"] := rfl

example : leftover "/wt/t1" false = [] := by decide
example : branchGoes true = true ∧ branchGoes false = false := by decide

end LungSpec.OrchestrateWorkspacePlan
