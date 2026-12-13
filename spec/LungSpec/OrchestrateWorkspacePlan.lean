module

import all Init.Data.Nat.ToString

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
@[expose] public section

namespace LungSpec.OrchestrateWorkspacePlan

/-- Trim ASCII white space off both ends (what a `git` stderr or a ref is read as). -/
def trimmed (s : String) : String := s.trimAscii.toString

/-! ## The layout of a task -/

/-- What the host profile and the task give the workspace port. -/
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
  deriving Repr, DecidableEq

/-- A prepared task workspace: its clone, worktree path, branch, scratch/evidence directory, and base commit. -/
structure Workspace where
  repo : String
  path : String
  branch : String
  /-- The run's scratch and evidence directory. -/
  scratch : String
  base : String
  deriving Repr, DecidableEq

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

/-- The workspace a spec names, before anything is made. -/
def Spec.workspace (sp : Spec) (base : String) : Workspace :=
  let l := layout sp.root sp.keep sp.id
  { repo := sp.repo, path := l.path, branch := l.branch, scratch := l.scratch, base }

theorem Spec.workspace_repo (sp : Spec) (base : String) : (sp.workspace base).repo = sp.repo := rfl
theorem Spec.workspace_path (sp : Spec) (base : String) : (sp.workspace base).path = sp.root ++ "/" ++ sp.id := rfl
theorem Spec.workspace_branch (sp : Spec) (base : String) : (sp.workspace base).branch = "agent/" ++ sp.id := rfl
theorem Spec.workspace_scratch (sp : Spec) (base : String) : (sp.workspace base).scratch = sp.keep ++ "/" ++ sp.id := rfl
theorem Spec.workspace_base (sp : Spec) (base : String) : (sp.workspace base).base = base := rfl

/-- Two specs on one host with different task ids never share a workspace branch. -/
theorem Spec.workspace_inj {a b : Spec} {ba bb : String}
    (h : (a.workspace ba).branch = (b.workspace bb).branch) : a.id = b.id := by
  simp only [Spec.workspace_branch] at h
  exact (String.append_right_inj "agent/").mp h

/-- Non-vacuity: the layout of a concrete task is exactly what the pool's directories expect. -/
example : layout "/wt" "/kept" "t1" = { path := "/wt/t1", branch := "agent/t1", scratch := "/kept/t1" } := by decide

example : (layout "/wt" "/kept" "t1").branch ≠ (layout "/wt" "/kept" "t2").branch := by decide

example : ({ repo := "/r", id := "t1", root := "/wt", keep := "/kept" } : Spec).workspace "abc" =
    { repo := "/r", path := "/wt/t1", branch := "agent/t1", scratch := "/kept/t1", base := "abc" } := by decide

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

/-- The plumbing commands for `keepPatch`, in order: `read-tree`, `add -A`, `diff --cached`. -/
def plumbingArgs (base : String) : List (Array String) :=
  [readTreeArgs base, addAllArgs, diffCachedArgs base]

theorem plumbingArgs_eq (base : String) :
    plumbingArgs base = [readTreeArgs base, addAllArgs, diffCachedArgs base] := rfl

theorem plumbingArgs_length (base : String) : (plumbingArgs base).length = 3 := rfl

/-- The text to write into `change.patch` from a `git diff`'s answer: its stdout, and nothing when it failed (a failed diff never writes an empty or partial patch). -/
def patchFrom (r : Except String String) : Option String :=
  match r with
  | .ok p => some p
  | .error _ => none

theorem patchFrom_some (p : String) : patchFrom (.ok p) = some p := rfl

theorem patchFrom_none (e : String) : patchFrom (.error e) = none := rfl

/-- The patch text from the three plumbing steps and the fallback diff:
if every plumbing step succeeded, the `diff --cached` output; otherwise `patchFrom` of the fallback `diff`. -/
def patchOutcome (r1 r2 r3 rFallback : Except String String) : Option String :=
  match r1, r2, r3 with
  | .ok _, .ok _, .ok p => some p
  | _, _, _ => patchFrom rFallback

theorem patchOutcome_plumbing_ok (s1 s2 p : String) (rf : Except String String) :
    patchOutcome (.ok s1) (.ok s2) (.ok p) rf = some p := rfl

theorem patchOutcome_fallback_readTree (e : String) (r2 r3 rf : Except String String) :
    patchOutcome (.error e) r2 r3 rf = patchFrom rf := rfl

theorem patchOutcome_fallback_addAll (s1 e : String) (r3 rf : Except String String) :
    patchOutcome (.ok s1) (.error e) r3 rf = patchFrom rf := by
  cases r3 <;> rfl

theorem patchOutcome_fallback_diffCached (s1 s2 e : String) (rf : Except String String) :
    patchOutcome (.ok s1) (.ok s2) (.error e) rf = patchFrom rf := rfl

example : keepIndex "/k/t1" = "/k/t1/keep.idx" := by decide
example : patchPath "/k/t1" = "/k/t1/change.patch" := by decide
example : patchFrom (.ok "d") = some "d" := by decide
example : patchOutcome (.ok "") (.ok "") (.ok "p") (.error "e") = some "p" := by decide
example : patchOutcome (.ok "") (.error "e") (.ok "p") (.ok "fb") = some "fb" := by decide
example : patchOutcome (.error "e") (.ok "") (.ok "p") (.error "e2") = none := by decide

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

/-! ## Committing the worktree -/

/-- The arguments that inspect whether the worktree has anything to commit. -/
def commitStatusArgs : Array String := #["status", "--porcelain"]

theorem commitStatusArgs_eq : commitStatusArgs = #["status", "--porcelain"] := rfl

/-- Whether `git status --porcelain` reported nothing to commit. -/
def commitEmptyStatus (status : String) : Bool := (trimmed status).isEmpty

theorem commitEmptyStatus_iff {status : String} : commitEmptyStatus status = true ↔ (trimmed status).isEmpty = true := Iff.rfl

theorem commitEmptyStatus_false_iff {status : String} : commitEmptyStatus status = false ↔ (trimmed status).isEmpty = false := by
  simp [commitEmptyStatus]

/-- The arguments that stage every edit and untracked file, honouring an optional excludes file. -/
def commitAddArgs (excludesFile : Option String) : Array String :=
  match excludesFile with
  | some f => #["-c", s!"core.excludesFile={f}", "add", "-A"]
  | none => addAllArgs

theorem commitAddArgs_none : commitAddArgs none = addAllArgs := rfl

theorem commitAddArgs_some (f : String) : commitAddArgs (some f) = #["-c", s!"core.excludesFile={f}", "add", "-A"] := rfl

theorem commitAddArgs_some_mem (f : String) : s!"core.excludesFile={f}" ∈ commitAddArgs (some f) := by
  simp [commitAddArgs]

/-- The commit message: the subject's first line whole under `feat: `, then `Task-ID:`, then `Agent-Run:` only when there is a run to name. -/
def commitMessage (taskId subject : String) (agentRun : Option String) : String :=
  let firstLine := (subject.splitOn "\n").headD ""
  let run := match agentRun with
    | some r => "\nAgent-Run: " ++ r
    | none => ""
  "feat: " ++ firstLine ++ "\n\nTask-ID: " ++ taskId ++ run

theorem commitMessage_none (taskId subject : String) :
    commitMessage taskId subject none = "feat: " ++ (subject.splitOn "\n").headD "" ++ "\n\nTask-ID: " ++ taskId := by
  simp [commitMessage]

theorem commitMessage_some (taskId subject r : String) :
    commitMessage taskId subject (some r) = "feat: " ++ (subject.splitOn "\n").headD "" ++ "\n\nTask-ID: " ++ taskId ++ "\nAgent-Run: " ++ r := by
  simp [commitMessage, String.append_assoc]

/-- The arguments that commit the staged worktree with the formatted message. -/
def commitArgs (taskId subject : String) (agentRun : Option String) : Array String :=
  #["commit", "-q", "-m", commitMessage taskId subject agentRun]

theorem commitArgs_eq (taskId subject : String) (agentRun : Option String) :
    commitArgs taskId subject agentRun = #["commit", "-q", "-m", commitMessage taskId subject agentRun] := rfl

theorem commitArgs_mem_message (taskId subject : String) (agentRun : Option String) :
    commitMessage taskId subject agentRun ∈ commitArgs taskId subject agentRun := by
  simp [commitArgs]

/-- The arguments that read the new HEAD commit sha. -/
def revParseHeadArgs : Array String := #["rev-parse", "HEAD"]

theorem revParseHeadArgs_eq : revParseHeadArgs = #["rev-parse", "HEAD"] := rfl

example : commitStatusArgs = #["status", "--porcelain"] := by decide
example : commitAddArgs none = #["add", "-A"] := by decide
example : commitAddArgs (some "/ex") = #["-c", "core.excludesFile=/ex", "add", "-A"] := by decide
example : revParseHeadArgs = #["rev-parse", "HEAD"] := by decide
example : commitArgs "t1" "subj" none = #["commit", "-q", "-m", commitMessage "t1" "subj" none] := rfl


/-! ## Monadic orchestration over effect ports -/

/-- Run a command via `runProc`; exit code, stdout and stderr, never an exception for a non-zero exit. -/
def execM {m : Type → Type} [Functor m]
    (runProc : IO.Process.SpawnArgs → m IO.Process.Output)
    (cmd : String) (args : Array String) (cwd : Option String := none)
    (env : Array (String × Option String) := #[]) : m (UInt32 × String × String) :=
  (fun o => (o.exitCode, o.stdout, o.stderr)) <$> runProc { cmd, args, cwd, env }

/-- Run `git` in `dir` via `runExec`: stdout on exit 0, else trimmed stderr. -/
def gitM {m : Type → Type} [Functor m]
    (runExec : String → Array String → Option String → Array (String × Option String) → m (UInt32 × String × String))
    (dir : String) (args : Array String) (env : Array (String × Option String) := #[]) :
    m (Except String String) :=
  (fun (c, o, e) => gitResult c o e) <$> runExec "git" (inDir dir args) none env

/-- Make the workspace over effect ports. `onMade` receives the `Workspace` before `git worktree add` runs so cleanup can run after a partial failure. -/
def prepareM {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (createDirAll : String → m Unit)
    (runGit : String → Array String → Array (String × Option String) → m (Except String String))
    (runExec : String → Array String → Option String → Array (String × Option String) → m (UInt32 × String × String))
    (sp : Spec) (onMade : Workspace → m Unit) : m (Except String Workspace) := do
  match cloneCheck sp.repo (← pathExists sp.repo) with
  | .error e => pure (.error e)
  | .ok () =>
    match baseOf sp.remote sp.baseBranch sp.repo (← runGit sp.repo (baseArgs sp.remote sp.baseBranch) #[]) with
    | .error e => pure (.error e)
    | .ok base =>
      let ws := sp.workspace base
      createDirAll ws.scratch
      createDirAll sp.root
      onMade ws
      match madeOf (layout sp.root sp.keep sp.id) (← runGit sp.repo (worktreeAddArgs (layout sp.root sp.keep sp.id) base) #[]) with
      | .error e => pure (.error e)
      | .ok () =>
        match prebuildCommand sp.prebuild with
        | none => pure (.ok ws)
        | some (c, rest) =>
          let (code, out, err) ← runExec c rest (some ws.path) #[]
          match prebuildResult code out err with
          | .ok () => pure (.ok ws)
          | .error e => pure (.error e)

/-- Write `change.patch` using a throwaway index, falling back to `git diff` if plumbing fails, then remove the throwaway index. -/
def keepPatchM {m : Type → Type} [Monad m]
    (runGit : String → Array String → Array (String × Option String) → m (Except String String))
    (writeFile : String → String → m Unit)
    (removeFile : String → m Unit)
    (ws : Workspace) : m Unit := do
  let env := keepEnv ws.scratch
  let r1 ← runGit ws.path (readTreeArgs ws.base) env
  let r2 ← if r1.isOk then runGit ws.path addAllArgs env else pure r1
  let r3 ← if r2.isOk then runGit ws.path (diffCachedArgs ws.base) env else pure r2
  let patch ← match r3 with
    | .ok p => pure (some p)
    | .error _ => pure (patchFrom (← runGit ws.path (diffArgs ws.base) #[]))
  if let some p := patch then writeFile (patchPath ws.scratch) p
  removeFile (keepIndex ws.scratch)

/-- Tear the workspace down over effect ports. Idempotent; `branchDeleteArgs` runs only when `branchGoes landed` is true. -/
def cleanupM {m : Type → Type} [Monad m]
    (pathExists : String → m Bool)
    (keepPatch : Workspace → m Unit)
    (runGit : String → Array String → Array (String × Option String) → m (Except String String))
    (ws : Workspace) (landed : Bool) : m (List String) := do
  let problems ← if ← pathExists ws.path then
      keepPatch ws
      let _ ← runGit ws.repo (removeArgs ws.path) #[]
      pure (leftover ws.path (← pathExists ws.path))
    else
      pure []
  if branchGoes landed then
    let _ ← runGit ws.repo (branchDeleteArgs ws.branch) #[]
  pure problems

theorem execM_const {m : Type → Type} [Monad m] [LawfulMonad m]
    (out : IO.Process.Output) (cmd : String) (args : Array String)
    (cwd : Option String) (env : Array (String × Option String)) :
    execM (m := m) (fun _ => pure out) cmd args cwd env = pure (out.exitCode, out.stdout, out.stderr) := by
  simp [execM]

theorem gitM_const {m : Type → Type} [Monad m] [LawfulMonad m]
    (c : UInt32) (o e : String) (dir : String) (args : Array String)
    (env : Array (String × Option String)) :
    gitM (m := m) (fun _ _ _ _ => pure (c, o, e)) dir args env = pure (gitResult c o e) := by
  simp [gitM]

theorem prepareM_missing_clone {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : String → m Unit)
    (runGit : String → Array String → Array (String × Option String) → m (Except String String))
    (runExec : String → Array String → Option String → Array (String × Option String) → m (UInt32 × String × String))
    (sp : Spec) (onMade : Workspace → m Unit) :
    prepareM (m := m) (fun _ => pure false) createDirAll runGit runExec sp onMade =
      pure (.error s!"the project's clone {sp.repo} does not exist") := by
  simp [prepareM, cloneCheck]

theorem prepareM_base_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : String → m Unit)
    (runExec : String → Array String → Option String → Array (String × Option String) → m (UInt32 × String × String))
    (sp : Spec) (onMade : Workspace → m Unit) (e : String) :
    prepareM (m := m) (fun _ => pure true) createDirAll (fun _ _ _ => pure (.error e)) runExec sp onMade =
      pure (.error s!"cannot find {sp.remote}/{sp.baseBranch} in {sp.repo}: {e}") := by
  simp [prepareM, cloneCheck, baseOf]

theorem prepareM_no_prebuild {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDirAll : String → m Unit)
    (runExec : String → Array String → Option String → Array (String × Option String) → m (UInt32 × String × String))
    (sp : Spec) (onMade : Workspace → m Unit) (base : String)
    (hpre : prebuildCommand sp.prebuild = none) :
    prepareM (m := m) (fun _ => pure true) createDirAll (fun _ _ _ => pure (.ok base)) runExec sp onMade =
      (do
        let ws := sp.workspace (trimmed base)
        createDirAll ws.scratch
        createDirAll sp.root
        onMade ws
        pure (.ok ws)) := by
  simp [prepareM, cloneCheck, baseOf, madeOf, hpre]

theorem keepPatchM_plumbing_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (writeFile : String → String → m Unit) (removeFile : String → m Unit)
    (ws : Workspace) (p : String) :
    keepPatchM (m := m) (fun _ _ _ => pure (.ok p)) writeFile removeFile ws =
      (do writeFile (patchPath ws.scratch) p; removeFile (keepIndex ws.scratch)) := by
  simp [keepPatchM, Except.isOk, Except.toBool]

theorem keepPatchM_fallback_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (writeFile : String → String → m Unit) (removeFile : String → m Unit)
    (ws : Workspace) (e : String) :
    keepPatchM (m := m) (fun _ _ _ => pure (.error e)) writeFile removeFile ws =
      removeFile (keepIndex ws.scratch) := by
  simp [keepPatchM, Except.isOk, Except.toBool, patchFrom]

theorem cleanupM_absent {m : Type → Type} [Monad m] [LawfulMonad m]
    (keepPatch : Workspace → m Unit)
    (runGit : String → Array String → Array (String × Option String) → m (Except String String))
    (ws : Workspace) :
    cleanupM (m := m) (fun _ => pure false) keepPatch runGit ws false = pure [] := by
  simp [cleanupM, branchGoes]

theorem cleanupM_absent_landed {m : Type → Type} [Monad m] [LawfulMonad m]
    (keepPatch : Workspace → m Unit)
    (runGit : String → Array String → Array (String × Option String) → m (Except String String))
    (ws : Workspace) :
    cleanupM (m := m) (fun _ => pure false) keepPatch runGit ws true =
      (do let _ ← runGit ws.repo (branchDeleteArgs ws.branch) #[]; pure []) := by
  simp [cleanupM, branchGoes]

theorem cleanupM_present_leftover {m : Type → Type} [Monad m] [LawfulMonad m]
    (keepPatch : Workspace → m Unit)
    (runGit : String → Array String → Array (String × Option String) → m (Except String String))
    (ws : Workspace) :
    cleanupM (m := m) (fun _ => pure true) keepPatch runGit ws false =
      (do keepPatch ws; let _ ← runGit ws.repo (removeArgs ws.path) #[]; pure (leftover ws.path true)) := by
  simp [cleanupM, branchGoes]

/-- Non-vacuity: `execM`, `gitM`, `prepareM`, `keepPatchM`, and `cleanupM` execute as specified on `Id`. -/
example : Id.run (execM (m := Id) (fun _ => pure { exitCode := 0, stdout := "ok", stderr := "" }) "echo" #["ok"]) = (0, "ok", "") := by
  decide +kernel
example : (match Id.run (gitM (m := Id) (fun _ _ _ _ => pure (0, "abc", "")) "/r" #["status"]) with
    | .ok s => s == "abc"
    | .error _ => false) = true := by
  decide +kernel
example : (match Id.run (prepareM (m := Id) (fun _ => pure false) (fun _ => pure ())
      (fun _ _ _ => pure (.ok "")) (fun _ _ _ _ => pure (0, "", ""))
      { repo := "/r", id := "t1", root := "/wt", keep := "/k" } (fun _ => pure ())) with
    | .error e => e == "the project's clone /r does not exist"
    | .ok _ => false) = true := by
  decide +kernel
example : Id.run (cleanupM (m := Id) (fun _ => pure false) (fun _ => pure ())
      (fun _ _ _ => pure (.ok ""))
      { repo := "/r", path := "/wt/t1", branch := "agent/t1", scratch := "/k/t1", base := "abc" } false) = [] := by
  decide +kernel

/-! ## IO-specialized workspace port wrappers (`ioExec`, `ioGit`, `ioPrepare`, `ioKeepPatch`, `ioCleanup`) -/

/-- Run a command in `IO`; stdout, stderr, and exit code, never throwing on a non-zero exit. -/
def ioExec (cmd : String) (args : Array String) (cwd : Option String := none)
    (env : Array (String × Option String) := #[]) : IO (UInt32 × String × String) :=
  execM IO.Process.output cmd args cwd env

/-- Run `git` in `dir` in `IO`: stdout on exit 0, else trimmed stderr. -/
def ioGit (dir : String) (args : Array String) (env : Array (String × Option String) := #[]) :
    IO (Except String String) :=
  gitM (fun c a cwd e => ioExec c a cwd e) dir args env

/-- Make the workspace in `IO`. `onMade` receives the `Workspace` before `git worktree add` runs so cleanup can run after a partial failure. -/
def ioPrepare (sp : Spec) (onMade : Workspace → IO Unit) : IO (Except String Workspace) :=
  prepareM (m := IO) (fun p => System.FilePath.pathExists p) (fun p => IO.FS.createDirAll p)
    (fun d a e => ioGit d a e) (fun c a cwd e => ioExec c a cwd e) sp onMade

/-- Write `change.patch` in `IO` using a throwaway index, falling back to `git diff` if plumbing fails, then remove the throwaway index. -/
def ioKeepPatch (ws : Workspace) : IO Unit :=
  keepPatchM (m := IO) (fun d a e => ioGit d a e) (fun p s => IO.FS.writeFile p s)
    (fun p => try IO.FS.removeFile p catch _ => pure ()) ws

/-- Tear the workspace down in `IO`. Idempotent; `branchDeleteArgs` runs only when `branchGoes landed` is true. -/
def ioCleanup (ws : Workspace) (landed : Bool) : IO (List String) :=
  cleanupM (m := IO) (fun p => System.FilePath.pathExists p) ioKeepPatch (fun d a e => ioGit d a e) ws landed

/-- `ioExec` delegates to `execM IO.Process.output`. -/
theorem ioExec_eq (cmd : String) (args : Array String) (cwd : Option String)
    (env : Array (String × Option String)) :
    ioExec cmd args cwd env = execM IO.Process.output cmd args cwd env := rfl

/-- `ioGit` delegates to `gitM ioExec`. -/
theorem ioGit_eq (dir : String) (args : Array String) (env : Array (String × Option String)) :
    ioGit dir args env = gitM (fun c a cwd e => ioExec c a cwd e) dir args env := rfl

/-- `ioPrepare` delegates to `prepareM` with `System.FilePath.pathExists`, `IO.FS.createDirAll`, `ioGit`, and `ioExec`. -/
theorem ioPrepare_eq (sp : Spec) (onMade : Workspace → IO Unit) :
    ioPrepare sp onMade =
      prepareM (m := IO) (fun p => System.FilePath.pathExists p) (fun p => IO.FS.createDirAll p)
        (fun d a e => ioGit d a e) (fun c a cwd e => ioExec c a cwd e) sp onMade := rfl

/-- `ioKeepPatch` delegates to `keepPatchM` with `ioGit`, `IO.FS.writeFile`, and best-effort `IO.FS.removeFile`. -/
theorem ioKeepPatch_eq (ws : Workspace) :
    ioKeepPatch ws =
      keepPatchM (m := IO) (fun d a e => ioGit d a e) (fun p s => IO.FS.writeFile p s)
        (fun p => try IO.FS.removeFile p catch _ => pure ()) ws := rfl

/-- `ioCleanup` delegates to `cleanupM` with `System.FilePath.pathExists`, `ioKeepPatch`, and `ioGit`. -/
theorem ioCleanup_eq (ws : Workspace) (landed : Bool) :
    ioCleanup ws landed =
      cleanupM (m := IO) (fun p => System.FilePath.pathExists p) ioKeepPatch (fun d a e => ioGit d a e) ws landed := rfl

/-- Non-vacuity: `ioExec`, `ioGit`, `ioPrepare`, `ioKeepPatch`, and `ioCleanup` instantiate cleanly on concrete inputs. -/
example :
    let sp : Spec := { repo := "/r", id := "t1", root := "/wt", keep := "/k" }
    let ws : Workspace := { repo := "/r", path := "/wt/t1", branch := "agent/t1", scratch := "/k/t1", base := "abc" }
    ioExec "git" #["status"] none #[] = execM IO.Process.output "git" #["status"] none #[] ∧
      ioGit "/r" #["status"] #[] = gitM (fun c a cwd e => ioExec c a cwd e) "/r" #["status"] #[] ∧
      ioPrepare sp (fun _ => pure ()) =
        prepareM (m := IO) (fun p => System.FilePath.pathExists p) (fun p => IO.FS.createDirAll p)
          (fun d a e => ioGit d a e) (fun c a cwd e => ioExec c a cwd e) sp (fun _ => pure ()) ∧
      ioKeepPatch ws =
        keepPatchM (m := IO) (fun d a e => ioGit d a e) (fun p s => IO.FS.writeFile p s)
          (fun p => try IO.FS.removeFile p catch _ => pure ()) ws ∧
      ioCleanup ws false =
        cleanupM (m := IO) (fun p => System.FilePath.pathExists p) ioKeepPatch (fun d a e => ioGit d a e) ws false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end LungSpec.OrchestrateWorkspacePlan

end
