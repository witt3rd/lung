import LungSpec.WorkSetup
import LungSpec.WorkRun
import LungSpec.ProcProgress
/-! # WorkCalls: the process each setup step of `lung-work run` starts (decision 0043; item W1 of docs/studies/unverified-mass/part-b.md)

`Lung.WorkMain.run` used to write, step by step, the command, the arguments, the directory and the environment of every process the setup starts. Here they are data: `Call` is one process, `Setup` what the
run knows so far, `stepCall` the process of a `WorkSetup.Step` (none for the two steps that start nothing, or when the step has nothing to run), and the other named calls the setup makes between the steps
(`fetchCall`, `refsCall`, `scratchCall`, `claimVarCall`, `headCall`, `targetsCall`). The interpreter only performs a `Call` and gives its exit code to `WorkSteps.gate`.

What is proved: `stepCall_project` and `stepCall_repo` (the project and repo steps start nothing), `stepCall_worktree_own` and `stepCall_worktree_foreign` (the tool's own project switches through `scripts/wt`, any
other project through `git worktree add`), `stepCall_foreign_no_wt` (a foreign project's tool, worktree, prep and build never call `scripts/wt`), `stepCall_prep_none`
and `stepCall_build_none` (no command, no targets: no call), `stepCall_prep_bounded` and `stepCall_build_bounded` (each runs under `timeout --foreground <seconds>`, in the worktree, under the toolchain's
environment), `stepCall_hook_bounded` and `hookCallIf_iff` (the repository's own hook, for any project, under the prep's bound), `stepCall_tool` and `stepCall_cache` (the executable test of the tool's `scripts/task`; the clone made by `pool/repo-cache` for the project with the URL handed in the environment).
Not proved: that the real commands do what the arguments ask (that is `scripts/test_work.sh`, which runs the real tools). -/
namespace LungSpec.WorkCalls
open WorkSetup

/-- A process to start: the command, its arguments, the directory it runs in and the variables it sets (`none` unsets). -/
structure Call where
  cmd : String
  args : List String
  cwd : Option String := none
  env : List (String × Option String) := []
  deriving DecidableEq, Repr

/-- What the run knows when a step starts (the fields not yet known are empty). -/
structure Setup where
  foreign : Bool := false
  project : String := ""
  tool : String := ""
  url : String := ""
  repo : String := ""
  branch : String := ""
  claim : String := ""
  work : String := ""
  penv : List (String × Option String) := []
  prep : Option String := none
  prepSecs : Nat := 0
  buildSecs : Nat := 0
  targets : List String := []

/-- The prebuild's targets: what `scripts/gate-finish.py` of the worktree names as its `BUILD`. -/
def targetsScript : String :=
  "import importlib.util as u, sys\ns = u.spec_from_file_location('g', sys.argv[1] + '/scripts/gate-finish.py'); m = u.module_from_spec(s); s.loader.exec_module(m); print(*m.BUILD)"

def fetchCall (repo : String) : Call := { cmd := "timeout", args := ["60", "git", "-C", repo, "fetch", "-q", "origin", "main"] }
def refsCall (repo : String) : Call := { cmd := "git", args := ["-C", repo, "for-each-ref", "--format=%(refname:short)", "refs/heads/"] }
def scratchCall (tmp : String) : Call := { cmd := "mktemp", args := ["-d", tmp ++ "/lung-run.XXXXXX"] }
def headCall (work : String) : Call := { cmd := "git", args := ["-C", work, "rev-parse", "HEAD"] }
def targetsCall (work : String) : Call := { cmd := "python3", args := ["-c", targetsScript, work] }
/-- The claim's id recorded as a variable of the tool's own worktree. -/
def claimVarCall (x : Setup) : Call :=
  { cmd := "scripts/wt", args := ["config", "state", "vars", "set", "claim=" ++ x.claim, "--branch", x.branch], cwd := some x.repo }

/-- The tool checkout's executable test (`scripts/task`), the clone `pool/repo-cache` makes (its URL in the environment), the worktree. -/
def toolCall (x : Setup) : Call := { cmd := "test", args := ["-x", x.tool ++ "/scripts/task"] }
def cacheCall (x : Setup) : Call := { cmd := x.tool ++ "/pool/repo-cache", args := [x.project], env := [("LUNG_REPO_URL", some x.url)] }
def worktreeCall (x : Setup) : Call :=
  if x.foreign then { cmd := "git", args := ["-C", x.repo, "worktree", "add", "-q", x.work, "-b", x.branch, "origin/main"] }
  else { cmd := "scripts/wt", args := ["switch", "-c", x.branch, "--base", "origin/main", "--no-cd", "--yes", "--format", "json"], cwd := some x.repo }

/-- The repository's own prepare hook, for any project: under the prep's harness-time bound, in the worktree, with the toolchain's environment. Its exit code is no verdict (`WorkSetup.next_hook`). -/
def hookCall (x : Setup) : Call :=
  { cmd := "timeout", args := ["--foreground", toString x.prepSecs, "./.land/land.d/prepare"], cwd := some x.work, env := x.penv }

/-- The hook's process when the worktree has the hook (`WorkSteps.runsHook`), whatever the project: none otherwise. -/
def hookCallIf (x : Setup) (hasHook : Bool) : Option Call := if hasHook then some (hookCall x) else none

/-- The prep: none when the host has no command for the project. -/
def prepCall (x : Setup) : Option Call :=
  match x.prep with
  | some p => some { cmd := "timeout", args := ["--foreground", toString x.prepSecs, "bash", "-c", p], cwd := some x.work, env := x.penv }
  | none => none

/-- The prebuild: none when the worktree names no target. -/
def buildCall (x : Setup) : Option Call :=
  match x.targets with
  | [] => none
  | ts => some { cmd := "timeout", args := ["--foreground", toString x.buildSecs, "mise", "exec", "--"] ++ ts, cwd := some x.work, env := x.penv }

/-- The repository's own prepare hook watched by `ProcProgress` (no `timeout --foreground` wrapper), in the worktree, with the toolchain's environment. -/
def hookCallWatched (x : Setup) : Call :=
  { cmd := "./.land/land.d/prepare", args := [], cwd := some x.work, env := x.penv }

/-- The `ProcProgress`-watched hook process when the worktree has the hook, whatever the project: none otherwise. -/
def hookCallIfWatched (x : Setup) (hasHook : Bool) : Option Call :=
  if hasHook then some (hookCallWatched x) else none

/-- The prep watched by `ProcProgress` (no `timeout --foreground` wrapper): none when the host has no command for the project. -/
def prepCallWatched (x : Setup) : Option Call :=
  match x.prep with
  | some p => some { cmd := "bash", args := ["-c", p], cwd := some x.work, env := x.penv }
  | none => none

/-- The prebuild watched by `ProcProgress` (no `timeout --foreground` wrapper): none when the worktree names no target. -/
def buildCallWatched (x : Setup) : Option Call :=
  match x.targets with
  | [] => none
  | ts => some { cmd := "mise", args := ["exec", "--"] ++ ts, cwd := some x.work, env := x.penv }

/-- The `ProcProgress.Kind` for a watched setup step (`hook` and `prep` share `.prep`, `build` is `.build`). -/
def watchKindOf : Step → Option ProcProgress.Kind
  | .hook => some .prep
  | .prep => some .prep
  | .build => some .build
  | _ => none

/-- **The process of a setup step**: none for `project` and `repo` (they test a value), for a `prep` with no command and a `build` with no targets. -/
def stepCall (x : Setup) : Step → Option Call
  | .project => none
  | .tool => some (toolCall x)
  | .cache => some (cacheCall x)
  | .repo => none
  | .worktree => some (worktreeCall x)
  | .hook => some (hookCall x)
  | .prep => prepCall x
  | .build => buildCall x

/-- **The process of a setup step under `ProcProgress` watching**: identical to `stepCall` except `hook`, `prep`, and `build` run directly without `timeout --foreground`. -/
def stepCallWatched (x : Setup) : Step → Option Call
  | .hook => some (hookCallWatched x)
  | .prep => prepCallWatched x
  | .build => buildCallWatched x
  | s => stepCall x s

/-! The run's knowledge grows step by step: each update is a function here, so the interpreter builds no record of its own. -/
def Setup.start (foreign : Bool) (project tool : String) (prep : Option String) : Setup := { foreign, project, tool, prep }
def Setup.withUrl (x : Setup) (url : String) : Setup := { x with url }
def Setup.withRepo (x : Setup) (repo : String) : Setup := { x with repo }
def Setup.withBranch (x : Setup) (branch claim : String) : Setup := { x with branch, claim }
def Setup.withWork (x : Setup) (work : String) : Setup := { x with work }
def Setup.withEnv (x : Setup) (penv : List (String × Option String)) (prepSecs buildSecs : Nat) : Setup := { x with penv, prepSecs, buildSecs }
def Setup.withTargets (x : Setup) (targets : List String) : Setup := { x with targets }

/-- **The processes the steps that run start, in the order of the steps.** -/
def callsOf (x : Setup) (cfg : Cfg) : List Call := (steps cfg).filterMap (stepCall x)

/-- **The processes the steps that run start under `ProcProgress` watching, in the order of the steps.** -/
def callsOfWatched (x : Setup) (cfg : Cfg) : List Call := (steps cfg).filterMap (stepCallWatched x)

theorem stepCall_project (x : Setup) : stepCall x .project = none := rfl

theorem stepCall_repo (x : Setup) : stepCall x .repo = none := rfl

theorem stepCall_tool (x : Setup) : stepCall x .tool = some { cmd := "test", args := ["-x", x.tool ++ "/scripts/task"] } := rfl

theorem stepCall_cache (x : Setup) :
    stepCall x .cache = some { cmd := x.tool ++ "/pool/repo-cache", args := [x.project], env := [("LUNG_REPO_URL", some x.url)] } := rfl

/-- **The tool's own project is switched through `scripts/wt`, in the clone.** -/
theorem stepCall_worktree_own (x : Setup) (h : x.foreign = false) :
    stepCall x .worktree = some { cmd := "scripts/wt", args := ["switch", "-c", x.branch, "--base", "origin/main", "--no-cd", "--yes", "--format", "json"], cwd := some x.repo } := by
  simp [stepCall, worktreeCall, h]

/-- **Any other project gets `git worktree add` of the run's branch from `origin/main`.** -/
theorem stepCall_worktree_foreign (x : Setup) (h : x.foreign = true) :
    stepCall x .worktree = some { cmd := "git", args := ["-C", x.repo, "worktree", "add", "-q", x.work, "-b", x.branch, "origin/main"] } := by
  simp [stepCall, worktreeCall, h]

/-- **A foreign project never calls `scripts/wt`**, at any step. -/
theorem stepCall_foreign_no_wt (x : Setup) (h : x.foreign = true) (s : Step) (hs : s ≠ .cache) (c : Call) (hc : stepCall x s = some c) : c.cmd ≠ "scripts/wt" := by
  cases s with
  | project => simp [stepCall] at hc
  | repo => simp [stepCall] at hc
  | tool => simp [stepCall, toolCall] at hc; subst hc; simp
  | cache => exact absurd rfl hs
  | worktree => simp [stepCall, worktreeCall, h] at hc; subst hc; simp
  | hook => simp [stepCall, hookCall] at hc; subst hc; simp
  | prep =>
    cases hp : x.prep with
    | none => simp [stepCall, prepCall, hp] at hc
    | some p => simp [stepCall, prepCall, hp] at hc; subst hc; simp
  | build =>
    cases ht : x.targets with
    | nil => simp [stepCall, buildCall, ht] at hc
    | cons t ts => simp [stepCall, buildCall, ht] at hc; subst hc; simp

theorem stepCall_prep_none (x : Setup) (h : x.prep = none) : stepCall x .prep = none := by simp [stepCall, prepCall, h]

theorem stepCall_build_none (x : Setup) (h : x.targets = []) : stepCall x .build = none := by simp [stepCall, buildCall, h]

/-- **The prep runs under `timeout --foreground <seconds>`, in the worktree, with the toolchain's environment.** -/
theorem stepCall_prep_bounded (x : Setup) (p : String) (h : x.prep = some p) :
    stepCall x .prep = some { cmd := "timeout", args := ["--foreground", toString x.prepSecs, "bash", "-c", p], cwd := some x.work, env := x.penv } := by
  simp [stepCall, prepCall, h]

/-- **The prebuild runs under `timeout --foreground <seconds> mise exec --` the targets, in the worktree, with the toolchain's environment.** -/
theorem stepCall_build_bounded (x : Setup) (t : String) (ts : List String) (h : x.targets = t :: ts) :
    stepCall x .build = some { cmd := "timeout", args := ["--foreground", toString x.buildSecs, "mise", "exec", "--"] ++ (t :: ts), cwd := some x.work, env := x.penv } := by
  simp [stepCall, buildCall, h]

/-- **The repository's hook runs under `timeout --foreground <prep seconds>`, in the worktree, with the toolchain's environment.** -/
theorem stepCall_hook_bounded (x : Setup) :
    stepCall x .hook = some { cmd := "timeout", args := ["--foreground", toString x.prepSecs, "./.land/land.d/prepare"], cwd := some x.work, env := x.penv } := rfl

/-- **A worktree without the hook starts no process for it; with it, any project gets the step's bounded call.** -/
theorem hookCallIf_iff (x : Setup) : hookCallIf x false = none ∧ hookCallIf x true = stepCall x .hook := ⟨rfl, rfl⟩

/-- **Watched `hook`, `prep`, and `build` calls run directly without `timeout --foreground`.** -/
theorem stepCallWatched_hook (x : Setup) :
    stepCallWatched x .hook = some { cmd := "./.land/land.d/prepare", args := [], cwd := some x.work, env := x.penv } := rfl

theorem hookCallIfWatched_iff (x : Setup) :
    hookCallIfWatched x false = none ∧ hookCallIfWatched x true = stepCallWatched x .hook := ⟨rfl, rfl⟩

theorem stepCallWatched_prep_none (x : Setup) (h : x.prep = none) : stepCallWatched x .prep = none := by
  simp [stepCallWatched, prepCallWatched, h]

theorem stepCallWatched_prep (x : Setup) (p : String) (h : x.prep = some p) :
    stepCallWatched x .prep = some { cmd := "bash", args := ["-c", p], cwd := some x.work, env := x.penv } := by
  simp [stepCallWatched, prepCallWatched, h]

theorem stepCallWatched_build_none (x : Setup) (h : x.targets = []) : stepCallWatched x .build = none := by
  simp [stepCallWatched, buildCallWatched, h]

theorem stepCallWatched_build (x : Setup) (t : String) (ts : List String) (h : x.targets = t :: ts) :
    stepCallWatched x .build = some { cmd := "mise", args := ["exec", "--"] ++ (t :: ts), cwd := some x.work, env := x.penv } := by
  simp [stepCallWatched, buildCallWatched, h]

/-- **No watched setup step (outside `.cache`) ever invokes `timeout`.** -/
theorem stepCallWatched_no_timeout (x : Setup) (s : Step) (hs : s ≠ .cache) (c : Call) (hc : stepCallWatched x s = some c) :
    c.cmd ≠ "timeout" := by
  cases s with
  | project => simp [stepCallWatched, stepCall] at hc
  | repo => simp [stepCallWatched, stepCall] at hc
  | tool => simp [stepCallWatched, stepCall, toolCall] at hc; subst hc; simp
  | cache => exact absurd rfl hs
  | worktree =>
    by_cases hf : x.foreign = true
    · simp [stepCallWatched, stepCall, worktreeCall, hf] at hc; subst hc; simp
    · simp [stepCallWatched, stepCall, worktreeCall, hf] at hc; subst hc; simp
  | hook => simp [stepCallWatched, hookCallWatched] at hc; subst hc; simp
  | prep =>
    cases hp : x.prep with
    | none => simp [stepCallWatched, prepCallWatched, hp] at hc
    | some p => simp [stepCallWatched, prepCallWatched, hp] at hc; subst hc; simp
  | build =>
    cases ht : x.targets with
    | nil => simp [stepCallWatched, buildCallWatched, ht] at hc
    | cons t ts => simp [stepCallWatched, buildCallWatched, ht] at hc; subst hc; simp

/-- **A foreign project under `ProcProgress` watching still never calls `scripts/wt`.** -/
theorem stepCallWatched_foreign_no_wt (x : Setup) (h : x.foreign = true) (s : Step) (hs : s ≠ .cache) (c : Call)
    (hc : stepCallWatched x s = some c) : c.cmd ≠ "scripts/wt" := by
  cases s with
  | hook => simp [stepCallWatched, hookCallWatched] at hc; subst hc; simp
  | prep =>
    cases hp : x.prep with
    | none => simp [stepCallWatched, prepCallWatched, hp] at hc
    | some p => simp [stepCallWatched, prepCallWatched, hp] at hc; subst hc; simp
  | build =>
    cases ht : x.targets with
    | nil => simp [stepCallWatched, buildCallWatched, ht] at hc
    | cons t ts => simp [stepCallWatched, buildCallWatched, ht] at hc; subst hc; simp
  | project | tool | cache | repo | worktree =>
    exact stepCall_foreign_no_wt x h _ hs c hc

theorem watchKindOf_watched :
    watchKindOf .hook = some .prep ∧ watchKindOf .prep = some .prep ∧ watchKindOf .build = some .build :=
  ⟨rfl, rfl, rfl⟩

/-! ## Non-vacuity -/

/-- A run of the tool's own project, with a prep and one target. -/
def ownRun : Setup := { project := "p", repo := "/r", branch := "agent/i", claim := "i", work := "/w", prep := some "make", prepSecs := 5, buildSecs := 7, targets := ["t"] }

example : (stepCall ownRun .worktree).map (·.cmd) = some "scripts/wt" := by decide
example : (stepCall { ownRun with foreign := true } .worktree).map (·.cmd) = some "git" := by decide
example : stepCall { ownRun with foreign := true } .tool ≠ none := by decide
example : (callsOf { ownRun with foreign := true } ⟨true, true, true, true, true, false⟩).map (·.cmd) = ["test", "git", "timeout"] := by decide
example : (callsOf ownRun ⟨false, true, true, true, true, false⟩).map (·.cmd) = ["scripts/wt", "timeout", "timeout"] := by decide
example : (callsOf { ownRun with foreign := true } ⟨true, true, true, true, true, true⟩).map (·.cmd) = ["test", "git", "timeout", "timeout"] := by decide
example : (stepCall ownRun .hook).map (·.args) = some ["--foreground", "5", "./.land/land.d/prepare"] := by decide
example : stepCall { ownRun with prep := none } .prep = none ∧ stepCall { ownRun with targets := [] } .build = none := by decide
example : (stepCall ownRun .prep).map (·.args) = some ["--foreground", "5", "bash", "-c", "make"] := by decide
example : (stepCall ownRun .build).map (·.args) = some ["--foreground", "7", "mise", "exec", "--", "t"] := by decide
example : (stepCall { ownRun with tool := "/t", url := "u" } .cache).map (·.env) = some [("LUNG_REPO_URL", some "u")] := by decide
example : (claimVarCall ownRun).args = ["config", "state", "vars", "set", "claim=i", "--branch", "agent/i"] := by decide
example : (fetchCall "/r").args.head? = some "60" ∧ (scratchCall "/tmp").args = ["-d", "/tmp/lung-run.XXXXXX"] := by decide
example : (stepCallWatched ownRun .hook).map (·.cmd) = some "./.land/land.d/prepare" ∧ (stepCallWatched ownRun .hook).map (·.args) = some [] := by decide
example : (stepCallWatched ownRun .prep).map (·.cmd) = some "bash" ∧ (stepCallWatched ownRun .prep).map (·.args) = some ["-c", "make"] := by decide
example : (stepCallWatched ownRun .build).map (·.cmd) = some "mise" ∧ (stepCallWatched ownRun .build).map (·.args) = some ["exec", "--", "t"] := by decide
example : hookCallIfWatched ownRun false = none ∧ hookCallIfWatched ownRun true = stepCallWatched ownRun .hook := by decide
example : (callsOfWatched { ownRun with foreign := true } ⟨true, true, true, true, true, true⟩).map (·.cmd) = ["test", "git", "./.land/land.d/prepare", "bash"] := by decide
example : (callsOfWatched ownRun ⟨false, true, true, true, true, false⟩).map (·.cmd) = ["scripts/wt", "bash", "mise"] := by decide

end LungSpec.WorkCalls
