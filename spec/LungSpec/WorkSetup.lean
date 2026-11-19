/-! # LungSpec.WorkSetup: the worker's setup steps and what each failure becomes

The setup of `pool/claim` between the heading "(6) run" and the agent launch, as a proved state machine (decision 0043; UNWIRED: nothing imports this module yet; `Lung.WorkSetupCheck` compares it with a bash
reimplementation of the claim's sequence). Each step runs once, in this order, and the first that fails reports a typed `blocked` end (`fin '{"outcome":"blocked","kind":K}'`) and exits: no later step runs.

| step       | claim                                                                                 | runs when                                   | kind on failure     |
|------------|---------------------------------------------------------------------------------------|---------------------------------------------|---------------------|
| `project`  | `[ "$project" != bad ]`                                                               | always                                      | `badProject`        |
| `tool`     | `[ -x "$tool/scripts/task" ]` (no lung clone to run scripts/task from)                | the project is foreign (not `lung`)         | `noRepoForProject`  |
| `cache`    | `repo=$("$HERE/repo-cache" "$project")`                                               | foreign and no repository path is known     | `repoUnreadable`    |
| `repo`     | `[ -z "$repo" ]` is a refusal                                                         | always                                      | `noRepoForProject`  |
| `worktree` | `wtr switch -c ...` (lung) or `git worktree add ...` (foreign)                        | always                                      | `worktreeFailed`    |
| `hook`     | the repository's own `.land/land.d/prepare` (executable, in the worktree)             | the worktree has the hook, ANY project      | none (see below)    |
| `prep`     | `bash -c "$prep"` (host profile `prep.<project>`)                                     | a prep command is configured                | `prepFailed`        |
| `build`    | `mise exec -- $targets` (the prebuild)                                                | the worker is `real`, not foreign, targets  | `buildFailed`       |

`hook` is the repository's own offline setup (it fetches what the gate needs and the agent's jail, with no network, cannot): it runs for every project that carries it, after the worktree and BEFORE the profile's `prep.<project>` (a profile may still add or override), outside the jail, with the same harness-time bound as `prep` (`prep_s`). Its failure is not a verdict of its own (the hook is an accelerator; the gate that follows says what could not run): `next .hook c` goes on for every `c`, so a failing hook changes neither the steps after it nor the end.

Two facts that differ from the words of the work item: a failing `repo-cache` is `repoUnreadable`, not `noRepoForProject` (only a missing `scripts/task` or an empty repository path is `noRepoForProject`), so two steps
(`tool`, `repo`) share a kind; and in worker mode (`LUNG_CLAIM_WORKER`) `fin` rewrites every kind to `runFailed` with the kind in its reason: the kind here is what the pool reports before that rewrite.

`Step` is the steps, `order` their order, `failKind` the kind of each failure, `next s code` one transition (`go` the following step in `order`, `ready` after the last, `blocked kind` on a non-zero exit), `Cfg` the
conditions above (`hasHook`: the worktree has an executable hook) and `steps cfg` the steps that run under them (the skipped ones are absent), `runTrace` the fold over the exit codes of the steps given (the steps it ran, and the end) and `run` its end.

What is proved: `order_claim` and `order_complete`, `runTrace_fail` (a failure at `s` ends with exactly `failKind s` and runs no step after it), `runTrace_ok` and `run_order_zero` (all-zero exits end `ready` having run
every step given), `failKind_eq_iff` (the kinds are distinct per step except the one shared pair `tool`/`repo`), `run_post_irrelevant` (the end does not depend on what comes after a failure), `steps_sublist`
(the steps that run are `order` with some removed, for a foreign project with a hook too), `steps_lung` and `steps_foreign`, `steps_foreign_nohook` and `steps_lung_nohook` (without a hook the steps are exactly what they were before the hook step), `steps_hook_foreign` (a foreign project with a hook runs it before the prep), `next_hook` and `runTrace_hook_any` (a hook never blocks), `run_hook_irrelevant` (a failing hook does not change the ending), each beside a non-vacuity witness. -/
namespace LungSpec.WorkSetup

/-- The setup steps. -/
inductive Step where
  | project | tool | cache | repo | worktree | hook | prep | build
  deriving DecidableEq, Repr

/-- The steps in the order `pool/claim` runs them. -/
def order : List Step := [.project, .tool, .cache, .repo, .worktree, .hook, .prep, .build]

/-- The typed `kind` of the `blocked` end a failure at the step reports (`hook` has one only for totality: a hook never blocks, `next_hook`). -/
def failKind : Step → String
  | .project => "badProject"
  | .tool => "noRepoForProject"
  | .cache => "repoUnreadable"
  | .repo => "noRepoForProject"
  | .worktree => "worktreeFailed"
  | .hook => "hookFailed"
  | .prep => "prepFailed"
  | .build => "buildFailed"

/-- What follows a step: the next step, the end of setup, or a typed blocked end. -/
inductive Next where
  | go (s : Step)
  | ready
  | blocked (kind : String)
  deriving DecidableEq, Repr

/-- The step after `s` in `order`, if any. -/
def succ : Step → Option Step
  | .project => some .tool
  | .tool => some .cache
  | .cache => some .repo
  | .repo => some .worktree
  | .worktree => some .hook
  | .hook => some .prep
  | .prep => some .build
  | .build => none

/-- Does a failure of the step end the item? Every step but the repository's own hook, which is an accelerator (the gate that follows says what could not run). -/
def blocking : Step → Bool
  | .hook => false
  | _ => true

/-- **One transition**: exit code 0 (or any code at a step that does not block) goes to the following step (or `ready` after the last); anything else is blocked with the step's kind. -/
def next (s : Step) (exitCode : Nat) : Next :=
  if exitCode = 0 ∨ blocking s = false then
    match succ s with
    | some t => .go t
    | none => .ready
  else .blocked (failKind s)

/-- **The fold**: the steps run, in the order given, and the end. A step runs; a failure stops the fold at once and nothing after it is reached; an empty remainder is `ready`. -/
def runTrace : List (Step × Nat) → List Step × Next
  | [] => ([], .ready)
  | (s, c) :: rest =>
    match next s c with
    | .blocked k => ([s], .blocked k)
    | _ => (s :: (runTrace rest).1, (runTrace rest).2)

/-- The end of the fold over the exit codes given. -/
def run (codes : List (Step × Nat)) : Next := (runTrace codes).2

/-- The conditions of the claim: the project is foreign (not `lung`), a repository path is already known, a prep command is configured, the worker is `real`, the prebuild has targets, the worktree has the repository's own hook. -/
structure Cfg where
  foreign : Bool
  repoGiven : Bool
  hasPrep : Bool
  workerReal : Bool
  hasTargets : Bool
  hasHook : Bool

/-- **The steps that run** under the conditions, in order (the prebuild's targets are empty for a foreign project, as in the claim). -/
def steps (c : Cfg) : List Step :=
  [.project] ++ (if c.foreign then [.tool] else []) ++ (if c.foreign && !c.repoGiven then [.cache] else []) ++ [.repo, .worktree]
    ++ (if c.hasHook then [.hook] else []) ++ (if c.hasPrep then [.prep] else []) ++ (if c.workerReal && !c.foreign && c.hasTargets then [.build] else [])

theorem order_claim : order = [.project, .tool, .cache, .repo, .worktree, .hook, .prep, .build] := by decide

theorem order_complete : ∀ s : Step, s ∈ order := by intro s; cases s <;> decide

theorem order_nodup : order.Nodup := by decide

/-- `next` follows `order`: a success goes to the very next step of `order`. -/
theorem next_go_in_order : ∀ s ∈ order, ∀ t ∈ order, next s 0 = .go t → order.idxOf t = order.idxOf s + 1 := by decide

/-- **A hook never blocks**: whatever it exited with, the item goes on to the prep. -/
theorem next_hook (c : Nat) : next .hook c = .go .prep := by
  simp [next, blocking, succ]

theorem next_zero_not_blocked (s : Step) (k : String) : next s 0 ≠ .blocked k := by
  cases s <;> simp [next, succ]

theorem next_nonzero (s : Step) (c : Nat) (h : c ≠ 0) (hs : s ≠ .hook) : next s c = .blocked (failKind s) := by
  cases s <;> simp_all [next, blocking]

theorem runTrace_zero (s : Step) (rest : List (Step × Nat)) :
    runTrace ((s, 0) :: rest) = (s :: (runTrace rest).1, (runTrace rest).2) := by
  cases s <;> simp [runTrace, next, succ]

/-- **A failure at `s` ends with exactly `failKind s` and runs no later step**: after steps that all exited 0, the first non-zero exit stops the fold; what follows it is not reached. -/
theorem runTrace_fail (s : Step) (c : Nat) (hc : c ≠ 0) (hs : s ≠ .hook) (post : List (Step × Nat)) :
    ∀ pre : List (Step × Nat), (∀ p ∈ pre, p.2 = 0) →
      runTrace (pre ++ (s, c) :: post) = (pre.map Prod.fst ++ [s], .blocked (failKind s))
  | [], _ => by simp [runTrace, next_nonzero s c hc hs]
  | (t, d) :: pre, h => by
    have hd : d = 0 := h (t, d) (by simp)
    subst hd
    have ih := runTrace_fail s c hc hs post pre (fun p hp => h p (by simp [hp]))
    rw [List.cons_append, runTrace_zero, ih]
    simp

/-- **A failing hook is not a verdict**: whatever its exit code, the fold runs the hook and then goes on exactly as if it had succeeded; the end is the end of the rest. -/
theorem runTrace_hook_any (c : Nat) (rest : List (Step × Nat)) :
    runTrace ((.hook, c) :: rest) = (.hook :: (runTrace rest).1, (runTrace rest).2) := by
  simp [runTrace, next_hook]

/-- **The hook does not change the ending**: the end after a hook that exited `c` is the end after one that exited `d`, and the end of the steps without it. -/
theorem run_hook_irrelevant (c d : Nat) (rest : List (Step × Nat)) :
    run ((.hook, c) :: rest) = run ((.hook, d) :: rest) ∧ run ((.hook, c) :: rest) = run rest := by
  simp [run, runTrace_hook_any]

/-- **All-zero exits run every step given and end ready.** -/
theorem runTrace_ok (codes : List (Step × Nat)) (h : ∀ p ∈ codes, p.2 = 0) :
    runTrace codes = (codes.map Prod.fst, .ready) := by
  induction codes with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨s, c⟩ := p
    have hc : c = 0 := h (s, c) (by simp)
    subst hc
    rw [runTrace_zero, ih (fun q hq => h q (by simp [hq]))]
    simp

/-- **All-zero exits over the whole `order` run every step of it and end ready.** -/
theorem run_order_zero : runTrace (order.map fun s => (s, 0)) = (order, .ready) := by decide

/-- **What comes after a failure does not matter**: the end and the steps run are the same for any later steps. -/
theorem run_post_irrelevant (s : Step) (c : Nat) (hc : c ≠ 0) (hs : s ≠ .hook) (post post' : List (Step × Nat)) (pre : List (Step × Nat))
    (h : ∀ p ∈ pre, p.2 = 0) : runTrace (pre ++ (s, c) :: post) = runTrace (pre ++ (s, c) :: post') := by
  rw [runTrace_fail s c hc hs post pre h, runTrace_fail s c hc hs post' pre h]

/-- **The kinds are distinct per step**, except the one shared pair: a missing `scripts/task` and an empty repository path are both `noRepoForProject`. -/
theorem failKind_eq_iff (a b : Step) :
    failKind a = failKind b ↔ (a = b ∨ (a = .tool ∧ b = .repo) ∨ (a = .repo ∧ b = .tool)) := by
  cases a <;> cases b <;> simp [failKind]

/-- Every step but `tool` and `repo` has its own kind (the typed injectivity). -/
theorem failKind_injective_off_pair (a b : Step) (ha : a ≠ .tool ∧ a ≠ .repo) (h : failKind a = failKind b) : a = b := by
  cases a <;> cases b <;> simp_all [failKind]

theorem steps_sublist : ∀ c : Cfg, (steps c).Sublist order := by
  intro ⟨a, b, c, d, e, f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem steps_lung (c : Cfg) (h : c.foreign = false) :
    steps c = [.project, .repo, .worktree] ++ (if c.hasHook then [.hook] else []) ++ (if c.hasPrep then [.prep] else []) ++ (if c.workerReal && c.hasTargets then [.build] else []) := by
  simp [steps, h]

theorem steps_foreign (c : Cfg) (h : c.foreign = true) :
    steps c = [.project, .tool] ++ (if c.repoGiven then [] else [.cache]) ++ [.repo, .worktree] ++ (if c.hasHook then [.hook] else []) ++ (if c.hasPrep then [.prep] else []) := by
  cases hr : c.repoGiven <;> simp [steps, h, hr]

/-- **A foreign project without a hook is what it was**: the steps `steps_foreign` said before the hook step existed (the old behaviour is the special case `hasHook = false`). -/
theorem steps_foreign_nohook (c : Cfg) (h : c.foreign = true) (hh : c.hasHook = false) :
    steps c = [.project, .tool] ++ (if c.repoGiven then [] else [.cache]) ++ [.repo, .worktree] ++ (if c.hasPrep then [.prep] else []) := by
  rw [steps_foreign c h]; simp [hh]

/-- **The tool's own project without a hook is what it was.** -/
theorem steps_lung_nohook (c : Cfg) (h : c.foreign = false) (hh : c.hasHook = false) :
    steps c = [.project, .repo, .worktree] ++ (if c.hasPrep then [.prep] else []) ++ (if c.workerReal && c.hasTargets then [.build] else []) := by
  rw [steps_lung c h]; simp [hh]

/-- **A foreign project that has the hook runs it** after the worktree and before the prep. -/
theorem steps_hook_foreign (c : Cfg) (h : c.foreign = true) (hh : c.hasHook = true) :
    Step.hook ∈ steps c ∧ (steps c).Sublist order := by
  refine ⟨?_, steps_sublist c⟩
  simp [steps, h, hh]

/-! ## Non-vacuity -/

example : order = [.project, .tool, .cache, .repo, .worktree, .hook, .prep, .build] := by decide
example : runTrace [(.project, 0), (.repo, 0), (.worktree, 0), (.prep, 3), (.build, 0)] = ([.project, .repo, .worktree, .prep], .blocked "prepFailed") := by decide
example : run [(.project, 0), (.repo, 0), (.worktree, 0), (.prep, 0), (.build, 7)] = .blocked "buildFailed" := by decide
example : run [(.project, 1), (.tool, 1)] = .blocked "badProject" := by decide
example : run [(.project, 0), (.repo, 0), (.worktree, 0)] = .ready := by decide
example : run [(.project, 0), (.tool, 1)] = .blocked "noRepoForProject" := by decide
example : run [(.project, 0), (.tool, 0), (.cache, 1)] = .blocked "repoUnreadable" := by decide
example : next .worktree 0 = .go .hook := by decide
example : next .build 0 = .ready := by decide
example : failKind .prep ≠ failKind .build := by decide
example : failKind .tool = failKind .repo := by decide
example : steps ⟨false, false, false, true, true, false⟩ = [.project, .repo, .worktree, .build] := by decide
example : steps ⟨true, false, true, true, true, false⟩ = [.project, .tool, .cache, .repo, .worktree, .prep] := by decide
example : steps ⟨true, true, false, false, false, false⟩ = [.project, .tool, .repo, .worktree] := by decide
example : steps ⟨true, true, true, false, false, true⟩ = [.project, .tool, .repo, .worktree, .hook, .prep] := by decide
example : steps ⟨false, true, true, true, true, true⟩ = [.project, .repo, .worktree, .hook, .prep, .build] := by decide
example : run [(.project, 0), (.tool, 0), (.repo, 0), (.worktree, 0), (.hook, 9), (.prep, 0)] = .ready := by decide
example : run [(.project, 0), (.repo, 0), (.worktree, 0), (.hook, 9), (.prep, 3)] = .blocked "prepFailed" := by decide
example : next .hook 9 = .go .prep := by decide
-- the hypotheses of the theorems can hold:
example : (Cfg.mk true true false false false true).foreign = true ∧ (Cfg.mk true true false false false true).hasHook = true := by decide
example : (Cfg.mk true true false false false false).foreign = true ∧ (Cfg.mk true true false false false false).hasHook = false := by decide
example : Step.hook ≠ .prep := by decide
example : ∀ p ∈ [(Step.project, 0), (Step.repo, 0)], p.2 = 0 := by decide
example : (3 : Nat) ≠ 0 := by decide

end LungSpec.WorkSetup
