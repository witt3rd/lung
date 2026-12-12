module

public import LungSpec.Topology

/-! # The delegation ladder (docs/decisions/0005-fleet-model.md; rung-fleet props 3, 6)

A delegated task moves along a typed ladder: spawned, assigned, active, done, retired; *held* and *stalled*
are recoverable side states entered only from *active*, each with its own way back to it; *failed* is the way a live task ends badly.
Each move is a declared transition, so a skipped step is not a transition at all (`step` returns `none`).
Three rules carry the design:

* a task is **assigned** only with a complete **brief** (the machinery refuses to guess a missing field);
* a task is **done** only on the verdict of a **validator disjoint from its author** (a worker's own
  confidence is not evidence);
* a task is **retired** only by consuming **proof its work landed** (merged, or recorded as intentionally
  scratch): uncommitted work is never discarded by retirement.

A decision the principal must make is a **hold with a key**; only a resolution carrying that key closes it.
-/
@[expose] public section

namespace LungSpec

/-! ### The brief -/

inductive Delivery | none | branch | pullRequest
  deriving DecidableEq

/-- What the worker may do. -/
inductive Autonomy | readOnly | edit | editAndCommit
  deriving DecidableEq

/-- What to build or learn, how it is done (what counts as complete), how it is delivered, and how much
autonomy the worker has. Text fields are handles into the content store. -/
structure Brief where
  goal     : Option Nat
  doneWhen : Option Nat
  delivery : Option Delivery
  autonomy : Option Autonomy
  deriving DecidableEq

def Brief.complete (b : Brief) : Bool :=
  b.goal.isSome && b.doneWhen.isSome && b.delivery.isSome && b.autonomy.isSome

/-! ### The ladder -/

inductive Stage
  | spawned | assigned | active | held | stalled | done | failed | retired
  deriving DecidableEq

inductive CrewKind | coder | validator
  deriving DecidableEq

/-- Proof that the work landed: merged, or recorded as intentionally scratch. -/
inductive LandedProof | merged | scratch
  deriving DecidableEq

structure Task where
  stage  : Stage
  key    : Option Nat := none       -- the key of an open hold
  author : Option ActorId := none   -- the crew member doing the work
  brief  : Option Brief := none
  deriving DecidableEq

inductive Ev where
  | assign (b : Brief)
  | activate (who : ActorId)
  | hold (key : Nat)
  | resolve (key : Nat)
  | stall
  | recover
  | complete (validator : ActorId) (kind : CrewKind) (pass : Bool)
  | fail
  | retire (proof : Option LandedProof)

/-- The legal transitions. `none` = not a transition (the task is unchanged). -/
def Task.step (t : Task) : Ev → Option Task
  | .assign b =>
    match t.stage with
    | .spawned => if b.complete then some { t with stage := .assigned, brief := some b } else none
    | _ => none
  | .activate who =>
    match t.stage with
    | .assigned => some { t with stage := .active, author := some who }
    | _ => none
  | .hold k =>
    match t.stage with
    | .active => some { t with stage := .held, key := some k }
    | _ => none
  | .resolve k =>
    match t.stage with
    | .held => if t.key = some k then some { t with stage := .active, key := none } else none
    | _ => none
  | .stall =>
    match t.stage with
    | .active => some { t with stage := .stalled }
    | _ => none
  | .recover =>
    match t.stage with
    | .stalled => some { t with stage := .active }
    | _ => none
  | .complete v kind pass =>
    match t.stage with
    | .active => if kind = .validator ∧ some v ≠ t.author ∧ pass = true then some { t with stage := .done } else none
    | _ => none
  | .fail =>
    match t.stage with
    | .assigned | .active | .held | .stalled => some { t with stage := .failed }
    | _ => none
  | .retire p =>
    match t.stage, p with
    | .done, some _ => some { t with stage := .retired }
    | .failed, some _ => some { t with stage := .retired }
    | _, _ => none

variable {t t' : Task}

/-- **A task is assigned only with a complete brief.** -/
theorem assign_needs_complete_brief {b : Brief} (h : t.step (.assign b) = some t') : b.complete = true := by
  unfold Task.step at h
  cases hr : t.stage <;> simp [hr] at h
  exact h.1

/-- **Done is reached only from active, on a passing verdict from a validator who is not the author.** -/
theorem done_needs_disjoint_validator {ev : Ev} (h : t.step ev = some t') (hd : t'.stage = .done) :
    t.stage = .active ∧ ∃ v, ev = .complete v .validator true ∧ some v ≠ t.author := by
  cases ev <;> cases hr : t.stage <;> simp [Task.step, hr] at h <;> grind

/-- The author cannot validate their own work. -/
theorem author_cannot_complete (a : ActorId) (kind : CrewKind) (pass : Bool) (ht : t.stage = .active)
    (ha : t.author = some a) : t.step (.complete a kind pass) = none := by
  simp [Task.step, ht, ha]

/-- A worker that is not a validator cannot complete a task either. -/
theorem coder_cannot_complete (v : ActorId) (pass : Bool) : t.step (.complete v .coder pass) = none := by
  unfold Task.step; cases t.stage <;> simp

/-- **Unlanded work is never retired**: retirement needs proof, and starts only from done or failed. -/
theorem retire_needs_proof : t.step (.retire none) = none := by
  unfold Task.step; cases t.stage <;> simp

theorem retire_only_from_finished {p : Option LandedProof} (h : t.step (.retire p) = some t') :
    (t.stage = .done ∨ t.stage = .failed) ∧ p ≠ none := by
  unfold Task.step at h
  cases hr : t.stage <;> cases p <;> simp [hr] at h ⊢

/-- Retired is final. -/
theorem retired_absorbing (ev : Ev) (h : t.stage = .retired) : t.step ev = none := by
  cases ev <;> simp [Task.step, h]

/-- **A skipped transition is not a transition**: a task becomes active only by activation (from assigned)
or by the return of a hold or a stall. -/
theorem active_from_assigned_or_back {ev : Ev} (h : t.step ev = some t') (ha : t'.stage = .active) :
    t.stage = .assigned ∨ t.stage = .held ∨ t.stage = .stalled := by
  cases ev <;> cases hr : t.stage <;> simp [Task.step, hr] at h <;> grind

/-- **Hold and resolve are inverse, and only the right key closes a hold.** -/
theorem hold_then_resolve (k : Nat) (h : t.stage = .active) :
    (t.step (.hold k)).bind (fun s => s.step (.resolve k)) = some { t with key := none } := by
  simp [Task.step, h]

theorem wrong_key_keeps_hold {k k' : Nat} (hne : k ≠ k') (h : t.stage = .held) (hk : t.key = some k) :
    t.step (.resolve k') = none := by
  simp [Task.step, h, hk, hne]

/-- Stall and recover are inverse. -/
theorem stall_then_recover (h : t.stage = .active) :
    (t.step .stall).bind (fun s => s.step .recover) = some t := by
  cases t
  simp_all [Task.step]

/-- Held and stalled are never dead ends: each has its way back, and any live task can be failed. -/
theorem held_has_exit (k : Nat) (h : t.stage = .held) (hk : t.key = some k) : (t.step (.resolve k)).isSome = true := by
  simp [Task.step, h, hk]

theorem stalled_has_exit (h : t.stage = .stalled) : (t.step .recover).isSome = true := by
  simp [Task.step, h]

theorem live_can_fail (h : t.stage = .assigned ∨ t.stage = .active ∨ t.stage = .held ∨ t.stage = .stalled) :
    (t.step .fail).isSome = true := by
  rcases h with h | h | h | h <;> simp [Task.step, h]

/-! ### Authority (props 6): the principal's word is a token only the principal's channel can mint -/

inductive Act
  | merge | discard | irreversible | securitySensitive | ordinary
  deriving DecidableEq

/-- Does the action need the principal's explicit authority? -/
def Act.needsAuthority : Act → Bool
  | .ordinary => false
  | _ => true

/-- A grant is scoped to one project and one original request and names the actions it covers. -/
structure Token where
  project : Nat
  request : Nat
  actions : List Act
  deriving DecidableEq

/-- Only the principal's channel mints a token. -/
def mint (src : Role) (project request : Nat) (actions : List Act) : Option Token :=
  if src = .principal then some ⟨project, request, actions⟩ else none

theorem only_principal_mints (src : Role) (p r : Nat) (as : List Act) (tok : Token)
    (h : mint src p r as = some tok) : src = .principal := by
  unfold mint at h; split at h
  · assumption
  · cases h

/-- May this action be taken for this project and request, given the tokens in hand? -/
def permitted (ts : List Token) (project request : Nat) (a : Act) : Prop :=
  a.needsAuthority = false ∨ ∃ t ∈ ts, t.project = project ∧ t.request = request ∧ a ∈ t.actions

/-- The runtime's decidable check, equal to `permitted`. -/
def permittedB (ts : List Token) (project request : Nat) (a : Act) : Bool :=
  a.needsAuthority == false || ts.any fun t => t.project == project && t.request == request && t.actions.contains a

theorem permittedB_iff (ts : List Token) (project request : Nat) (a : Act) :
    permittedB ts project request a = true ↔ permitted ts project request a := by
  simp [permittedB, permitted, List.any_eq_true, Bool.or_eq_true, and_assoc]

/-- **Irreversible action needs authority**: with no token, only ordinary actions are permitted. -/
theorem no_token_only_ordinary (project request : Nat) (a : Act) (h : permitted [] project request a) :
    a = .ordinary := by
  rcases h with h | ⟨t, ht, _⟩
  · cases a <;> simp [Act.needsAuthority] at h ⊢
  · simp at ht

/-- **A grant never widens**: a token for one request does not permit another. -/
theorem token_does_not_widen (t : Token) (project request : Nat) (a : Act) (hn : a.needsAuthority = true)
    (hp : permitted [t] project request a) : t.project = project ∧ t.request = request ∧ a ∈ t.actions := by
  rcases hp with h | ⟨t', ht', hh⟩
  · simp [hn] at h
  · simp at ht'; subst ht'; exact hh

/-! ### Non-vacuity witnesses -/

private def wBrief : Brief := ⟨some 1, some 2, some .branch, some .editAndCommit⟩
private def wSpawned : Task := ⟨.spawned, none, none, none⟩
private def wAssigned : Task := ⟨.assigned, none, none, some wBrief⟩
private def wActive : Task := ⟨.active, none, some 10, some wBrief⟩
private def wHeld : Task := ⟨.held, some 42, some 10, some wBrief⟩
private def wStalled : Task := ⟨.stalled, none, some 10, some wBrief⟩
private def wDone : Task := ⟨.done, none, some 10, some wBrief⟩
private def wRetired : Task := ⟨.retired, none, some 10, some wBrief⟩
private def wTok : Token := ⟨1, 7, [.merge, .discard]⟩

-- 1. `assign_needs_complete_brief`
example : wSpawned.step (.assign wBrief) = some wAssigned ∧ wBrief.complete = true := by decide

-- 2. `done_needs_disjoint_validator`
example : wActive.step (.complete 20 .validator true) = some wDone ∧
    wDone.stage = .done ∧ wActive.stage = .active ∧ (some 20 ≠ wActive.author) := by decide

-- 3. `author_cannot_complete`
example : wActive.stage = .active ∧ wActive.author = some 10 ∧
    wActive.step (.complete 10 .validator true) = none := by decide

-- 4. `coder_cannot_complete`
example : wActive.step (.complete 20 .coder true) = none := by decide

-- 5. `retire_needs_proof`
example : wDone.step (.retire none) = none := by decide

-- 6. `retire_only_from_finished`
example : wDone.step (.retire (some .merged)) = some wRetired ∧
    (wDone.stage = .done ∨ wDone.stage = .failed) := by decide

-- 7. `retired_absorbing`
example : wRetired.stage = .retired ∧ wRetired.step .fail = none := by decide

-- 8. `active_from_assigned_or_back`
example : wAssigned.step (.activate 10) = some wActive ∧ wActive.stage = .active ∧
    wAssigned.stage = .assigned := by decide

-- 9. `hold_then_resolve`
example : wActive.stage = .active ∧
    (wActive.step (.hold 42)).bind (fun s => s.step (.resolve 42)) = some { wActive with key := none } := by
  decide

-- 10. `wrong_key_keeps_hold`
example : (42 : Nat) ≠ 99 ∧ wHeld.stage = .held ∧ wHeld.key = some 42 ∧
    wHeld.step (.resolve 99) = none := by decide

-- 11. `stall_then_recover`
example : wActive.stage = .active ∧
    (wActive.step .stall).bind (fun s => s.step .recover) = some wActive := by decide

-- 12. `held_has_exit`
example : wHeld.stage = .held ∧ wHeld.key = some 42 ∧
    (wHeld.step (.resolve 42)).isSome = true := by decide

-- 13. `stalled_has_exit`
example : wStalled.stage = .stalled ∧ (wStalled.step .recover).isSome = true := by decide

-- 14. `live_can_fail`
example : wActive.stage = .active ∧ (wActive.step .fail).isSome = true := by decide

-- 15. `only_principal_mints`
example : mint .principal 1 7 [.merge, .discard] = some wTok := by decide

-- 16. `permittedB_iff`
example : permittedB [wTok] 1 7 .merge = true ∧ permitted [wTok] 1 7 .merge := by
  refine ⟨by decide, (permittedB_iff [wTok] 1 7 .merge).mp (by decide)⟩

-- 17. `no_token_only_ordinary`
example : permitted [] 1 7 .ordinary := by simp [permitted, Act.needsAuthority]

-- 18. `token_does_not_widen`
example : Act.merge.needsAuthority = true ∧ permitted [wTok] 1 7 .merge ∧
    wTok.project = 1 ∧ wTok.request = 7 ∧ Act.merge ∈ wTok.actions := by
  refine ⟨by decide, (permittedB_iff [wTok] 1 7 .merge).mp (by decide), by decide, by decide, by decide⟩

end LungSpec

end
