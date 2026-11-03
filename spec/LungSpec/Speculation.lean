import LungSpec.Tools
/-! # Speculative execution (docs/plan.md, super-agent item 5)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

Work started ahead of need, on an environmental signal, and delivered only if it turns out to be useful.
Because it may be thrown away, it may use **only reversible effects**, it is paid from a separate bounded
speculation budget, and discarding it restores the world exactly. Locked specification.
-/
namespace LungSpec

/-- A reversible effect on a state `σ`: it has an undo that restores the state. -/
structure Rev (σ : Type) where
  run  : σ → σ
  undo : σ → σ
  inv  : ∀ s, undo (run s) = s

/-- Apply a speculative run's effects in order. -/
def applyAll {σ : Type} : List (Rev σ) → σ → σ
  | [], s => s
  | e :: es, s => applyAll es (e.run s)

/-- Undo them: the later effects first. -/
def undoAll {σ : Type} : List (Rev σ) → σ → σ
  | [], s => s
  | e :: es, s => e.undo (undoAll es s)

/-- **Discarding a speculative run restores the world exactly.** -/
theorem discard_restores {σ : Type} (es : List (Rev σ)) (s : σ) : undoAll es (applyAll es s) = s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => simp [applyAll, undoAll, ih, e.inv]

/-- The speculation budget: a charge that does not fit is refused, so it is never overdrawn. -/
def specSpend (budget cost : Nat) : Option Nat := if cost ≤ budget then some (budget - cost) else none

theorem spec_never_overdrawn (budget cost b' : Nat) (h : specSpend budget cost = some b') : b' + cost = budget := by
  unfold specSpend at h; split at h
  · cases h; omega
  · cases h

/-- Admission of a speculative step: reversible effects only, and only within the budget. -/
def specAdmit (e : ToolEffect) (budget cost : Nat) : Option Nat :=
  match e with
  | .reversible => specSpend budget cost
  | .irreversible => none

/-- **No speculation may perform an irreversible effect.** -/
theorem spec_never_irreversible (budget cost : Nat) : specAdmit .irreversible budget cost = none := rfl

theorem spec_admit_within_budget (e : ToolEffect) (budget cost b' : Nat) (h : specAdmit e budget cost = some b') :
    e = .reversible ∧ b' + cost = budget := by
  cases e with
  | reversible => exact ⟨rfl, spec_never_overdrawn _ _ _ h⟩
  | irreversible => simp [specAdmit] at h

/-- A speculative run: its effects were admitted, and its outcome is delivered or discarded. -/
inductive SpecOutcome | delivered | discarded
  deriving DecidableEq

/-- The world after a speculative run: delivered keeps the effects, discarded leaves nothing behind. -/
def settleSpec {σ : Type} (es : List (Rev σ)) (s : σ) : SpecOutcome → σ
  | .delivered => applyAll es s
  | .discarded => undoAll es (applyAll es s)

theorem discarded_leaves_no_trace {σ : Type} (es : List (Rev σ)) (s : σ) : settleSpec es s .discarded = s :=
  discard_restores es s

end LungSpec
