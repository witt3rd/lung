import LungSpec.Recovery
/-! # Scheduling (docs/plan.md S2-5)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

The agent loop and its invariants hold under **any** schedule (`replay_good` quantifies over all
journals). A schedule is a policy for *promptness*: an actor with queued work is run before the
runtime blocks on the outside world. Without it a reply can be processed before an input that
arrived earlier (the steered-run race). The policy: before any blocking completion the world is
**quiescent**: no actor below `n` has a queued runtime event or message. `drain` runs ready actors
until quiescent, and the actions it returns are exactly what the journal records. Locked
specification.
-/
namespace LungSpec

/-- No actor below `n` has queued work (events, messages, or a pending cancel). -/
def Quiescent {S : Type} (n : Nat) (w : World S) : Prop :=
  ∀ a, a < n → w.sys a = [] ∧ w.mail a = [] ∧ w.cancel a = false

/-- Decidable form, used by the runtime to assert the policy before it blocks. -/
def quiescentB {S : Type} (n : Nat) (w : World S) : Bool :=
  (List.range n).all fun a => (w.sys a).isEmpty && (w.mail a).isEmpty && !(w.cancel a)

theorem quiescentB_iff {S : Type} (n : Nat) (w : World S) : quiescentB n w = true ↔ Quiescent n w := by
  simp [quiescentB, Quiescent, List.all_eq_true, List.isEmpty_iff, and_assoc]

/-- An action that blocks on the outside world and then feeds its result in. -/
def Action.blocking : Action → Prop
  | .complete _ _ => True
  | _ => False

/-- A journal is well scheduled when the world is quiescent at every blocking action. -/
def WellScheduled {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap n : Nat) :
    World S → List Action → Prop
  | _, [] => True
  | w, x :: rest =>
    (x.blocking → Quiescent n w) ∧ WellScheduled step t cap n (applyAction step t cap w x) rest

theorem wellScheduled_append {S : Type} (step : S → Event → S × List Effect) (t : Topology)
    (cap n : Nat) (l1 l2 : List Action) :
    ∀ w, WellScheduled step t cap n w (l1 ++ l2) ↔
      WellScheduled step t cap n w l1 ∧ WellScheduled step t cap n (replay step t cap w l1) l2 := by
  induction l1 with
  | nil => intro w; simp [WellScheduled, replay]
  | cons x rest ih =>
    intro w
    simp only [List.cons_append, WellScheduled, ih, replay, List.foldl_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩

/-- The first actor below `n` with queued work. -/
def readyActor {S : Type} (n : Nat) (w : World S) : Option ActorId :=
  (List.range n).find? fun a => !((w.sys a).isEmpty && (w.mail a).isEmpty && !(w.cancel a))

/-- Run ready actors (lowest id first) until none is ready or the fuel is spent. Returns the
journal actions it performed and the resulting world. -/
def drain {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap n : Nat) :
    Nat → World S → List Action × World S
  | 0, w => ([], w)
  | f + 1, w =>
    match readyActor n w with
    | none => ([], w)
    | some a =>
      let r := drain step t cap n f (runOne step t cap w a)
      (.run a :: r.1, r.2)

/-- `drain`'s actions replay to its result. -/
theorem drain_replay {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap n : Nat) :
    ∀ f w, replay step t cap w (drain step t cap n f w).1 = (drain step t cap n f w).2 := by
  intro f
  induction f with
  | zero => intro w; rfl
  | succ f ih =>
    intro w
    simp only [drain]
    split
    · rfl
    · rename_i a ha
      simp only [replay, List.foldl_cons, applyAction] at ih ⊢
      exact ih _

/-- `drain` returns a quiescent world unless it ran out of fuel. -/
theorem drain_quiescent {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap n : Nat) :
    ∀ f w, Quiescent n (drain step t cap n f w).2 ∨ (drain step t cap n f w).1.length = f := by
  intro f
  induction f with
  | zero => intro w; right; rfl
  | succ f ih =>
    intro w
    simp only [drain]
    split
    · rename_i hnone
      left
      intro a ha
      simp only [readyActor, List.find?_eq_none] at hnone
      have := hnone a (List.mem_range.mpr ha)
      simp only [Bool.not_eq_true', Bool.not_eq_false', Bool.and_eq_false_iff] at this
      simp_all
    · rename_i a ha
      rcases ih (runOne step t cap w a) with h | h
      · left; exact h
      · right; simp [h]

/-- `drain` never produces a blocking action, so it is well scheduled. -/
theorem drain_wellScheduled {S : Type} (step : S → Event → S × List Effect) (t : Topology)
    (cap n : Nat) : ∀ f w, WellScheduled step t cap n w (drain step t cap n f w).1 := by
  intro f
  induction f with
  | zero => intro w; simp [drain, WellScheduled]
  | succ f ih =>
    intro w
    simp only [drain]
    split
    · simp [WellScheduled]
    · rename_i a ha
      simp only [WellScheduled, Action.blocking, applyAction]
      exact ⟨by simp, ih _⟩

end LungSpec
