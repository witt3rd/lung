import LungSpec.Tools
/-! # Parallel / exclusive tool gate (docs/plan.md S4-12)

A turn's tool calls (each flagged exclusive or parallel-safe) are grouped into batches: consecutive
parallel-safe calls may run together, an exclusive call always runs alone, and the batches in order
contain exactly the calls in order, so results can be returned in call order with none lost or
repeated. Locked specification.
-/
namespace LungSpec

section
variable {α : Type}

/-- Add one call (flagged `exclusive`) in front of the batches for the calls after it. -/
def gateStep (x : α × Bool) (acc : List (List (α × Bool))) : List (List (α × Bool)) :=
  if x.2 = true then [x] :: acc
  else match acc with
    | b :: bs => if b.all (fun y => !y.2) then (x :: b) :: bs else [x] :: b :: bs
    | [] => [[x]]

def gate (l : List (α × Bool)) : List (List (α × Bool)) := l.foldr gateStep []

theorem gateStep_flatten (x : α × Bool) (acc : List (List (α × Bool))) :
    (gateStep x acc).flatten = x :: acc.flatten := by
  by_cases hx : x.2 = true
  · simp [gateStep, hx]
  · cases acc with
    | nil => simp [gateStep, hx]
    | cons b bs =>
      by_cases hall : (b.all fun y => !y.2) = true <;> simp [gateStep, hx, hall]

/-- Nothing is lost, repeated or reordered: the batches, in order, are exactly the calls. -/
theorem gate_flatten (l : List (α × Bool)) : (gate l).flatten = l := by
  induction l with
  | nil => simp [gate]
  | cons x xs ih =>
    unfold gate at ih ⊢
    rw [List.foldr_cons, gateStep_flatten, ih]

/-- A batch is a single call, or consists only of parallel-safe calls: **an exclusive call runs alone**. -/
def GoodBatch (b : List (α × Bool)) : Prop := b.length = 1 ∨ ∀ y ∈ b, y.2 = false

theorem gateStep_good (x : α × Bool) (acc : List (List (α × Bool))) (h : ∀ b ∈ acc, GoodBatch b) :
    ∀ b ∈ gateStep x acc, GoodBatch b := by
  intro b hb
  by_cases hx : x.2 = true
  · simp only [gateStep, hx, ite_true] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · left; rfl
    · exact h b hb
  · cases acc with
    | nil => simp [gateStep, hx] at hb; subst hb; left; rfl
    | cons c cs =>
      by_cases hall : (c.all fun y => !y.2) = true
      · simp only [gateStep, hx, hall, ite_true] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · right
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · simpa using hx
          · simpa using (List.all_eq_true.mp hall y hy)
        · exact h b (List.mem_cons_of_mem _ hb)
      · simp only [gateStep, hx, hall] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · left; rfl
        · exact h b hb

theorem gate_good (l : List (α × Bool)) : ∀ b ∈ gate l, GoodBatch b := by
  induction l with
  | nil => simp [gate]
  | cons x xs ih =>
    unfold gate at ih ⊢
    rw [List.foldr_cons]
    exact gateStep_good x _ ih

end

end LungSpec
