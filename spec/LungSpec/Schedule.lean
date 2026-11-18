/-! # Schedule: Smith's rule, the exchange argument (decision 0059, principle 3; unwired)

ONE machine, jobs with a weight `w` and a processing time `p`. Run in a given order, each job completes at the running sum of the `p`s up to and including it, and the order costs the sum of
`w * completion`. **Smith's rule (1956)**: running the jobs by non-increasing `w / p` minimises that cost. This module STATES the rule and PROVES it. **Nothing imports it**: it is unwired
(the spec lands first; the steward's ranking of ready work is a later wiring change).

* No division: `denser a b` is `b.p * a.w ≥ a.p * b.w`, so `a.w / a.p ≥ b.w / b.p` for positive times, and the rule is over `Nat` only.
* `Sorted` is `List.Pairwise denser`: every job is at least as dense as each later one.
* `smith` is an insertion sort by `denser`, ties (equal densities) by id; it is a permutation (`smith_perm`) and sorted when every `p` is positive (`smith_sorted`; positivity is what makes
  `denser` transitive, `denser_trans`, and the hypothesis is met by the witness `smith_example_sorted`).

## The proof, in three lemmas

1. **The adjacent exchange** (`cost_swap_adjacent`, the exact difference): `cost (a :: b :: r) + a.w * b.p = cost (b :: a :: r) + b.w * a.p`, at any start time. Hence swapping two adjacent
   jobs where the earlier is NOT at least as dense as the later never increases the cost (`cost_swap_le`; the ordering `denser b a` is exactly `a.w * b.p ≤ b.w * a.p`).
2. **Move to the front** (`cost_move_front`): a job at least as dense as every job before it can be moved to the front without raising the cost (induction on the prefix: one adjacent exchange
   per job passed).
3. **Sorted is no worse than any permutation** (`cost_sorted_le`): induction on the sorted list; its head is at least as dense as the rest, so a permutation is moved to start with that head
   (2), and the tails are permutations of each other (induction). The bubble-sort argument of the classic proof is exactly this induction, with the swaps counted by the prefix.

Proved: `cost_eq_sum` (the cost is the sum of weight times completion), `cost_swap_adjacent`, `cost_swap_le`, `cost_move_front`, `cost_sorted_le`, `denser_trans`, `smith_perm`, `smith_sorted`,
`smith_optimal` (for jobs with `p > 0`: the Smith order costs no more than any permutation), `smith_unique_cost` (two permutations of one job list, both sorted by density, have equal cost, with
no positivity needed), and the witnesses `cost_of_smith_example` (3 jobs, the Smith order costs 15, the order as given costs 27) and `smith_example_optimal`.

What is NOT proved here: dependencies between jobs (the rule extends to the READY items only; the precedence case is a different theorem), several machines, release times. -/
namespace LungSpec.Schedule

/-- A job: a name, a weight (its value) and a processing time (its cost). -/
structure Job where
  /-- The job's name; it breaks a tie between equal densities. -/
  id : String
  /-- The weight. -/
  w : Nat
  /-- The processing time. -/
  p : Nat
  deriving Repr, DecidableEq

/-- The completion times from a start time `t`: the running sum of `p`. -/
def completionFrom (t : Nat) : List Job → List Nat
  | [] => []
  | j :: js => (t + j.p) :: completionFrom (t + j.p) js

/-- The completion time of each job, in the order given: the running sum of `p`. -/
def completion (order : List Job) : List Nat := completionFrom 0 order

/-- The cost from a start time `t`: each job's weight times its completion time. -/
def costFrom (t : Nat) : List Job → Nat
  | [] => 0
  | j :: js => j.w * (t + j.p) + costFrom (t + j.p) js

/-- The weighted completion time of an order: the sum of weight times completion. -/
def cost (order : List Job) : Nat := costFrom 0 order

/-- `a` is at least as dense as `b` (`a.w / a.p ≥ b.w / b.p`), without division. -/
def denser (a b : Job) : Bool := decide (b.p * a.w ≥ a.p * b.w)

/-- Sorted by density: every job is at least as dense as each later one. -/
def Sorted (l : List Job) : Prop := List.Pairwise (fun a b => denser a b = true) l

/-- `a` goes in front of `b`: denser, and on equal densities the smaller id first. -/
def lead (a b : Job) : Bool := denser a b && (!denser b a || decide (a.id < b.id))

/-- Insert a job into a list (sorted by `lead`). -/
def insertJob (x : Job) : List Job → List Job
  | [] => [x]
  | y :: ys => if lead x y then x :: y :: ys else y :: insertJob x ys

/-- Smith's order: an insertion sort by density, ties by id. -/
def smith : List Job → List Job
  | [] => []
  | j :: js => insertJob j (smith js)

theorem cost_eq_sum (order : List Job) :
    cost order = (List.zipWith (fun j c => j.w * c) order (completion order)).sum := by
  have h : ∀ (t : Nat) (l : List Job),
      costFrom t l = (List.zipWith (fun j c => j.w * c) l (completionFrom t l)).sum := by
    intro t l
    induction l generalizing t with
    | nil => rfl
    | cons j js ih => simp [costFrom, completionFrom, ih]
  exact h 0 order

/-- THE ADJACENT EXCHANGE, exact: swapping two adjacent jobs changes the cost by `b.w * a.p` against `a.w * b.p`, at any start time and whatever follows. -/
theorem cost_swap_adjacent (t : Nat) (a b : Job) (r : List Job) :
    costFrom t (a :: b :: r) + a.w * b.p = costFrom t (b :: a :: r) + b.w * a.p := by
  have e : t + a.p + b.p = t + b.p + a.p := by omega
  simp only [costFrom, e, Nat.mul_add]
  omega

/-- Swapping two adjacent jobs where the earlier is not at least as dense as the later does not increase the cost. -/
theorem cost_swap_le (t : Nat) (a b : Job) (r : List Job) (h : denser a b = false) :
    costFrom t (b :: a :: r) ≤ costFrom t (a :: b :: r) := by
  have h1 := cost_swap_adjacent t a b r
  simp only [denser, decide_eq_false_iff_not, ge_iff_le, Nat.not_le] at h
  have h2 : a.w * b.p ≤ b.w * a.p := by
    rw [Nat.mul_comm a.w, Nat.mul_comm b.w]; omega
  omega

/-- The same swap, stated with the later job at least as dense as the earlier. -/
theorem cost_swap_le' (t : Nat) (a b : Job) (r : List Job) (h : denser b a = true) :
    costFrom t (b :: a :: r) ≤ costFrom t (a :: b :: r) := by
  have h1 := cost_swap_adjacent t a b r
  simp only [denser, decide_eq_true_eq, ge_iff_le] at h
  have h2 : a.w * b.p ≤ b.w * a.p := by
    rw [Nat.mul_comm a.w, Nat.mul_comm b.w]; omega
  omega

/-- A job at least as dense as every job before it can be moved to the front without raising the cost. -/
theorem cost_move_front (x : Job) (o2 : List Job) :
    ∀ (o1 : List Job) (t : Nat), (∀ y ∈ o1, denser x y = true) →
      costFrom t (x :: (o1 ++ o2)) ≤ costFrom t (o1 ++ x :: o2) := by
  intro o1
  induction o1 with
  | nil => intro t _; exact Nat.le_refl _
  | cons y o1 ih =>
    intro t h
    have hxy : denser x y = true := h y (List.mem_cons_self ..)
    have ih' := ih (t + y.p) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have s := cost_swap_le' t y x (o1 ++ o2) hxy
    have e : costFrom t (y :: (o1 ++ x :: o2)) = y.w * (t + y.p) + costFrom (t + y.p) (o1 ++ x :: o2) := rfl
    have e2 : costFrom t (y :: x :: (o1 ++ o2)) = y.w * (t + y.p) + costFrom (t + y.p) (x :: (o1 ++ o2)) := rfl
    show costFrom t (x :: y :: (o1 ++ o2)) ≤ costFrom t (y :: (o1 ++ x :: o2))
    omega

/-- A list sorted by density costs no more than any permutation of it. -/
theorem cost_sorted_le : ∀ (s o : List Job) (t : Nat), Sorted s → o.Perm s → costFrom t s ≤ costFrom t o := by
  intro s
  induction s with
  | nil =>
    intro o t _ h
    have : o = [] := List.perm_nil.mp h
    subst this; exact Nat.le_refl _
  | cons x s ih =>
    intro o t hs ho
    have hs' : List.Pairwise (fun a b => denser a b = true) (x :: s) := hs
    rw [List.pairwise_cons] at hs'
    obtain ⟨hx, hs2⟩ := hs'
    have hmem : x ∈ o := ho.symm.subset (List.mem_cons_self ..)
    obtain ⟨o1, o2, rfl⟩ := List.append_of_mem hmem
    have hperm : (o1 ++ o2).Perm s := by
      have h1 : (x :: (o1 ++ o2)).Perm (x :: s) :=
        (List.perm_middle.symm).trans ho
      exact (List.perm_cons x).mp h1
    have ih' := ih (o1 ++ o2) (t + x.p) hs2 hperm
    have hall : ∀ y ∈ o1, denser x y = true := fun y hy =>
      hx y (hperm.subset (List.mem_append_left _ hy))
    have mv := cost_move_front x o2 o1 t hall
    have e : costFrom t (x :: s) = x.w * (t + x.p) + costFrom (t + x.p) s := rfl
    have e2 : costFrom t (x :: (o1 ++ o2)) = x.w * (t + x.p) + costFrom (t + x.p) (o1 ++ o2) := rfl
    omega

theorem denser_trans (a b c : Job) (hb : 0 < b.p) (hab : denser a b = true) (hbc : denser b c = true) :
    denser a c = true := by
  simp only [denser, decide_eq_true_eq, ge_iff_le] at hab hbc ⊢
  have h1 := Nat.mul_le_mul_left c.p hab
  have h2 := Nat.mul_le_mul_left a.p hbc
  have h3 : b.p * (a.p * c.w) ≤ b.p * (c.p * a.w) := by
    calc b.p * (a.p * c.w) = a.p * (b.p * c.w) := by ac_rfl
      _ ≤ a.p * (c.p * b.w) := h2
      _ = c.p * (a.p * b.w) := by ac_rfl
      _ ≤ c.p * (b.p * a.w) := h1
      _ = b.p * (c.p * a.w) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h3 hb

theorem denser_total (a b : Job) : denser a b = true ∨ denser b a = true := by
  simp only [denser, decide_eq_true_eq, ge_iff_le]
  omega

theorem insertJob_perm (x : Job) : ∀ l : List Job, (insertJob x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertJob
    split
    · exact List.Perm.refl _
    · exact ((List.Perm.cons y ih).trans (List.Perm.swap x y ys))

theorem smith_perm (js : List Job) : (smith js).Perm js := by
  induction js with
  | nil => exact List.Perm.refl _
  | cons j js ih => exact (insertJob_perm j (smith js)).trans (List.Perm.cons j ih)

theorem lead_denser {a b : Job} (h : lead a b = true) : denser a b = true := by
  unfold lead at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem insertJob_sorted (x : Job) (hx : 0 < x.p) :
    ∀ l : List Job, (∀ j ∈ l, 0 < j.p) → Sorted l → Sorted (insertJob x l) := by
  intro l
  induction l with
  | nil => intro _ _; exact List.pairwise_singleton _ _
  | cons y ys ih =>
    intro hp hs
    have hs' : List.Pairwise (fun a b => denser a b = true) (y :: ys) := hs
    have hs2 := hs'
    rw [List.pairwise_cons] at hs2
    unfold insertJob
    split
    · rename_i hl
      have hxy := lead_denser hl
      show List.Pairwise _ (x :: y :: ys)
      rw [List.pairwise_cons]
      refine ⟨?_, hs'⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact denser_trans x y z (hp y (List.mem_cons_self ..)) hxy (hs2.1 z hz)
    · rename_i hl
      have hyx : denser y x = true := by
        rcases denser_total x y with h | h
        · unfold lead at hl
          simp only [Bool.and_eq_true, not_and, h, Bool.not_eq_true', Bool.or_eq_true,
            decide_eq_true_eq, true_implies] at hl
          cases hyx : denser y x
          · simp [hyx] at hl
          · rfl
        · exact h
      have ih' := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) hs2.2
      show List.Pairwise _ (y :: insertJob x ys)
      rw [List.pairwise_cons]
      refine ⟨?_, ih'⟩
      intro z hz
      have hz' := (insertJob_perm x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact hyx
      · exact hs2.1 z hz'

/-- The Smith order is sorted by density, for jobs with positive processing times. -/
theorem smith_sorted (js : List Job) (hp : ∀ j ∈ js, 0 < j.p) : Sorted (smith js) := by
  induction js with
  | nil => exact List.Pairwise.nil
  | cons j js ih =>
    have hj : 0 < j.p := hp j (List.mem_cons_self ..)
    have hrest : ∀ k ∈ js, 0 < k.p := fun k hk => hp k (List.mem_cons_of_mem _ hk)
    exact insertJob_sorted j hj (smith js)
      (fun k hk => hrest k ((smith_perm js).subset hk)) (ih hrest)

/-- SMITH'S RULE: for jobs with positive processing times, the Smith order costs no more than any permutation. -/
theorem smith_optimal (js : List Job) (hp : ∀ j ∈ js, 0 < j.p) :
    ∀ order : List Job, order.Perm js → cost (smith js) ≤ cost order := by
  intro order ho
  exact cost_sorted_le (smith js) order 0 (smith_sorted js hp) (ho.trans (smith_perm js).symm)

/-- Two permutations of one job list, both sorted by density, have equal cost. -/
theorem smith_unique_cost (o1 o2 : List Job) (hp : o1.Perm o2) (h1 : Sorted o1) (h2 : Sorted o2) :
    cost o1 = cost o2 :=
  Nat.le_antisymm (cost_sorted_le o1 o2 0 h1 hp.symm) (cost_sorted_le o2 o1 0 h2 hp)

/-! ## Witnesses -/

/-- Three jobs with densities 3, 1 and 1/3. -/
def exJobs : List Job := [⟨"slow", 1, 3⟩, ⟨"quick", 3, 1⟩, ⟨"mid", 2, 2⟩]

/-- Non-vacuity of `smith_optimal`: the positivity hypothesis holds for the witness. -/
theorem exJobs_pos : ∀ j ∈ exJobs, 0 < j.p := by decide

/-- The Smith order of the witness is quick, mid, slow; it costs 15, and the order as given costs 27, strictly worse. -/
theorem cost_of_smith_example :
    smith exJobs = [⟨"quick", 3, 1⟩, ⟨"mid", 2, 2⟩, ⟨"slow", 1, 3⟩] ∧
    completion (smith exJobs) = [1, 3, 6] ∧ cost (smith exJobs) = 15 ∧ cost exJobs = 27 ∧
    cost (smith exJobs) < cost exJobs := by decide +kernel

/-- Non-vacuity of `smith_optimal`'s conclusion: the hypothesis holds and the given order is a permutation, so the theorem applies and gives `15 ≤ 27`. -/
theorem smith_example_optimal : cost (smith exJobs) ≤ cost exJobs :=
  smith_optimal exJobs exJobs_pos exJobs (List.Perm.refl _)

/-- Non-vacuity of `smith_sorted`: the sorted order of the witness. -/
theorem smith_example_sorted : Sorted (smith exJobs) :=
  smith_sorted exJobs exJobs_pos

/-- Non-vacuity of `smith_unique_cost`: two equally dense jobs, both orders sorted, permutations of each other, equal cost (8 each). -/
theorem unique_cost_example :
    let a : Job := ⟨"a", 2, 2⟩
    let b : Job := ⟨"b", 1, 1⟩
    Sorted [a, b] ∧ Sorted [b, a] ∧ [a, b].Perm [b, a] ∧ cost [a, b] = cost [b, a] := by
  refine ⟨?_, ?_, List.Perm.swap _ _ _, ?_⟩
  · simp [Sorted, denser]
  · simp [Sorted, denser]
  · decide +kernel

/-- Non-vacuity of the exchange: the earlier job (density 1/3) is not at least as dense as the later (3), and swapping lowers the cost. -/
theorem swap_example :
    denser ⟨"slow", 1, 3⟩ ⟨"quick", 3, 1⟩ = false ∧
    cost [⟨"quick", 3, 1⟩, ⟨"slow", 1, 3⟩] < cost [⟨"slow", 1, 3⟩, ⟨"quick", 3, 1⟩] := by decide +kernel

end LungSpec.Schedule
