/-! # RiskOrder: test the hurdles in increasing cost over failure probability (decision 0059, principle 13; unwired)

A project needs EVERY hurdle to clear (a series system). Hurdle `i` costs `c_i` to test and FAILS with probability `q_i`. They are tested one at a time, in some order, and testing stops at the
first failure. The expected cost of an order is the sum over positions of the hurdle's cost times the probability that every earlier hurdle passed. **The order that minimises it tests in
increasing `c_i / q_i`**: cheap per unit of risk first, so the hard (likely-to-fail) problem goes first unless it is disproportionately dear ("if we can't do the hard stuff, the easy stuff doesn't
matter"). This module STATES the rule and PROVES it, by the exchange argument of `LungSpec.Schedule` (Smith's rule). **Nothing imports it**: it is unwired.

**Independence of the hurdles is assumed.** Where hurdles are dependent (one test informs another) the rule is a guide, not a theorem.

* No fractions, no division. A probability is in permille (`failPermille ≤ 1000`, `passPermille = 1000 - failPermille`). `sooner a b` is `a.cost * b.failPermille ≤ b.cost * a.failPermille`, i.e.
  `a.cost / a.failPermille ≤ b.cost / b.failPermille` for positive failure probabilities.
* THE SCALE. `reachProduct hs` is the product of the pass permilles of `hs`: the probability of passing all of them, scaled by `1000 ^ hs.length`, exact. `expectedFrom r order` is the expected
  cost of `order` when the position before it was reached with scaled reach `r` (scale `1000 ^ k` for `k` hurdles already passed): the sum over positions of `cost * (reach scaled by 1000 ^ position)
  * 1000 ^ (hurdles after it)`. So every term has the one scale `1000 ^ (n - 1)` for an order of `n ≥ 1` hurdles: `expectedCost order = expectedFrom 1 order` is the expected cost TIMES
  `1000 ^ (n - 1)`, an exact `Nat`. Two permutations of one list have the same `n`, so their costs compare directly.
* `riskFirst` is an insertion sort by `sooner`, ties (equal ratios) by id; it is a permutation (`riskFirst_perm`) and sorted when every failure probability is positive (`riskFirst_sorted`;
  positivity is what makes `sooner` transitive, `sooner_trans`).

## The proof, in three lemmas

1. **The adjacent exchange** (`expectedFrom_swap_adjacent`, the exact difference): with `K = 1000 ^ rest.length`,
   `expectedFrom r (a :: b :: rest) + r * K * (b.cost * a.failPermille) = expectedFrom r (b :: a :: rest) + r * K * (a.cost * b.failPermille)`:
   the difference depends only on the two hurdles and the reach `r`. Hence putting first the hurdle that is sooner never raises the cost (`expectedFrom_swap_le`).
2. **Move to the front** (`expectedFrom_move_front`): a hurdle at least as soon as every hurdle before it moves to the front without raising the cost.
3. **Sorted is no worse than any permutation** (`expectedFrom_sorted_le`): induction on the sorted list, as in `Schedule.cost_sorted_le`.

Proved: `expectedFrom_eq_mul` (linear in the reach), `expectedFrom_swap_adjacent`, `expectedFrom_swap_le`, `expectedFrom_move_front`, `expectedFrom_sorted_le`, `sooner_trans`, `sooner_total`,
`riskFirst_perm`, `riskFirst_sorted`, `riskFirst_optimal` (every failure probability positive: the risk-first order costs no more than any permutation), `hard_first` and `hard_first_strict` (equal
cost: the likelier to fail goes first), `cheap_first` and `cheap_first_strict` (equal failure probability: the cheaper goes first), `expensive_hard_can_wait` (a hurdle likelier to fail but ten times
dearer is correctly tested AFTER the cheaper, less risky one: the rule is not "hardest first" blindly), `expectedCost_example` (three hurdles: the risk-first order costs 4 600 000 against
8 960 000 for its reverse, scaled by `1000 ^ 2`), `riskFirst_example_optimal` and `riskFirst_example_sorted` (the hypotheses of the theorems hold on the witness).

What is NOT proved here: dependent hurdles, a payoff for the hurdles that pass, hurdles that can be retried or partly tested. -/
namespace LungSpec.RiskOrder

/-- A hurdle: a name, the cost to test it, and its probability of failing, in permille (at most 1000). -/
structure Hurdle where
  /-- The hurdle's name; it breaks a tie between equal ratios. -/
  id : String
  /-- The cost to test it. -/
  cost : Nat
  /-- The probability that it fails, in permille. -/
  failPermille : Nat
  /-- A probability is at most one. -/
  le_thousand : failPermille ≤ 1000
  deriving Repr, DecidableEq

/-- The probability that the hurdle passes, in permille. -/
def Hurdle.passPermille (h : Hurdle) : Nat := 1000 - h.failPermille

/-- The probability of passing every hurdle of the list, scaled by `1000 ^ length`: the product of the pass permilles. -/
def reachProduct : List Hurdle → Nat
  | [] => 1
  | h :: hs => h.passPermille * reachProduct hs

/-- The expected cost of testing `order` in that order, stopping at the first failure, when the position before it is reached with scaled reach `r`: the cost of each hurdle times
the scaled probability of reaching it, every term at the one scale `1000 ^ (length - 1)`. -/
def expectedFrom (r : Nat) : List Hurdle → Nat
  | [] => 0
  | h :: hs => h.cost * r * 1000 ^ hs.length + expectedFrom (r * h.passPermille) hs

/-- The expected cost of testing the hurdles in the given order: the sum over positions of cost times the scaled probability of reaching it; times `1000 ^ (length - 1)`, exact. -/
def expectedCost (order : List Hurdle) : Nat := expectedFrom 1 order

/-- `a` is at least as good to test first as `b`: `a.cost / a.failPermille ≤ b.cost / b.failPermille`, without division. -/
def sooner (a b : Hurdle) : Bool := decide (a.cost * b.failPermille ≤ b.cost * a.failPermille)

/-- Sorted by risk: every hurdle is at least as good to test first as each later one. -/
def Sorted (l : List Hurdle) : Prop := List.Pairwise (fun a b => sooner a b = true) l

/-- `a` goes in front of `b`: sooner, and on equal ratios the smaller id first. -/
def lead (a b : Hurdle) : Bool := sooner a b && (!sooner b a || decide (a.id < b.id))

/-- Insert a hurdle into a list (sorted by `lead`). -/
def insertHurdle (x : Hurdle) : List Hurdle → List Hurdle
  | [] => [x]
  | y :: ys => if lead x y then x :: y :: ys else y :: insertHurdle x ys

/-- The risk-first order: an insertion sort by cost over failure probability, ties by id. -/
def riskFirst : List Hurdle → List Hurdle
  | [] => []
  | h :: hs => insertHurdle h (riskFirst hs)

/-- The expected cost is linear in the reach. -/
theorem expectedFrom_eq_mul (l : List Hurdle) : ∀ r : Nat, expectedFrom r l = r * expectedFrom 1 l := by
  induction l with
  | nil => intro r; simp [expectedFrom]
  | cons h hs ih =>
    intro r
    simp only [expectedFrom, ih (r * h.passPermille), ih (1 * h.passPermille)]
    rw [Nat.mul_add]
    have e1 : r * (h.cost * 1 * 1000 ^ hs.length) = h.cost * r * 1000 ^ hs.length := by
      rw [Nat.mul_one]; ac_rfl
    have e2 : r * (1 * h.passPermille * expectedFrom 1 hs) = r * h.passPermille * expectedFrom 1 hs := by
      rw [Nat.one_mul]; ac_rfl
    rw [e1, e2]

/-- THE ADJACENT EXCHANGE, exact: swapping two adjacent hurdles changes the expected cost by `b.cost * a.failPermille` against `a.cost * b.failPermille`, times the reach and the scale, whatever follows. -/
theorem expectedFrom_swap_adjacent (r : Nat) (a b : Hurdle) (rest : List Hurdle) :
    expectedFrom r (a :: b :: rest) + r * 1000 ^ rest.length * (b.cost * a.failPermille) =
      expectedFrom r (b :: a :: rest) + r * 1000 ^ rest.length * (a.cost * b.failPermille) := by
  have ha := a.le_thousand
  have hb := b.le_thousand
  have hpa : a.passPermille + a.failPermille = 1000 := by unfold Hurdle.passPermille; omega
  have hpb : b.passPermille + b.failPermille = 1000 := by unfold Hurdle.passPermille; omega
  have key : a.cost * 1000 + b.cost * a.passPermille + b.cost * a.failPermille =
      b.cost * 1000 + a.cost * b.passPermille + a.cost * b.failPermille := by
    have e1 : b.cost * (a.passPermille + a.failPermille) = b.cost * 1000 := by rw [hpa]
    have e2 : a.cost * (b.passPermille + b.failPermille) = a.cost * 1000 := by rw [hpb]
    rw [Nat.mul_add] at e1 e2
    omega
  have key2 := congrArg (fun z => r * 1000 ^ rest.length * z) key
  simp only [Nat.mul_add] at key2
  have tail : expectedFrom (r * a.passPermille * b.passPermille) rest =
      expectedFrom (r * b.passPermille * a.passPermille) rest := by
    rw [Nat.mul_right_comm r a.passPermille b.passPermille]
  have hl : (a :: b :: rest).length = rest.length + 2 := rfl
  simp only [expectedFrom, List.length_cons, tail]
  have p1 : a.cost * r * (1000 ^ rest.length * 1000 * 1000 / 1000) = a.cost * r * (1000 ^ rest.length * 1000) := by
    rw [Nat.mul_div_assoc _ (by decide : 1000 ∣ 1000), Nat.div_self (by decide), Nat.mul_one]
  rw [Nat.pow_succ]
  have f1 : a.cost * r * (1000 ^ rest.length * 1000) = r * 1000 ^ rest.length * (a.cost * 1000) := by ac_rfl
  have f2 : b.cost * (r * a.passPermille) * 1000 ^ rest.length = r * 1000 ^ rest.length * (b.cost * a.passPermille) := by ac_rfl
  have f3 : b.cost * r * (1000 ^ rest.length * 1000) = r * 1000 ^ rest.length * (b.cost * 1000) := by ac_rfl
  have f4 : a.cost * (r * b.passPermille) * 1000 ^ rest.length = r * 1000 ^ rest.length * (a.cost * b.passPermille) := by ac_rfl
  rw [f1, f2, f3, f4]
  omega

/-- Putting first the hurdle that is sooner (the later one is at least as good to test first) does not increase the expected cost. -/
theorem expectedFrom_swap_le (r : Nat) (a b : Hurdle) (rest : List Hurdle) (h : sooner b a = true) :
    expectedFrom r (b :: a :: rest) ≤ expectedFrom r (a :: b :: rest) := by
  have h1 := expectedFrom_swap_adjacent r a b rest
  simp only [sooner, decide_eq_true_eq] at h
  have h2 := Nat.mul_le_mul_left (r * 1000 ^ rest.length) h
  omega

/-- A hurdle at least as good to test first as every hurdle before it can be moved to the front without raising the expected cost. -/
theorem expectedFrom_move_front (x : Hurdle) (o2 : List Hurdle) :
    ∀ (o1 : List Hurdle) (r : Nat), (∀ y ∈ o1, sooner x y = true) →
      expectedFrom r (x :: (o1 ++ o2)) ≤ expectedFrom r (o1 ++ x :: o2) := by
  intro o1
  induction o1 with
  | nil => intro r _; exact Nat.le_refl _
  | cons y o1 ih =>
    intro r h
    have hxy : sooner x y = true := h y (List.mem_cons_self ..)
    have ih' := ih (r * y.passPermille) (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have s := expectedFrom_swap_le r y x (o1 ++ o2) hxy
    have hlen : (o1 ++ x :: o2).length = (o1 ++ o2).length + 1 := by simp; omega
    have e : expectedFrom r (y :: (o1 ++ x :: o2)) =
        y.cost * r * 1000 ^ (o1 ++ x :: o2).length + expectedFrom (r * y.passPermille) (o1 ++ x :: o2) := rfl
    have e2 : expectedFrom r (y :: x :: (o1 ++ o2)) =
        y.cost * r * (1000 ^ (o1 ++ o2).length * 1000) + expectedFrom (r * y.passPermille) (x :: (o1 ++ o2)) := by
      simp only [expectedFrom, List.length_cons, Nat.pow_succ]
    have e3 : y.cost * r * 1000 ^ (o1 ++ x :: o2).length = y.cost * r * (1000 ^ (o1 ++ o2).length * 1000) := by
      rw [hlen, Nat.pow_succ]
    show expectedFrom r (x :: y :: (o1 ++ o2)) ≤ expectedFrom r (y :: (o1 ++ x :: o2))
    omega

/-- A list sorted by risk costs no more than any permutation of it, from any reach. -/
theorem expectedFrom_sorted_le :
    ∀ (s o : List Hurdle) (r : Nat), Sorted s → o.Perm s → expectedFrom r s ≤ expectedFrom r o := by
  intro s
  induction s with
  | nil =>
    intro o r _ h
    have : o = [] := List.perm_nil.mp h
    subst this; exact Nat.le_refl _
  | cons x s ih =>
    intro o r hs ho
    have hs' : List.Pairwise (fun a b => sooner a b = true) (x :: s) := hs
    rw [List.pairwise_cons] at hs'
    obtain ⟨hx, hs2⟩ := hs'
    have hmem : x ∈ o := ho.symm.subset (List.mem_cons_self ..)
    obtain ⟨o1, o2, rfl⟩ := List.append_of_mem hmem
    have hperm : (o1 ++ o2).Perm s := by
      have h1 : (x :: (o1 ++ o2)).Perm (x :: s) :=
        (List.perm_middle.symm).trans ho
      exact (List.perm_cons x).mp h1
    have ih' := ih (o1 ++ o2) (r * x.passPermille) hs2 hperm
    have hall : ∀ y ∈ o1, sooner x y = true := fun y hy =>
      hx y (hperm.subset (List.mem_append_left _ hy))
    have mv := expectedFrom_move_front x o2 o1 r hall
    have hl : (o1 ++ o2).length = s.length := hperm.length_eq
    have e : expectedFrom r (x :: s) =
        x.cost * r * 1000 ^ s.length + expectedFrom (r * x.passPermille) s := rfl
    have e2 : expectedFrom r (x :: (o1 ++ o2)) =
        x.cost * r * 1000 ^ s.length + expectedFrom (r * x.passPermille) (o1 ++ o2) := by
      simp only [expectedFrom, hl]
    omega

theorem sooner_trans (a b c : Hurdle) (hb : 0 < b.failPermille) (hab : sooner a b = true) (hbc : sooner b c = true) :
    sooner a c = true := by
  simp only [sooner, decide_eq_true_eq] at hab hbc ⊢
  have h1 := Nat.mul_le_mul_right c.failPermille hab
  have h2 := Nat.mul_le_mul_right a.failPermille hbc
  have h3 : b.failPermille * (a.cost * c.failPermille) ≤ b.failPermille * (c.cost * a.failPermille) := by
    calc b.failPermille * (a.cost * c.failPermille) = (a.cost * b.failPermille) * c.failPermille := by ac_rfl
      _ ≤ (b.cost * a.failPermille) * c.failPermille := h1
      _ = (b.cost * c.failPermille) * a.failPermille := by ac_rfl
      _ ≤ (c.cost * b.failPermille) * a.failPermille := h2
      _ = b.failPermille * (c.cost * a.failPermille) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left h3 hb

theorem sooner_total (a b : Hurdle) : sooner a b = true ∨ sooner b a = true := by
  simp only [sooner, decide_eq_true_eq]
  omega

theorem insertHurdle_perm (x : Hurdle) : ∀ l : List Hurdle, (insertHurdle x l).Perm (x :: l) := by
  intro l
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertHurdle
    split
    · exact List.Perm.refl _
    · exact ((List.Perm.cons y ih).trans (List.Perm.swap x y ys))

/-- The risk-first order is a permutation of the hurdles. -/
theorem riskFirst_perm (hs : List Hurdle) : (riskFirst hs).Perm hs := by
  induction hs with
  | nil => exact List.Perm.refl _
  | cons j js ih => exact (insertHurdle_perm j (riskFirst js)).trans (List.Perm.cons j ih)

theorem lead_sooner {a b : Hurdle} (h : lead a b = true) : sooner a b = true := by
  unfold lead at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem insertHurdle_sorted (x : Hurdle) (hx : 0 < x.failPermille) :
    ∀ l : List Hurdle, (∀ j ∈ l, 0 < j.failPermille) → Sorted l → Sorted (insertHurdle x l) := by
  intro l
  induction l with
  | nil => intro _ _; exact List.pairwise_singleton _ _
  | cons y ys ih =>
    intro hp hs
    have hs' : List.Pairwise (fun a b => sooner a b = true) (y :: ys) := hs
    have hs2 := hs'
    rw [List.pairwise_cons] at hs2
    unfold insertHurdle
    split
    · rename_i hl
      have hxy := lead_sooner hl
      show List.Pairwise _ (x :: y :: ys)
      rw [List.pairwise_cons]
      refine ⟨?_, hs'⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact sooner_trans x y z (hp y (List.mem_cons_self ..)) hxy (hs2.1 z hz)
    · rename_i hl
      have hyx : sooner y x = true := by
        rcases sooner_total x y with h | h
        · unfold lead at hl
          simp only [Bool.and_eq_true, not_and, h, Bool.not_eq_true', Bool.or_eq_true,
            decide_eq_true_eq, true_implies] at hl
          cases hyx : sooner y x
          · simp [hyx] at hl
          · rfl
        · exact h
      have ih' := ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) hs2.2
      show List.Pairwise _ (y :: insertHurdle x ys)
      rw [List.pairwise_cons]
      refine ⟨?_, ih'⟩
      intro z hz
      have hz' := (insertHurdle_perm x ys).subset hz
      rcases List.mem_cons.mp hz' with rfl | hz'
      · exact hyx
      · exact hs2.1 z hz'

/-- The risk-first order is sorted by cost over failure probability, for hurdles that can fail. -/
theorem riskFirst_sorted (hs : List Hurdle) (hp : ∀ j ∈ hs, 0 < j.failPermille) : Sorted (riskFirst hs) := by
  induction hs with
  | nil => exact List.Pairwise.nil
  | cons j js ih =>
    have hj : 0 < j.failPermille := hp j (List.mem_cons_self ..)
    have hrest : ∀ k ∈ js, 0 < k.failPermille := fun k hk => hp k (List.mem_cons_of_mem _ hk)
    exact insertHurdle_sorted j hj (riskFirst js)
      (fun k hk => hrest k ((riskFirst_perm js).subset hk)) (ih hrest)

/-- THE RISK-FIRST RULE: for hurdles that can fail, testing in increasing cost over failure probability costs no more, in expectation, than any other order. -/
theorem riskFirst_optimal (hs : List Hurdle) (hp : ∀ j ∈ hs, 0 < j.failPermille) :
    ∀ order : List Hurdle, order.Perm hs → expectedCost (riskFirst hs) ≤ expectedCost order := by
  intro order ho
  exact expectedFrom_sorted_le (riskFirst hs) order 1 (riskFirst_sorted hs hp)
    (ho.trans (riskFirst_perm hs).symm)

/-- Equal cost: the hurdle likelier to fail is at least as good to test first. -/
theorem hard_first (a b : Hurdle) (hc : a.cost = b.cost) (hf : b.failPermille ≤ a.failPermille) :
    sooner a b = true := by
  simp only [sooner, decide_eq_true_eq, hc]
  exact Nat.mul_le_mul_left _ hf

/-- Equal cost, one strictly likelier to fail (and costing something): it goes strictly first, the other is NOT at least as good first. -/
theorem hard_first_strict (a b : Hurdle) (hc : a.cost = b.cost) (hpos : 0 < a.cost)
    (hf : b.failPermille < a.failPermille) : sooner a b = true ∧ sooner b a = false := by
  refine ⟨hard_first a b hc (Nat.le_of_lt hf), ?_⟩
  simp only [sooner, decide_eq_false_iff_not, Nat.not_le, hc]
  rw [← hc]
  exact Nat.mul_lt_mul_of_pos_left hf hpos

/-- Equal failure probability: the cheaper hurdle is at least as good to test first. -/
theorem cheap_first (a b : Hurdle) (hf : a.failPermille = b.failPermille) (hc : a.cost ≤ b.cost) :
    sooner a b = true := by
  simp only [sooner, decide_eq_true_eq, hf]
  exact Nat.mul_le_mul_right _ hc

/-- Equal failure probability (positive), one strictly cheaper: it goes strictly first. -/
theorem cheap_first_strict (a b : Hurdle) (hf : a.failPermille = b.failPermille) (hpos : 0 < a.failPermille)
    (hc : a.cost < b.cost) : sooner a b = true ∧ sooner b a = false := by
  refine ⟨cheap_first a b hf (Nat.le_of_lt hc), ?_⟩
  simp only [sooner, decide_eq_false_iff_not, Nat.not_le, hf]
  rw [← hf]
  exact Nat.mul_lt_mul_of_pos_right hc hpos

/-! ## Witnesses -/

/-- The hurdle that fails one time in five and costs ten. -/
def dearHard : Hurdle := ⟨"dear-hard", 10, 200, by decide⟩

/-- A cheap hurdle that fails one time in ten and costs one. -/
def cheapEasy : Hurdle := ⟨"cheap-easy", 1, 100, by decide⟩

/-- A hurdle likelier to fail (200 against 100 permille) but ten times dearer is correctly tested AFTER the cheaper, less risky one: the rule is not "hardest first" blindly. The risk-first order
puts the cheap one first, and it is strictly cheaper (10 000 against 10 800, scale 1000). -/
theorem expensive_hard_can_wait :
    dearHard.failPermille > cheapEasy.failPermille ∧ dearHard.cost = 10 * cheapEasy.cost ∧
    sooner cheapEasy dearHard = true ∧ sooner dearHard cheapEasy = false ∧
    riskFirst [dearHard, cheapEasy] = [cheapEasy, dearHard] ∧
    expectedCost [cheapEasy, dearHard] = 10000 ∧ expectedCost [dearHard, cheapEasy] = 10800 ∧
    expectedCost [cheapEasy, dearHard] < expectedCost [dearHard, cheapEasy] := by decide +kernel

/-- Three hurdles: costs 5, 3, 2 and failure probabilities 100, 300, 600 permille. -/
def exHurdles : List Hurdle :=
  [⟨"slow", 5, 100, by decide⟩, ⟨"mid", 3, 300, by decide⟩, ⟨"hard", 2, 600, by decide⟩]

/-- The risk-first order of the witness is hard, mid, slow; it costs 4 600 000 (scale `1000 ^ 2`), against 8 960 000 for the reverse: strictly worse. -/
theorem expectedCost_example :
    riskFirst exHurdles = [⟨"hard", 2, 600, by decide⟩, ⟨"mid", 3, 300, by decide⟩, ⟨"slow", 5, 100, by decide⟩] ∧
    reachProduct exHurdles = 900 * 700 * 400 ∧
    expectedCost (riskFirst exHurdles) = 4600000 ∧ expectedCost (riskFirst exHurdles).reverse = 8960000 ∧
    expectedCost (riskFirst exHurdles) < expectedCost (riskFirst exHurdles).reverse := by decide +kernel

/-- Non-vacuity of `riskFirst_optimal`: every hurdle of the witness can fail. -/
theorem exHurdles_fail : ∀ j ∈ exHurdles, 0 < j.failPermille := by decide

/-- Non-vacuity of `riskFirst_optimal`'s conclusion: the hypotheses hold and the order as given is a permutation, so the theorem applies. -/
theorem riskFirst_example_optimal : expectedCost (riskFirst exHurdles) ≤ expectedCost exHurdles :=
  riskFirst_optimal exHurdles exHurdles_fail exHurdles (List.Perm.refl _)

/-- Non-vacuity of `riskFirst_sorted`. -/
theorem riskFirst_example_sorted : Sorted (riskFirst exHurdles) :=
  riskFirst_sorted exHurdles exHurdles_fail

/-- Non-vacuity of the exchange: the earlier hurdle (slow) is not at least as good first as the later (hard), and swapping lowers the expected cost. -/
theorem swap_example :
    sooner ⟨"slow", 5, 100, by decide⟩ ⟨"hard", 2, 600, by decide⟩ = false ∧
    expectedCost [⟨"hard", 2, 600, by decide⟩, ⟨"slow", 5, 100, by decide⟩] <
      expectedCost [⟨"slow", 5, 100, by decide⟩, ⟨"hard", 2, 600, by decide⟩] := by decide +kernel

/-- Non-vacuity of `hard_first`: the pair of equal cost where `a` is likelier to fail. -/
theorem hard_first_example :
    sooner ⟨"a", 4, 500, by decide⟩ ⟨"b", 4, 200, by decide⟩ = true ∧
    sooner ⟨"b", 4, 200, by decide⟩ ⟨"a", 4, 500, by decide⟩ = false := by decide +kernel

/-- Non-vacuity of `cheap_first`: the pair of equal failure probability where `a` is cheaper. -/
theorem cheap_first_example :
    sooner ⟨"a", 2, 300, by decide⟩ ⟨"b", 7, 300, by decide⟩ = true ∧
    sooner ⟨"b", 7, 300, by decide⟩ ⟨"a", 2, 300, by decide⟩ = false := by decide +kernel

end LungSpec.RiskOrder
