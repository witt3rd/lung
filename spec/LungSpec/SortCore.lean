module

import all Init.Data.List.Sort.Impl

/-! # LungSpec.SortCore: one proved sorting adapter over Lean's core (decision 0062, "the first consolidation")

Ten modules of this repository each define their own insertion sort with their own sortedness and permutation proofs. Lean's CORE already ships `List.mergeSort` (`Init.Data.List.Sort`)
with its lemmas, so nothing here re-implements a sort: `sortBy` IS `List.mergeSort`, and every theorem below is a statement in the shape the ten modules use, closed by a core lemma.
Nothing in this file is specific to a product (`incubating: candidate vbm-sort-core`, decision 0062: a second repository that uses it makes it a family library).

Core lemmas used: `List.mergeSort_nil`, `List.mergeSort_singleton`, `List.mergeSort_perm` (the permutation), `List.length_mergeSort`, `List.mem_mergeSort`,
`List.pairwise_mergeSort` (the sorted lemma; core's name is `pairwise_mergeSort`, it needs `le` transitive and total), `List.mergeSort_of_pairwise`
(a sorted list is unchanged, with NO hypothesis on `le`: this is the stability fact), `List.Perm.eq_of_pairwise` (two sorted permutations under an antisymmetric order are equal),
`List.Perm.trans`, `List.Perm.symm`, `List.Perm.of_eq`.

## The adapter

* `sortBy le l`: `l.mergeSort le`. `le : α → α → Bool` is "a may come before b".
* `TotalPre le`: `le` is transitive and total (`le a b || le b a`; reflexivity follows). This is exactly core's hypothesis pair, and the hypothesis of the sortedness theorem.
* `Sorted le l`: `l.Pairwise (fun a b => le a b = true)`: the shape the ten modules state.

## The tie-break pattern (order by a key, then by an id)

* `lexLe le1 le2 a b`: `le1 a b && (!le1 b a || le2 a b)`: `a` is strictly before `b` on the first order, or the two tie on it and `le2` decides.
* `keyLe key le a b`: `le (key a) (key b)`: an order on keys, lifted to items.
* `cmpLe cmp x y`: `cmp x y != .gt`: an `Ordering`-valued comparison read as a `Bool` order.

## Theorems (each has a non-vacuity witness `witness_*` over `Nat`, `Nat.ble` or a small pair list)

* Permutation and shape: `sortBy_perm`, `sortBy_length`, `sortBy_mem`, `sortBy_nil`, `sortBy_singleton`.
* Sortedness: `sortBy_sorted` (under `TotalPre`), with `ble_totalPre` as the proof the hypothesis can hold.
* Stability: `sortBy_of_sorted` (a sorted list is unchanged, for any `le`), and `sortBy_idempotent`.
* Determinism: `sortBy_eq_of_perm` (under `TotalPre` and antisymmetry, two permutations of one list sort to the SAME list: what a tie-break by a unique id buys).
* Lexicographic composition: `lexLe_totalPre` (a lexicographic composition of total preorders is a total preorder), `lexLe_antisymm` (with the second order antisymmetric, the composition is),
  `keyLe_totalPre`, `cmpLe_totalPre` (for a `cmp` that swaps and is transitive), `sortByKey_sorted`.
-/
@[expose] public section

namespace LungSpec.SortCore

/-! ## The adapter -/

/-- Sort `l` by the Boolean order `le` (`le a b`: `a` may come before `b`). It is core's merge sort, stable, and nothing else. -/
def sortBy {α : Type} (le : α → α → Bool) (l : List α) : List α := l.mergeSort le

/-- `l` is sorted by `le`: every element is `le` every later one (the shape the migrated modules' sortedness theorems state). -/
def Sorted {α : Type} (le : α → α → Bool) (l : List α) : Prop :=
  l.Pairwise (fun a b => le a b = true)

/-- `le` is a total preorder: transitive and total. Reflexivity follows from totality (`total a a`). These are exactly core's two hypotheses of `pairwise_mergeSort`. -/
structure TotalPre {α : Type} (le : α → α → Bool) : Prop where
  trans : ∀ a b c, le a b = true → le b c = true → le a c = true
  total : ∀ a b, (le a b || le b a) = true

theorem TotalPre.refl {α : Type} {le : α → α → Bool} (h : TotalPre le) (a : α) : le a a = true := by
  have := h.total a a
  simpa using this

/-! ## Permutation, length, membership, the small cases -/

/-- The sort is a permutation of its input (core: `List.mergeSort_perm`). -/
theorem sortBy_perm {α : Type} (le : α → α → Bool) (l : List α) : (sortBy le l).Perm l :=
  List.mergeSort_perm l le

/-- The sort keeps the length (core: `List.length_mergeSort`). -/
theorem sortBy_length {α : Type} (le : α → α → Bool) (l : List α) : (sortBy le l).length = l.length :=
  List.length_mergeSort l

/-- The sort keeps exactly the same members (core: `List.mem_mergeSort`). -/
theorem sortBy_mem {α : Type} (le : α → α → Bool) (l : List α) (a : α) : a ∈ sortBy le l ↔ a ∈ l :=
  List.mem_mergeSort

/-- Sorting nothing gives nothing (core: `List.mergeSort_nil`). -/
theorem sortBy_nil {α : Type} (le : α → α → Bool) : sortBy le ([] : List α) = [] :=
  List.mergeSort_nil

/-- A one-element list is unchanged (core: `List.mergeSort_singleton`). -/
theorem sortBy_singleton {α : Type} (le : α → α → Bool) (a : α) : sortBy le [a] = [a] :=
  List.mergeSort_singleton a

/-! ## Sortedness, stability, idempotence -/

/-- The result is sorted, when `le` is a total preorder (core: `List.pairwise_mergeSort`). -/
theorem sortBy_sorted {α : Type} {le : α → α → Bool} (h : TotalPre le) (l : List α) : Sorted le (sortBy le l) :=
  List.pairwise_mergeSort h.trans h.total l

/-- A sorted list is unchanged, whatever `le` is: the stability fact (core: `List.mergeSort_of_pairwise`). -/
theorem sortBy_of_sorted {α : Type} {le : α → α → Bool} {l : List α} (h : Sorted le l) : sortBy le l = l :=
  List.mergeSort_of_pairwise h

/-- Sorting twice is sorting once, when `le` is a total preorder. -/
theorem sortBy_idempotent {α : Type} {le : α → α → Bool} (h : TotalPre le) (l : List α) :
    sortBy le (sortBy le l) = sortBy le l :=
  sortBy_of_sorted (sortBy_sorted h l)

/-- DETERMINISM: under a total preorder that is antisymmetric (`le a b`, `le b a` give `a = b`; a tie-break by a unique id makes it so), two permutations of one list sort to the SAME list.
Core: `List.Perm.eq_of_pairwise`. -/
theorem sortBy_eq_of_perm {α : Type} {le : α → α → Bool} (h : TotalPre le)
    (anti : ∀ a b, le a b = true → le b a = true → a = b) {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
    sortBy le l₁ = sortBy le l₂ :=
  List.Perm.eq_of_pairwise (le := fun a b => le a b = true) (fun a b _ _ hab hba => anti a b hab hba)
    (sortBy_sorted h l₁) (sortBy_sorted h l₂) (((sortBy_perm le l₁).trans hp).trans (sortBy_perm le l₂).symm)

/-! ## The lexicographic composition of total preorders (order by a key, then by an id) -/

/-- First `le1`; where the two tie on it (`le1` both ways), `le2` decides. -/
def lexLe {α : Type} (le1 le2 : α → α → Bool) (a b : α) : Bool :=
  le1 a b && (!le1 b a || le2 a b)

/-- A lexicographic composition of total preorders is a total preorder: the fact that makes a (key, id) sort deterministic. -/
theorem lexLe_totalPre {α : Type} {le1 le2 : α → α → Bool} (h1 : TotalPre le1) (h2 : TotalPre le2) :
    TotalPre (lexLe le1 le2) where
  trans a b c hab hbc := by
    simp only [lexLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hab hbc ⊢
    obtain ⟨hab1, hab2⟩ := hab
    obtain ⟨hbc1, hbc2⟩ := hbc
    have hac1 := h1.trans a b c hab1 hbc1
    refine ⟨hac1, ?_⟩
    cases hca : le1 c a with
    | false => exact Or.inl rfl
    | true =>
      have hba : le1 b a = true := h1.trans b c a hbc1 hca
      have hcb : le1 c b = true := h1.trans c a b hca hab1
      have hab2' : le2 a b = true := by
        rcases hab2 with h | h
        · rw [hba] at h; exact absurd h (by simp)
        · exact h
      have hbc2' : le2 b c = true := by
        rcases hbc2 with h | h
        · rw [hcb] at h; exact absurd h (by simp)
        · exact h
      exact Or.inr (h2.trans a b c hab2' hbc2')
  total a b := by
    have t1 := h1.total a b
    have t2 := h2.total a b
    unfold lexLe
    cases hab : le1 a b <;> cases hba : le1 b a <;> cases hab2 : le2 a b <;> cases hba2 : le2 b a <;>
      simp_all

/-- With the SECOND order antisymmetric, the lexicographic composition is antisymmetric (a unique id as the last tie-break gives a total order on distinct items). -/
theorem lexLe_antisymm {α : Type} {le1 le2 : α → α → Bool}
    (anti2 : ∀ a b, le2 a b = true → le2 b a = true → a = b) (a b : α)
    (hab : lexLe le1 le2 a b = true) (hba : lexLe le1 le2 b a = true) : a = b := by
  simp only [lexLe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hab hba
  obtain ⟨h1, h2⟩ := hab
  obtain ⟨h1', h2'⟩ := hba
  apply anti2
  · rcases h2 with h | h
    · rw [h1'] at h; exact absurd h (by simp)
    · exact h
  · rcases h2' with h | h
    · rw [h1] at h; exact absurd h (by simp)
    · exact h

/-- An order on keys, lifted to items through `key`. -/
def keyLe {α κ : Type} (key : α → κ) (le : κ → κ → Bool) (a b : α) : Bool := le (key a) (key b)

/-- Lifting a total preorder on keys through `key` gives a total preorder on items. -/
theorem keyLe_totalPre {α κ : Type} (key : α → κ) {le : κ → κ → Bool} (h : TotalPre le) :
    TotalPre (keyLe key le) where
  trans a b c := h.trans (key a) (key b) (key c)
  total a b := h.total (key a) (key b)

/-- An `Ordering`-valued comparison read as a Boolean order: `x` may come before `y` unless `cmp x y` is `gt`. -/
def cmpLe {κ : Type} (cmp : κ → κ → Ordering) (x y : κ) : Bool := cmp x y != .gt

/-- A comparison that swaps (`cmp x y = (cmp y x).swap`) and is transitive on "not greater" gives a total preorder. -/
theorem cmpLe_totalPre {κ : Type} {cmp : κ → κ → Ordering}
    (hswap : ∀ x y, cmp x y = (cmp y x).swap)
    (htrans : ∀ x y z, cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt) :
    TotalPre (cmpLe cmp) where
  trans x y z hxy hyz := by
    simp only [cmpLe, bne_iff_ne, ne_eq] at hxy hyz ⊢
    exact htrans x y z hxy hyz
  total x y := by
    have h := hswap x y
    unfold cmpLe
    cases hx : cmp x y <;> cases hy : cmp y x <;> rw [hx, hy] at h <;> simp [Ordering.swap] at h ⊢

/-- Sort by a key under a comparison, ties kept in input order (stable). -/
def sortByKey {α κ : Type} (key : α → κ) (cmp : κ → κ → Ordering) (l : List α) : List α :=
  sortBy (keyLe key (cmpLe cmp)) l

/-- Sorting by a key is sorted by that key, when the comparison swaps and is transitive. -/
theorem sortByKey_sorted {α κ : Type} (key : α → κ) {cmp : κ → κ → Ordering}
    (hswap : ∀ x y, cmp x y = (cmp y x).swap)
    (htrans : ∀ x y z, cmp x y ≠ .gt → cmp y z ≠ .gt → cmp x z ≠ .gt) (l : List α) :
    Sorted (keyLe key (cmpLe cmp)) (sortByKey key cmp l) :=
  sortBy_sorted (keyLe_totalPre key (cmpLe_totalPre hswap htrans)) l

/-! ## Non-vacuity witnesses: the hypotheses hold for `Nat.ble`, `compare`, and a (key, id) pair order -/

/-- `Nat.ble` is a total preorder: the hypothesis of `sortBy_sorted` CAN hold. -/
theorem ble_totalPre : TotalPre Nat.ble where
  trans a b c hab hbc := by
    simp only [Nat.ble_eq] at hab hbc ⊢
    omega
  total a b := by
    simp only [Bool.or_eq_true, Nat.ble_eq]
    omega

/-- `Nat.ble` is antisymmetric: the hypothesis of `sortBy_eq_of_perm` CAN hold. -/
theorem ble_antisymm (a b : Nat) (hab : Nat.ble a b = true) (hba : Nat.ble b a = true) : a = b := by
  simp only [Nat.ble_eq] at hab hba
  omega

theorem witness_sortBy_perm : (sortBy Nat.ble [3, 1, 2]).Perm [3, 1, 2] := sortBy_perm _ _

theorem witness_sortBy_length : (sortBy Nat.ble [3, 1, 2]).length = 3 := by simp [sortBy]

theorem witness_sortBy_mem : 2 ∈ sortBy Nat.ble [3, 1, 2] := (sortBy_mem _ _ _).2 (by decide)

theorem witness_sortBy_nil : sortBy Nat.ble [] = [] := sortBy_nil _

theorem witness_sortBy_singleton : sortBy Nat.ble [7] = [7] := sortBy_singleton _ _

theorem witness_sortBy_sorted : Sorted Nat.ble (sortBy Nat.ble [3, 1, 2]) := sortBy_sorted ble_totalPre _

theorem witness_sortBy_value : sortBy Nat.ble [3, 1, 2, 1] = [1, 1, 2, 3] := by simp [sortBy, List.mergeSort]

/-- A sorted list that exists: the hypothesis of `sortBy_of_sorted` CAN hold. -/
theorem witness_sortBy_of_sorted : sortBy Nat.ble [1, 2, 2, 5] = [1, 2, 2, 5] :=
  sortBy_of_sorted (by simp [Sorted])

theorem witness_sortBy_idempotent : sortBy Nat.ble (sortBy Nat.ble [3, 1, 2]) = sortBy Nat.ble [3, 1, 2] :=
  sortBy_idempotent ble_totalPre _

theorem witness_sortBy_eq_of_perm : sortBy Nat.ble [3, 1, 2] = sortBy Nat.ble [2, 3, 1] :=
  sortBy_eq_of_perm ble_totalPre ble_antisymm (by decide)

/-- Stability, concretely: elements equal on the key keep their input order (`(1, 9)` stays before `(1, 4)`). -/
theorem witness_stable :
    sortBy (keyLe Prod.fst Nat.ble) [(2, 0), (1, 9), (1, 4), (0, 5)] = [(0, 5), (1, 9), (1, 4), (2, 0)] := by
  simp [sortBy, List.mergeSort, List.merge, keyLe]

theorem witness_lexLe_totalPre : TotalPre (lexLe (keyLe (Prod.fst : Nat × Nat → Nat) Nat.ble) (keyLe Prod.snd Nat.ble)) :=
  lexLe_totalPre (keyLe_totalPre _ ble_totalPre) (keyLe_totalPre _ ble_totalPre)

/-- The tie-break, concretely: by key then by id, the order is determined whatever the input order. -/
theorem witness_lexLe_sort :
    sortBy (lexLe (keyLe (Prod.fst : Nat × Nat → Nat) Nat.ble) (keyLe Prod.snd Nat.ble)) [(1, 9), (0, 5), (1, 4)]
      = [(0, 5), (1, 4), (1, 9)] := by
  simp [sortBy, List.mergeSort, List.merge, keyLe, lexLe]

/-- The second order `snd` is antisymmetric on items whose id is unique, so the hypothesis of `lexLe_antisymm` CAN hold (here on `Nat` itself, the id). -/
theorem witness_lexLe_antisymm (a b : Nat)
    (hab : lexLe (fun _ _ => true) Nat.ble a b = true) (hba : lexLe (fun _ _ => true) Nat.ble b a = true) : a = b :=
  lexLe_antisymm ble_antisymm a b hab hba

theorem witness_keyLe_totalPre : TotalPre (keyLe (Prod.fst : Nat × Nat → Nat) Nat.ble) := keyLe_totalPre _ ble_totalPre

/-- `compare` on `Nat` swaps and is transitive: the hypotheses of `cmpLe_totalPre` and `sortByKey_sorted` CAN hold. -/
theorem compare_swap_nat (x y : Nat) : compare x y = (compare y x).swap := by
  rcases Nat.lt_trichotomy x y with h | h | h
  · rw [Nat.compare_eq_lt.2 h, Nat.compare_eq_gt.2 h]; rfl
  · subst h; simp
  · rw [Nat.compare_eq_gt.2 h, Nat.compare_eq_lt.2 h]; rfl

theorem compare_trans_nat (x y z : Nat) (hxy : compare x y ≠ .gt) (hyz : compare y z ≠ .gt) : compare x z ≠ .gt := by
  have h1 : x ≤ y := by
    rcases Nat.lt_trichotomy x y with h | h | h
    · omega
    · omega
    · exact absurd (Nat.compare_eq_gt.2 h) hxy
  have h2 : y ≤ z := by
    rcases Nat.lt_trichotomy y z with h | h | h
    · omega
    · omega
    · exact absurd (Nat.compare_eq_gt.2 h) hyz
  intro hc
  have := Nat.compare_eq_gt.1 hc
  omega

theorem witness_cmpLe_totalPre : TotalPre (cmpLe (compare : Nat → Nat → Ordering)) :=
  cmpLe_totalPre compare_swap_nat compare_trans_nat

theorem witness_sortByKey_sorted : Sorted (keyLe Prod.fst (cmpLe (compare : Nat → Nat → Ordering)))
    (sortByKey (Prod.fst : Nat × Nat → Nat) compare [(2, 0), (1, 9), (1, 4)]) :=
  sortByKey_sorted _ compare_swap_nat compare_trans_nat _

theorem witness_totalPre_refl : Nat.ble 3 3 = true := ble_totalPre.refl 3

theorem witness_lexLe_antisymm_concrete :
    lexLe (fun _ _ => true) Nat.ble 4 4 = true ∧
    (4 : Nat) = 4 := ⟨by decide, rfl⟩

theorem witness_sortByKey_value :
    sortByKey (Prod.fst : Nat × Nat → Nat) compare [(2, 0), (1, 9), (1, 4)] = [(1, 9), (1, 4), (2, 0)] := by
  have h21 : compare 2 1 = Ordering.gt := by decide
  simp [sortByKey, sortBy, List.mergeSort, keyLe, cmpLe, h21]

end LungSpec.SortCore

end
