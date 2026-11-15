import Std.Data.String.ToNat
/-! # LungSpec.WorkBranch: the branch a retried worker gets

`pool/claim`, before it makes a worktree:

`n=1; while git -C "$repo" rev-parse --verify -q "refs/heads/$br" >/dev/null; do n=$((n + 1)); br=agent/$id-$n; done`

A retry must never meet the branch the last attempt kept. The branch is `agent/<id>`; if a branch of that name exists it is `agent/<id>-2`, then `agent/<id>-3`, and so on: the first name the repository
does not already have. This module is the pure function that decides which one (`name`, `pickIndex`, `pick`), unwired: `Lung.WorkBranchCheck` compares it with the loop above. Decision 0043, slice 1.

The search is a STRUCTURAL recursion on a fuel `Nat` in general position after the two lists, never well-founded recursion (which does not reduce under `decide`): `pick` is the search at fuel
`taken.length + 1`, because at most `taken.length` names can be taken, so one of the first `taken.length + 1` is free. Every definition here reduces in the kernel (`decide` below evaluates all three).

What is proved: the search's string is its number's name (`pickFuel_eq_name`), the search never goes below the number it started at and moves at most one number per step (`pickIndex_ge`,
`pickIndex_le_add`), the names are pairwise different (`name_inj`), the search's answer is free or its whole window is taken (`pickIndex_free_or_window`), and from those the three statements of the
branch: `pick_base` (the bare base when it is free), `pick_free` (the pigeonhole step: the picked name is not taken) and `pick_least` (every smaller number's name is taken). -/
namespace LungSpec.WorkBranch

/-- The `n`-th name: the base itself for `n = 1`, else the base with `-n` appended (`agent/x`, `agent/x-2`, `agent/x-3`, ...). -/
def name (base : String) (n : Nat) : String :=
  if n = 1 then base else base ++ "-" ++ toString n

/-- **The search**: the first name from `n` on that is not in `taken`, in at most `fuel` steps (`fuel` in general position, so the recursion is structural on it). A fuel that runs out answers
`name base n`, the last name reached: a name, never a hole. -/
def pickFuel (taken : List String) (base : String) : Nat → Nat → String
  | 0, n => name base n
  | fuel + 1, n => if name base n ∈ taken then pickFuel taken base fuel (n + 1) else name base n

/-- The number the search chose: `1` for the base itself, `2` for `base-2`, and so on. Structural on its fuel. -/
def pickIndex (taken : List String) (base : String) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if name base n ∈ taken then pickIndex taken base fuel (n + 1) else n

/-- **The branch**: the name for the smallest `n ≥ 1` whose name is not in `taken`. -/
def pick (taken : List String) (base : String) : String :=
  pickFuel taken base (taken.length + 1) 1

/-! ## The two recursions agree, and stay in their fuel -/

/-- **The search's string is its number's name.** -/
theorem pickFuel_eq_name (taken : List String) (base : String) :
    ∀ (fuel n : Nat), pickFuel taken base fuel n = name base (pickIndex taken base fuel n) := by
  intro fuel
  induction fuel with
  | zero => intro n; rfl
  | succ fuel ih =>
    intro n
    show (if name base n ∈ taken then pickFuel taken base fuel (n + 1) else name base n)
      = name base (if name base n ∈ taken then pickIndex taken base fuel (n + 1) else n)
    split
    · exact ih (n + 1)
    · rfl

/-- `pick` is the name of the number the search chose, at fuel `taken.length + 1`. -/
theorem pick_eq_name_pickIndex (taken : List String) (base : String) :
    pick taken base = name base (pickIndex taken base (taken.length + 1) 1) :=
  pickFuel_eq_name taken base (taken.length + 1) 1

/-- **The search never answers a number below the one it started from.** -/
theorem pickIndex_ge (taken : List String) (base : String) : ∀ (fuel n : Nat), n ≤ pickIndex taken base fuel n := by
  intro fuel
  induction fuel with
  | zero => intro n; exact Nat.le_refl n
  | succ fuel ih =>
    intro n
    show (if name base n ∈ taken then pickIndex taken base fuel (n + 1) else n) ≥ n
    split
    · have := ih (n + 1); omega
    · exact Nat.le_refl n

/-- **The search moves one number per step**: from `n` it answers at most `fuel + n`. -/
theorem pickIndex_le_add (taken : List String) (base : String) :
    ∀ (fuel n : Nat), pickIndex taken base fuel n ≤ fuel + n := by
  intro fuel
  induction fuel with
  | zero => intro n; show n ≤ 0 + n; omega
  | succ fuel ih =>
    intro n
    show (if name base n ∈ taken then pickIndex taken base fuel (n + 1) else n) ≤ fuel + 1 + n
    split
    · have := ih (n + 1); omega
    · omega

/-! ## The three statements of the branch

`pick_base` is proved from the search's first step. `pick_free` is the pigeonhole step (at most `|taken|` names can be taken, so a free one is found in `|taken| + 1` tries) and `pick_least` its
least-number companion; both are proved on the number (`pickIndex`) and read back as strings through `pick_eq_name_pickIndex`. -/

/-- **`pick` is the bare base** when the base is free. -/
theorem pick_base (taken : List String) (base : String) (h : base ∉ taken) : pick taken base = base := by
  have hone : name base 1 = base := by simp [name]
  have hf : pickFuel taken base (taken.length + 1) 1 = if name base 1 ∈ taken then pickFuel taken base taken.length 2 else name base 1 := rfl
  rw [pick, hf, hone, ite_eq_right (by simpa using h)]

/-! ## The free name and the least name

The names for `n ≥ 1` are pairwise different (`name_inj`), so a window of `|taken| + 1` of them cannot all be in `taken` (`Nodup.length_le_of_subset`): the search finds a free one inside its fuel. -/

/-- **The names are pairwise different**: the base for `1`, and the base with a different `-n` for each other `n`. Rules out two numbers naming the same branch. -/
theorem name_inj (base : String) {n m : Nat} (h : name base n = name base m) : n = m := by
  unfold name at h
  by_cases h1 : n = 1 <;> by_cases h2 : m = 1
  · omega
  · exfalso
    simp only [h1, h2, ite_true, ite_false] at h
    have := congrArg String.length h
    simp [String.length_append] at this
    have hd : "-".length = 1 := by decide
    omega
  · exfalso
    simp only [h1, h2, ite_true, ite_false] at h
    have := congrArg String.length h
    simp [String.length_append] at this
    have hd : "-".length = 1 := by decide
    omega
  · simp only [h1, h2, ite_false] at h
    have h3 := congrArg String.toList h
    simp only [String.toList_append, List.append_cancel_left_eq] at h3
    exact Nat.repr_injective (String.toList_injective h3)

/-- **The search's invariant**: what it answers is free, or every name in the window it covered is taken. -/
theorem pickIndex_free_or_window (taken : List String) (base : String) :
    ∀ (fuel n : Nat), name base (pickIndex taken base fuel n) ∉ taken ∨ (∀ k, n ≤ k → k < n + fuel → name base k ∈ taken) := by
  intro fuel
  induction fuel with
  | zero => intro n; right; intro k h1 h2; omega
  | succ fuel ih =>
    intro n
    show name base (if name base n ∈ taken then pickIndex taken base fuel (n + 1) else n) ∉ taken ∨ _
    by_cases hn : name base n ∈ taken
    · simp only [hn, ite_true]
      rcases ih (n + 1) with h | h
      · left; exact h
      · right
        intro k h1 h2
        by_cases hk : k = n
        · subst hk; exact hn
        · exact h k (by omega) (by omega)
    · simp only [hn, ite_false]
      exact Or.inl (by simp)

/-- **Every number the search passed over names a taken branch**: the least-number property. -/
theorem pickIndex_least (taken : List String) (base : String) :
    ∀ (fuel n k : Nat), n ≤ k → k < pickIndex taken base fuel n → name base k ∈ taken := by
  intro fuel
  induction fuel with
  | zero => intro n k h1 h2; exact absurd h2 (by show ¬ k < n; omega)
  | succ fuel ih =>
    intro n k h1 h2
    have h2' : k < (if name base n ∈ taken then pickIndex taken base fuel (n + 1) else n) := h2
    by_cases hn : name base n ∈ taken
    · simp only [hn, ite_true] at h2'
      by_cases hk : k = n
      · subst hk; exact hn
      · exact ih (n + 1) k (by omega) h2'
    · simp only [hn, ite_false] at h2'
      omega

/-- **`pick` is not taken**: the free-name property (the pigeonhole step). Rules out the search running out of fuel on a taken name. -/
theorem pick_free (taken : List String) (base : String) : pick taken base ∉ taken := by
  rw [pick_eq_name_pickIndex]
  rcases pickIndex_free_or_window taken base (taken.length + 1) 1 with h | h
  · exact h
  · exfalso
    have hnd : ((List.range' 1 (taken.length + 1)).map (name base)).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map]
      exact List.Pairwise.imp_of_mem (fun {a b} ha hb hne hab =>
        hne (name_inj base hab)) List.nodup_range'
    have hsub : (List.range' 1 (taken.length + 1)).map (name base) ⊆ taken := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
      have := List.mem_range'.mp hk
      exact h k (by omega) (by omega)
    have hl := hnd.length_le_of_subset hsub
    rw [List.length_map, List.length_range'] at hl
    omega

/-- **`pick` is the least free number's name**: every smaller number's name (from `1`) is taken. -/
theorem pick_least (taken : List String) (base : String) (k : Nat) (h1 : 1 ≤ k)
    (hk : k < pickIndex taken base (taken.length + 1) 1) : name base k ∈ taken :=
  pickIndex_least taken base (taken.length + 1) 1 k h1 hk

/-! ## Non-vacuity witnesses: the definitions reduce, and each hypothesis can hold -/

/-- `pick_base`'s hypothesis holds (nothing is taken), and the search answers the base. -/
example : pick [] "agent/x" = "agent/x" := by decide

/-- A gap: `agent/x` and `agent/x-2` taken, `agent/x-3` free. -/
example : pick ["agent/x", "agent/x-2"] "agent/x" = "agent/x-3" := by decide

/-- The order of the list does not matter, only which names occur. -/
example : pick ["agent/x-2", "agent/x"] "agent/x" = "agent/x-3" := by decide

/-- `pick_least`'s hypothesis is met: the picked number is 3, and 1 and 2 are below it. -/
example : pickIndex ["agent/x", "agent/x-2"] "agent/x" 3 1 = 3 := by decide

/-- The base free: the picked number is 1, so nothing is below it. -/
example : pickIndex [] "agent/x" 1 1 = 1 := by decide

/-- `pick_free`'s hypothesis is met on a list with no repeats, and the picked name is not in it. -/
example : pick ["agent/x", "agent/x-2"] "agent/x" ∉ ["agent/x", "agent/x-2"] := by decide

/-- `name`'s numbers are read back. -/
example : name "agent/x" 2 = "agent/x-2" := by decide

end LungSpec.WorkBranch
