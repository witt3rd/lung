module

/-! # LungSpec.GrantNarrowing: Capability grant narrowing across ceiling, scope chain, and bindings

Pure specification of capability grant narrowing:
* `Capability`: a named capability (`id : String`).
* `GrantSet := List Capability`: a finite set of permitted capabilities.
* `intersect`: retains only capabilities present in both grant sets.
* `effectiveGrant ceiling scopeChain bindings`: starts from `ceiling`, narrows sequentially
  through every policy in `scopeChain`, and finally narrows by `bindings`.

## Proved properties (each with a concrete non-vacuity witness)
* `child_never_widens_parent`: appending a child scope policy `child` to `scopeChain` can never
  add a capability not already permitted by `effectiveGrant ceiling scopeChain bindings`.
* `grant_subset_ceiling`: every capability in `effectiveGrant ceiling scopeChain bindings` is
  permitted by `ceiling`.
* `grant_subset_bindings`: every capability in `effectiveGrant ceiling scopeChain bindings` is
  permitted by `bindings`.
-/

@[expose] public section

namespace LungSpec.GrantNarrowing

/-- A named capability that may be granted or denied by a policy. -/
structure Capability where
  id : String
  deriving DecidableEq, Repr

/-- A grant set represented as a list of capabilities. -/
abbrev GrantSet := List Capability

/-- Retain only capabilities in `a` that are also present in `b`. -/
def intersect (a b : GrantSet) : GrantSet :=
  a.filter (fun c => decide (c ∈ b))

/-- Compute the effective grant by narrowing `ceiling` through each scope policy in
    `scopeChain` (parent-to-child order), then intersecting with `bindings`. -/
def effectiveGrant (ceiling : GrantSet) (scopeChain : List GrantSet) (bindings : GrantSet) :
    GrantSet :=
  intersect (scopeChain.foldl intersect ceiling) bindings

/-! ## Membership characterization -/

@[simp]
theorem mem_intersect {c : Capability} {a b : GrantSet} :
    c ∈ intersect a b ↔ c ∈ a ∧ c ∈ b := by
  simp [intersect, List.mem_filter]

theorem mem_foldl_intersect {c : Capability} {init : GrantSet} {chain : List GrantSet} :
    c ∈ chain.foldl intersect init ↔ c ∈ init ∧ ∀ s ∈ chain, c ∈ s := by
  induction chain generalizing init with
  | nil =>
    simp
  | cons s rest ih =>
    simp only [List.foldl_cons, ih, mem_intersect, List.mem_cons]
    constructor
    · rintro ⟨⟨hinit, hs⟩, hrest⟩
      refine ⟨hinit, fun t ht => ?_⟩
      rcases ht with rfl | ht
      · exact hs
      · exact hrest t ht
    · rintro ⟨hinit, hall⟩
      refine ⟨⟨hinit, hall s (Or.inl rfl)⟩, fun t ht => hall t (Or.inr ht)⟩

theorem mem_effectiveGrant {c : Capability} {ceiling : GrantSet} {scopeChain : List GrantSet}
    {bindings : GrantSet} :
    c ∈ effectiveGrant ceiling scopeChain bindings ↔
      c ∈ ceiling ∧ (∀ s ∈ scopeChain, c ∈ s) ∧ c ∈ bindings := by
  simp [effectiveGrant, mem_intersect, mem_foldl_intersect, and_assoc]

/-! ## Core narrowing theorems & non-vacuity witnesses -/

/-- Adding a child scope policy can never add a capability not already permitted:
    any capability in `effectiveGrant ceiling (scopeChain ++ [child]) bindings` is also in
    `effectiveGrant ceiling scopeChain bindings`. -/
theorem child_never_widens_parent (ceiling : GrantSet) (scopeChain : List GrantSet)
    (child bindings : GrantSet) (c : Capability)
    (h : c ∈ effectiveGrant ceiling (scopeChain ++ [child]) bindings) :
    c ∈ effectiveGrant ceiling scopeChain bindings := by
  rw [mem_effectiveGrant] at h ⊢
  rcases h with ⟨hceil, hchain, hbind⟩
  exact ⟨hceil, fun s hs => hchain s (List.mem_append_left [child] hs), hbind⟩

/-- Non-vacuity witness for `child_never_widens_parent`:
    a child scope can narrow `"write"` out while retaining `"read"`, and cannot introduce `"exec"`. -/
theorem witness_child_never_widens_parent :
    let capRead : Capability := ⟨"read"⟩
    let capWrite : Capability := ⟨"write"⟩
    let capExec : Capability := ⟨"exec"⟩
    let ceiling : GrantSet := [capRead, capWrite]
    let parent : GrantSet := [capRead, capWrite]
    let child : GrantSet := [capRead, capExec]
    let bindings : GrantSet := [capRead, capWrite, capExec]
    capRead ∈ effectiveGrant ceiling ([parent] ++ [child]) bindings ∧
    capRead ∈ effectiveGrant ceiling [parent] bindings ∧
    capWrite ∉ effectiveGrant ceiling ([parent] ++ [child]) bindings ∧
    capExec ∉ effectiveGrant ceiling ([parent] ++ [child]) bindings := by
  decide

/-- Every capability in `effectiveGrant ceiling scopeChain bindings` is in `ceiling`. -/
theorem grant_subset_ceiling (ceiling : GrantSet) (scopeChain : List GrantSet)
    (bindings : GrantSet) (c : Capability)
    (h : c ∈ effectiveGrant ceiling scopeChain bindings) :
    c ∈ ceiling :=
  (mem_effectiveGrant.mp h).1

/-- Non-vacuity witness for `grant_subset_ceiling`:
    `"read"` is in the effective grant and in `ceiling`; `"admin"` (absent from `ceiling`) is excluded. -/
theorem witness_grant_subset_ceiling :
    let capRead : Capability := ⟨"read"⟩
    let capAdmin : Capability := ⟨"admin"⟩
    let ceiling : GrantSet := [capRead]
    let scopeChain : List GrantSet := [[capRead, capAdmin]]
    let bindings : GrantSet := [capRead, capAdmin]
    capRead ∈ effectiveGrant ceiling scopeChain bindings ∧
    capRead ∈ ceiling ∧
    capAdmin ∉ effectiveGrant ceiling scopeChain bindings := by
  decide

/-- Every capability in `effectiveGrant ceiling scopeChain bindings` is in `bindings`. -/
theorem grant_subset_bindings (ceiling : GrantSet) (scopeChain : List GrantSet)
    (bindings : GrantSet) (c : Capability)
    (h : c ∈ effectiveGrant ceiling scopeChain bindings) :
    c ∈ bindings :=
  (mem_effectiveGrant.mp h).2.2

/-- Non-vacuity witness for `grant_subset_bindings`:
    `"read"` is in the effective grant and in `bindings`; `"write"` (absent from `bindings`) is excluded. -/
theorem witness_grant_subset_bindings :
    let capRead : Capability := ⟨"read"⟩
    let capWrite : Capability := ⟨"write"⟩
    let ceiling : GrantSet := [capRead, capWrite]
    let scopeChain : List GrantSet := [[capRead, capWrite]]
    let bindings : GrantSet := [capRead]
    capRead ∈ effectiveGrant ceiling scopeChain bindings ∧
    capRead ∈ bindings ∧
    capWrite ∉ effectiveGrant ceiling scopeChain bindings := by
  decide

end LungSpec.GrantNarrowing

end
