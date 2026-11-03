import LungSpec.Actor
/-! # Mandate and subtree budget (docs/plan.md S5-20)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

A parent funds a child out of its own mandate. The ledger of grants is append-only and is the source of
the topology; spawning is *admission-checked*: the grant must fit what the parent has not yet given
away, the depth and the number of live agents are capped, and a child can be created once. So no
subtree can ever be granted more than its root's mandate. Locked specification.
-/
namespace LungSpec

/-- A grant: `parent` funds `child` with `amount` budget units. -/
structure Grant where
  parent : ActorId
  child  : ActorId
  amount : Nat

structure Fleet where
  mandate : ActorId → Nat      -- budget each actor may spend (its allotment)
  depth   : ActorId → Nat
  grants  : List Grant         -- the spawn ledger, append-only

/-- Total a parent has already given away. -/
def granted (g : List Grant) (p : ActorId) : Nat :=
  (g.filter fun x => x.parent = p).foldr (fun x n => x.amount + n) 0

/-- `c` appears nowhere in the ledger. -/
def fresh (g : List Grant) (c : ActorId) : Bool :=
  g.all fun x => x.parent != c && x.child != c

/-- The invariant: nobody has given away more than it was given. -/
def Fleet.Sound (f : Fleet) : Prop := ∀ p, granted f.grants p ≤ f.mandate p

/-- Admission-checked spawn. `none` is a typed refusal; it changes nothing. -/
def Fleet.spawn (f : Fleet) (maxDepth maxLive : Nat) (p c : ActorId) (amt : Nat) : Option Fleet :=
  if amt ≤ f.mandate p - granted f.grants p ∧ f.depth p + 1 ≤ maxDepth ∧
      f.grants.length < maxLive ∧ fresh f.grants c = true ∧ c ≠ p then
    some { mandate := fun q => if q = c then amt else f.mandate q
           depth := fun q => if q = c then f.depth p + 1 else f.depth q
           grants := f.grants ++ [⟨p, c, amt⟩] }
  else none

theorem foldr_amount (l : List Grant) (k : Nat) :
    l.foldr (fun x n => x.amount + n) k = l.foldr (fun x n => x.amount + n) 0 + k := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

theorem granted_append (g : List Grant) (x : Grant) (q : ActorId) :
    granted (g ++ [x]) q = granted g q + (if x.parent = q then x.amount else 0) := by
  unfold granted
  simp only [List.filter_append, List.filter_cons, List.filter_nil]
  by_cases h : x.parent = q
  · simp [h, List.foldr_append]
    rw [foldr_amount]
  · simp [h]

theorem fresh_granted (g : List Grant) (c : ActorId) (h : fresh g c = true) : granted g c = 0 := by
  unfold fresh at h
  unfold granted
  have : (g.filter fun x => x.parent = c) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := List.all_eq_true.mp h x hx
    simp at this
    simp [this.1]
  simp [this]

/-- **A subtree never exceeds its root's mandate**: spawning preserves the invariant. -/
theorem spawn_sound {f f' : Fleet} {md ml : Nat} {p c : ActorId} {amt : Nat}
    (hs : f.Sound) (h : f.spawn md ml p c amt = some f') : f'.Sound := by
  unfold Fleet.spawn at h
  split at h
  · rename_i hc
    obtain ⟨hamt, _, _, hf, hne⟩ := hc
    cases h
    intro q
    simp only [granted_append]
    by_cases hqp : p = q
    · subst hqp
      have := hs p
      have hne' : p ≠ c := fun e => hne e.symm
      simp [hne']
      omega
    · by_cases hqc : q = c
      · subst hqc
        have := fresh_granted _ _ hf
        simp [this, hqp]
      · simp [hqp, hqc]
        exact hs q
  · cases h

/-- A refused spawn changes nothing and leaves no trace (it returns `none`). -/
theorem spawn_refused {f : Fleet} {md ml : Nat} {p c : ActorId} {amt : Nat}
    (h : ¬(amt ≤ f.mandate p - granted f.grants p ∧ f.depth p + 1 ≤ md ∧
      f.grants.length < ml ∧ fresh f.grants c = true ∧ c ≠ p)) :
    f.spawn md ml p c amt = none := by
  simp [Fleet.spawn, h]

/-- The ledger is bounded by the live-agent cap. -/
theorem spawn_ledger_bounded {f f' : Fleet} {md ml : Nat} {p c : ActorId} {amt : Nat}
    (h : f.spawn md ml p c amt = some f') : f'.grants.length ≤ ml := by
  unfold Fleet.spawn at h
  split at h
  · rename_i hc; cases h; simp; omega
  · cases h

/-- Depth is capped. -/
theorem spawn_depth_bounded {f f' : Fleet} {md ml : Nat} {p c : ActorId} {amt : Nat}
    (h : f.spawn md ml p c amt = some f') : f'.depth c ≤ md := by
  unfold Fleet.spawn at h
  split at h
  · rename_i hc; cases h; simp; omega
  · cases h

/-- The ledger only grows. -/
theorem spawn_ledger_extends {f f' : Fleet} {md ml : Nat} {p c : ActorId} {amt : Nat}
    (h : f.spawn md ml p c amt = some f') : f.grants <+: f'.grants := by
  unfold Fleet.spawn at h
  split at h
  · cases h; exact List.prefix_append _ _
  · cases h

end LungSpec
