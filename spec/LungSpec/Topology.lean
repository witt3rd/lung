module

/-! # Topology and the channel rule (docs/decisions/0001-direction.md)

Principal -> chief -> steward -> crew. Two actors may exchange messages iff one is the
other's parent or they share a parent. Channels are derived from the tree, never created
by an agent.
-/
@[expose] public section

namespace LungSpec

/-- Runtime-assigned actor identity (never read from agent text). -/
abbrev ActorId := Nat

inductive Role where
  | principal | chief | steward | crew
  deriving DecidableEq, Repr

/-- The role a parent must have. The principal is the root of trust and has none. -/
def Role.parentRole : Role → Option Role
  | .principal => none
  | .chief     => some .principal
  | .steward   => some .chief
  | .crew      => some .steward

/-- The runtime's view of who exists and who supervises whom. -/
structure Topology where
  role   : ActorId → Option Role
  parent : ActorId → Option ActorId

/-- A topology is well formed when parents have the role the child's role demands and the
principal is a root. -/
structure Topology.WellFormed (t : Topology) : Prop where
  parent_role : ∀ a p, t.parent a = some p →
    ∃ r, t.role a = some r ∧ t.role p = r.parentRole
  root : ∀ a, t.role a = some .principal → t.parent a = none

/-- The channel rule: parent/child or siblings (shared, existing parent). -/
def MayTalk (t : Topology) (a b : ActorId) : Prop :=
  a ≠ b ∧
  (t.parent a = some b ∨ t.parent b = some a ∨
   (t.parent a ≠ none ∧ t.parent a = t.parent b))

instance (t : Topology) (a b : ActorId) : Decidable (MayTalk t a b) := by
  unfold MayTalk; infer_instance

/-- Channels are symmetric. -/
theorem MayTalk.symm {t : Topology} {a b : ActorId} (h : MayTalk t a b) : MayTalk t b a := by
  obtain ⟨hne, h⟩ := h
  refine ⟨fun e => hne e.symm, ?_⟩
  rcases h with h | h | ⟨h1, h2⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨h2 ▸ h1, h2.symm⟩)

/-- Crew in different steward branches have no channel. -/
theorem crew_cross_branch_refused {t : Topology} (wf : t.WellFormed) {a b : ActorId}
    (ha : t.role a = some .crew) (hb : t.role b = some .crew)
    (hdiff : t.parent a ≠ t.parent b) : ¬ MayTalk t a b := by
  rintro ⟨_, h | h | ⟨_, h⟩⟩
  · obtain ⟨r, hr, hp⟩ := wf.parent_role a b h
    rw [ha] at hr; cases hr; rw [hb] at hp; cases hp
  · obtain ⟨r, hr, hp⟩ := wf.parent_role b a h
    rw [hb] at hr; cases hr; rw [ha] at hp; cases hp
  · exact hdiff h

/-- Crew never talk to a chief directly. -/
theorem crew_chief_refused {t : Topology} (wf : t.WellFormed) {a b : ActorId}
    (ha : t.role a = some .crew) (hb : t.role b = some .chief) : ¬ MayTalk t a b := by
  rintro ⟨_, h | h | ⟨hn, h⟩⟩
  · obtain ⟨r, hr, hp⟩ := wf.parent_role a b h
    rw [ha] at hr; cases hr; rw [hb] at hp; cases hp
  · obtain ⟨r, hr, hp⟩ := wf.parent_role b a h
    rw [hb] at hr; cases hr; rw [ha] at hp; cases hp
  · obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp hn
    obtain ⟨r, hr, hpr⟩ := wf.parent_role a p hp
    rw [ha] at hr; cases hr
    obtain ⟨r', hr', hpr'⟩ := wf.parent_role b p (h ▸ hp)
    rw [hb] at hr'; cases hr'
    rw [hpr] at hpr'; cases hpr'

/-- Sibling stewards under one chief may talk. -/
theorem steward_siblings_talk {t : Topology} {a b c : ActorId}
    (hne : a ≠ b) (ha : t.parent a = some c) (hb : t.parent b = some c) : MayTalk t a b :=
  ⟨hne, Or.inr (Or.inr ⟨by simp [ha], by rw [ha, hb]⟩)⟩

/-! ## The walking-skeleton topology
0 principal; 1 chief; 2, 3 stewards under 1; 4 crew under 2; 5 crew under 3. -/
def skeleton : Topology where
  role
    | 0 => some .principal | 1 => some .chief
    | 2 => some .steward   | 3 => some .steward
    | 4 => some .crew      | 5 => some .crew
    | _ => none
  parent
    | 1 => some 0 | 2 => some 1 | 3 => some 1
    | 4 => some 2 | 5 => some 3
    | _ => none

theorem skeleton_wf : skeleton.WellFormed := by
  constructor
  · intro a p h
    match a, p, h with
    | 1, 0, _ => exact ⟨.chief, rfl, rfl⟩
    | 2, 1, _ => exact ⟨.steward, rfl, rfl⟩
    | 3, 1, _ => exact ⟨.steward, rfl, rfl⟩
    | 4, 2, _ => exact ⟨.crew, rfl, rfl⟩
    | 5, 3, _ => exact ⟨.crew, rfl, rfl⟩
  · intro a h
    match a, h with
    | 0, _ => rfl
    | 1, h | 2, h | 3, h | 4, h | 5, h => cases h
    | n + 6, h => cases h

example : MayTalk skeleton 2 3 := by decide          -- sibling stewards
example : MayTalk skeleton 4 2 := by decide          -- crew <-> own steward
example : MayTalk skeleton 1 3 := by decide          -- chief <-> steward
example : ¬ MayTalk skeleton 4 5 := by decide        -- crew across steward branches
example : ¬ MayTalk skeleton 4 1 := by decide        -- crew <-> chief directly

end LungSpec

end
