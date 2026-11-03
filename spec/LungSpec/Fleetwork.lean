import LungSpec.Chief
import LungSpec.Roles
/-! # The shape of the fleet, as theorems (rung-fleet props 2, 3 and 5)

* the ladder's edges: a task moves only along declared edges, so a skipped transition is not a transition;
* the reporting line: who may commission whom is a table, and no chain of commissions is longer than the tree of depth three;
* `list` and `read` are observations: they change nothing and ask the world for nothing. -/
namespace LungSpec
open LungSpec

/-- The declared edges of the delegation ladder. -/
def Stage.edge : Stage → Stage → Bool
  | .spawned, .assigned => true
  | .assigned, .active | .assigned, .failed => true
  | .active, .held | .active, .stalled | .active, .done | .active, .failed => true
  | .held, .active | .held, .failed => true
  | .stalled, .active | .stalled, .failed => true
  | .done, .retired | .failed, .retired => true
  | _, _ => false

/-- **A skipped transition is not a transition.** Every step the ladder takes follows a declared edge: spawned to assigned to active, then
held, stalled, done or failed, and only done or failed to retired. -/
theorem step_allowed (t : Task) (ev : Ev) (t' : Task) (h : t.step ev = some t') : Stage.edge t.stage t'.stage = true := by
  cases ev <;> cases hs : t.stage <;> simp [Task.step, hs] at h <;> grind [Stage.edge]

/-- Who a role may commission: the tree of depth three (principal, chief, steward, crew). A crew member commissions no one. -/
def kidsOf : Role → List Role
  | .principal => [.chief]
  | .chief => [.steward]
  | .steward => [.crew]
  | .crew => []

theorem crew_has_no_kids : kidsOf .crew = [] := rfl

/-- **The command structure is flat below the steward**: no chain of commissions has four edges, so a crew member can never start crew. -/
theorem depth_three (r1 r2 r3 r4 r5 : Role) (h1 : r2 ∈ kidsOf r1) (h2 : r3 ∈ kidsOf r2) (h3 : r4 ∈ kidsOf r3) (h4 : r5 ∈ kidsOf r4) : False := by
  cases r1 <;> simp [kidsOf] at h1 <;> subst h1 <;> simp [kidsOf] at h2 <;> subst h2 <;> simp [kidsOf] at h3 <;> subst h3 <;> simp [kidsOf] at h4

/-- Only the principal's channel makes a chief, only a chief makes a steward, only a steward makes crew. -/
theorem commissioned_by (a b : Role) (h : b ∈ kidsOf a) : (a = .principal ∧ b = .chief) ∨ (a = .chief ∧ b = .steward) ∨ (a = .steward ∧ b = .crew) := by
  cases a <;> simp [kidsOf] at h <;> subst h <;> simp

namespace Steward
/-- **`list` and `read` never write.** -/
theorem verb_list_pure (s : State) : verb s .list = ⟨s, .listed, []⟩ := rfl

theorem verb_read_pure (s : State) (n : Nat) : (verb s (.read n)).state = s ∧ (verb s (.read n)).acts = [] := by
  simp only [verb]; split <;> simp
end Steward

namespace Chief
theorem verb_list_pure (s : State) : verb s .list = ⟨s, .listed, []⟩ := rfl

theorem verb_read_pure (s : State) (n : Nat) : (verb s (.read n)).state = s ∧ (verb s (.read n)).acts = [] := by
  simp only [verb]; split <;> simp
end Chief

namespace Chief
theorem find_of_mem (s : State) (hu : (s.items.map (·.issue)).Nodup) (it : Item) (hit : it ∈ s.items) :
    s.find it.issue = some it := by
  unfold State.find
  cases hf : s.items.find? (·.issue == it.issue) with
  | none =>
    have := List.find?_eq_none.mp hf it hit
    simp at this
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hid : x.issue = it.issue := by simpa using List.find?_some hf
    have := nodup_map_inj' (·.issue) s.items hu x hx it hit hid
    rw [this]
where
  nodup_map_inj' {α β : Type} (f : α → β) : ∀ (l : List α), (l.map f).Nodup → ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y := by
    intro l
    induction l with
    | nil => intro _ x hx; simp at hx
    | cons a l ih =>
      intro hnd x hx y hy hxy
      rw [List.map_cons, List.nodup_cons] at hnd
      simp only [List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd (by rw [hxy]; exact List.mem_map_of_mem hy) hnd.1
      · exact absurd (by rw [← hxy]; exact List.mem_map_of_mem hx) hnd.1
      · exact ih hnd.2 x hx y hy hxy

theorem mem_modify_other (s : State) (n : Nat) (f : Item → Item) (it : Item) (hit : it ∈ s.items) (hne : it.issue ≠ n) :
    it ∈ (s.modify n f).items := by
  simp only [State.modify, modifyBy_eq, List.mem_map]
  exact ⟨it, hit, by simp [hne]⟩

/-- **A hold leaves only by the principal's resolution.** No verb changes a held ask: the item stays as it is, `held` with its key (props 7.3 and
8.2: an obligation closes only by the event that answers it, here `resolve`). -/
theorem verb_keeps_held (s : State) (hu : (s.items.map (·.issue)).Nodup) (v : Verb) (it : Item) (hit : it ∈ s.items)
    (hh : it.task.stage = .held) : it ∈ (verb s v).state.items := by
  have hfind := find_of_mem s hu it hit
  -- a modifying branch targets an item found by its issue; if that issue were `it`'s, the item found would be `it`, which is held
  have other : ∀ n (f : Item → Item) (x : Item), s.find n = some x → x.task.stage ≠ .held → it ∈ (s.modify n f).items := by
    intro n f x hx hxs
    apply mem_modify_other s n f it hit
    intro hid
    rw [← hid, hfind] at hx
    cases hx
    exact hxs hh
  cases v with
  | take n l i d =>
    simp only [verb]
    repeat' split
    all_goals first | exact hit | simp [hit, snoc_eq]
  | startSteward n =>
    simp only [verb]
    cases hf : s.find n with
    | none => simp; exact hit
    | some x =>
      simp
      repeat' split
      all_goals first | exact hit | skip
      all_goals first
        | (simp only [State.start]; exact other n _ x hf (by intro hs; simp_all))
        | (simp only [State.start]; exact hit)
        | skip
  | steer n g =>
    simp only [verb]
    repeat' split
    all_goals exact hit
  | verify n =>
    simp only [verb]
    repeat' split
    all_goals first | exact hit | (simp only [State.start]; exact hit)
  | askPrincipal n q =>
    simp only [verb]
    cases hf : s.find n with
    | none => simp; exact hit
    | some x =>
      simp
      repeat' split
      all_goals first | exact hit | skip
      all_goals first
        | exact other n _ x hf (by intro hs; simp_all [Task.step])
        | skip
  | close n l =>
    simp only [verb]
    cases hf : s.find n with
    | none => simp; exact hit
    | some x =>
      simp
      repeat' split
      all_goals first | exact hit | skip
      all_goals first
        | exact other n _ x hf (by intro hs; simp_all [Task.step])
        | skip
  | list => exact hit
  | read n =>
    simp only [verb]
    split
    all_goals exact hit

/-- A finished member does not release a hold either: the ask stays `held` with its key (a steward's report is recorded, a validator cannot
complete a held ask). -/
theorem memberDone_keeps_hold (s : State) (ev : MemberEv) (it : Item) (hit : it ∈ s.items) (hh : it.task.stage = .held) :
    ∃ it' ∈ (memberDone s ev).items, it'.issue = it.issue ∧ it'.task.stage = .held ∧ it'.task.key = it.task.key := by
  have wit : ∀ (n : Nat) (f : Item → Item), (∀ x, (f x).issue = x.issue) → (∀ x, x.task.stage = .held → (f x).task = x.task) →
      ∃ it' ∈ (s.modify n f).items, it'.issue = it.issue ∧ it'.task.stage = .held ∧ it'.task.key = it.task.key := by
    intro n f hi ht
    by_cases hid : it.issue = n
    · refine ⟨f it, ?_, hi it, by rw [ht it hh]; exact hh, by rw [ht it hh]⟩
      simp only [State.modify, modifyBy_eq, List.mem_map]
      exact ⟨it, hit, by simp [hid]⟩
    · exact ⟨it, mem_modify_other s n f it hit hid, rfl, hh, rfl⟩
  cases ev with
  | stewardDone n died =>
    simp only [memberDone, State.finish]
    by_cases hd : died = true
    · simp only [hd, ite_true]; exact ⟨it, hit, rfl, hh, rfl⟩
    · simp only [hd, Bool.false_eq_true, ite_false]
      exact wit n _ (fun _ => rfl) (fun _ _ => rfl)
  | validatorDone n pass =>
    simp only [memberDone, State.finish]
    by_cases hp : pass = true
    · simp only [hp, ite_true]
      refine wit n _ (fun _ => rfl) ?_
      intro x hx
      simp [Task.step, hx]
    · simp only [hp, Bool.false_eq_true, ite_false]; exact ⟨it, hit, rfl, hh, rfl⟩

end Chief

end LungSpec
