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
theorem verb_list_pure (s : State) : verb s .list = (s, .listed, []) := rfl

theorem verb_read_pure (s : State) (n : Nat) : (verb s (.read n)).1 = s ∧ (verb s (.read n)).2.2 = [] := by
  simp only [verb]; split <;> simp
end Steward

namespace Chief
theorem verb_list_pure (s : State) : verb s .list = (s, .listed, []) := rfl

theorem verb_read_pure (s : State) (n : Nat) : (verb s (.read n)).1 = s ∧ (verb s (.read n)).2.2 = [] := by
  simp only [verb]; split <;> simp
end Chief

end LungSpec
