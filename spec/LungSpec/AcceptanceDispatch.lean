module

/-! Independent task acceptance §§1, 2, 4. Dispatch resolves a trusted project
floor and the current task binding before handing a worktree to a worker. The
only ordinary-publication route is explicit exemption. Missing bindings under a
required floor cannot be turned into exemptions by a task. The command of a
coordinator is never a field in the task, prompt or host lander override. -/
@[expose] public section
namespace LungSpec.AcceptanceDispatch

inductive Policy | unknown | exempt | required deriving DecidableEq
inductive Route | hold | ordinary | independent deriving DecidableEq

/-- Missing task records fail closed even under an exempt project floor. -/
def route (floor : Policy) (item : Option Policy) (provisioned : Bool) : Route :=
  match floor, item with
  | .unknown, _ | _, some .unknown => .hold
  | .exempt, none => .hold
  | .exempt, some .exempt => .ordinary
  | _, some .required => if provisioned then .independent else .hold
  | .required, _ => .hold

/-- No ordinary lander for a required task, even under a permissive project. -/
theorem required_no_ordinary (p : Policy) (ready : Bool) :
    route p (some .required) ready ≠ .ordinary := by cases p <;> cases ready <;> decide

/-- A missing packet or runner is a dispatch hold, not a validation waiver. -/
theorem unavailable_holds (p : Policy) : route p (some .required) false = .hold := by
  cases p <;> decide

/-- A missing or downgraded binding cannot relax the project floor. -/
theorem floor_preserved (i : Option Policy) (ready : Bool) :
    route .required i ready ≠ .ordinary := by
  cases i with
  | none => cases ready <;> decide
  | some v => cases v <;> cases ready <;> decide

example : route .required (some .required) true = .independent := rfl
example : route .exempt (some .required) true = .independent := rfl
example : route .required (some .exempt) true = .hold := rfl
example : route .unknown none true = .hold := rfl
example : route .exempt none true = .hold := rfl
example : route .exempt (some .exempt) true = .ordinary := rfl
end LungSpec.AcceptanceDispatch
end
