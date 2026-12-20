module

/-! Independent task acceptance §§1–2. Only an explicit owner exemption can
skip assessment. Missing, ambiguous or unavailable policy blocks dispatch. -/
@[expose] public section
namespace LungSpec.AcceptanceDispatch

inductive Route | hold | ordinary | independent deriving DecidableEq

/-- Return every match. Ambiguous UUID/slug results are not an exemption.
    An exempt project without a task-specific binding uses its project-level exemption. -/
def workerQuery : String :=
  "select project_requirement || ':' || task_requirement from lung.acceptance_dispatch " ++
  "where project = :'project' and (item_id::text = :'item' or item_slug = :'item') " ++
  "union all " ++
  "select project_requirement || ':exempt' from lung.acceptance_dispatch " ++
  "where project = :'project' and item_id is null and item_slug is null and project_requirement = 'exempt' " ++
  "and not exists (select 1 from lung.acceptance_dispatch where project = :'project' and (item_id::text = :'item' or item_slug = :'item'));"

/-- Two typed enum columns. Required work with no gate holds before checkout. -/
def workerRoute (rows : Option String) (ready : Bool) : Route :=
  match rows with
  | some "exempt:exempt" => .ordinary
  | some "required:required" | some "exempt:required" => if ready then .independent else .hold
  | _ => .hold

theorem ordinary_explicit (rows : Option String) (ready : Bool) :
    workerRoute rows ready = .ordinary ↔ rows = some "exempt:exempt" := by
  cases ready <;> unfold workerRoute <;> split <;> simp_all

theorem required_no_ordinary (ready : Bool) :
    workerRoute (some "exempt:required") ready ≠ .ordinary ∧
    workerRoute (some "required:required") ready ≠ .ordinary := by cases ready <;> decide

example : workerRoute (some "exempt:exempt") false = .ordinary := rfl
example : workerRoute (some "required:required") true = .independent := rfl
example : workerRoute (some "exempt:required") false = .hold := rfl
example : workerRoute (some "required:exempt") true = .hold := rfl
example : workerRoute (some "exempt:exempt\nrequired:required") true = .hold := rfl
example : workerRoute none true = .hold := rfl
end LungSpec.AcceptanceDispatch
end
