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
/-- The worker receives no packet or issuer data. Return *all* matches so an
ambiguous slug/UUID cannot pick an exemption. Query variables are bound by psql. -/
def workerQuery : String :=
  "select project_requirement || ':' || task_requirement from lung.acceptance_dispatch " ++
  "where project = :'project' and (item_id::text = :'item' or item_slug = :'item');"

/-- The two enum columns are the complete result grammar. No row, multiple rows,
unknown enum, failed connection and empty response all hold. -/
def workerRoute (rows : Option String) (provisioned : Bool) : Route :=
  match rows with
  | some "exempt:exempt" => route .exempt (some .exempt) provisioned
  | some "exempt:required" => route .exempt (some .required) provisioned
  | some "required:exempt" => route .required (some .exempt) provisioned
  | some "required:required" => route .required (some .required) provisioned
  | _ => .hold

theorem ordinary_explicit (rows : Option String) (ready : Bool) :
    workerRoute rows ready = .ordinary ↔ rows = some "exempt:exempt" := by
  unfold workerRoute
  split <;> simp_all [route] <;> cases ready <;> simp_all

example : workerRoute (some "exempt:exempt\nrequired:required") true = .hold := rfl
example : workerRoute none true = .hold := rfl
example : workerRoute (some "required:required") false = .hold := rfl
/-- §2: the supervisor supplies an absolute coordinator executable, not a command
from a claim, a worktree, or a project hook. This port implements the supervised
worker ABI. It must authenticate the claim and check the binding again before
launching a sandbox, and is responsible for the final report. -/
inductive Launch where
  | hold
  | ordinary
  | coordinator (executable : String)
  deriving DecidableEq

def launch (rows : Option String) (coordinator : Option String) : Launch :=
  match workerRoute rows coordinator.isSome with
  | .hold => .hold
  | .ordinary => .ordinary
  | .independent => match coordinator with
    | some path => if path.toList.head? = some '/' then .coordinator path else .hold
    | none => .hold

/-- Even a provisioned coordinator never makes a missing binding exempt. -/
theorem launch_ordinary (rows coordinator : Option String) :
    launch rows coordinator = .ordinary ↔ rows = some "exempt:exempt" := by
  rw [← ordinary_explicit rows coordinator.isSome]
  unfold launch
  cases workerRoute rows coordinator.isSome <;> simp
  cases coordinator <;> simp
  split <;> simp

example : launch (some "required:required") (some "/trusted/runner") = .coordinator "/trusted/runner" := by decide
example : launch (some "exempt:required") (some "./candidate") = .hold := by decide
example : launch (some "required:required") none = .hold := rfl
example : launch none (some "/trusted/runner") = .hold := rfl
end LungSpec.AcceptanceDispatch
end
