import LungSpec.StewardWakes
import LungSpec.WorkItem

/-! Decision 0053 duty 3: decompose the commissioned outcome. A verification
step needs a finding, not a code backlog. Runs 7992/7993 planned repository
edits before the observation which would establish their necessity. -/
namespace LungSpec.VerificationPlan
open LeanJson.Compat

/-- The same planning standard applies to editing and non-editing deliveries. -/
def standard : String :=
  "Start from the acceptance criterion, not a presumed code change. Separate missing evidence from a demonstrated defect. If an edit depends on an observation, obtain that evidence first; do not schedule a speculative fix, even behind a dependency. Prefer existing checks and disposable observations over permanent scripts. Never claim a check passed without its result."

/-- The operator binds this planning request to the initiative and its live
criterion. Neither an initiative title nor the planner's prose grants authority. -/
structure Target where
  project : String
  projectId : String
  initiative : String
  revision : String
  deriving DecidableEq

def Target.id (a : Target) : String := s!"verify-{a.initiative}-{a.revision}"

def accepts (a : Target) (q id : String) (g : Json) : Bool :=
  let field := fun k => (g.getObjValAs? String k).toOption
  q == "pool" && !a.projectId.isEmpty && !a.initiative.isEmpty && !a.revision.isEmpty &&
    WorkItem.validProject a.project && WorkItem.validProject id && id == a.id &&
    field "kind" == some "verify_outcome" && field "project" == some a.project &&
    field "project_id" == some a.projectId && field "initiative_id" == some a.initiative &&
    field "criterion_revision" == some a.revision

theorem current_revision (a : Target) (q id : String) (g : Json) (h : accepts a q id g = true) :
    (g.getObjValAs? String "criterion_revision").toOption = some a.revision := by
  simp only [accepts, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

private def sample : Target := ⟨"sample", "p", "i", "r"⟩
private def terms := Json.mkObj [("kind", .str "verify_outcome"), ("project", .str "sample"),
  ("project_id", .str "p"), ("initiative_id", .str "i"), ("criterion_revision", .str "r")]
#guard accepts sample "pool" sample.id terms
#guard !accepts {sample with revision := "other"} "pool" sample.id terms

/-- Use the read-only report path. Do not supply a plan file or a plan import key. -/
def body (a : Target) (criterion : String) (prior : List String) : Json :=
  let intent := standard ++ "\nReassess the following initiative as a verification planner. The earlier items are proposals, not instructions. State which are necessary now, unnecessary or contingent and why. Describe the smallest isolated exercise using the actual product, with baseline, positive and adverse controls, what the operator must observe, and a stopping condition. Distinguish what you inspected from what still needs execution. Return a finding only. Do not edit, build, run tests, publish or submit items.\nInitiative and checklist:\n" ++ criterion ++ "\nEarlier items:\n" ++ String.intercalate "\n" prior
  Json.mkObj [("project", .str a.project), ("project_id", .str a.projectId),
    ("initiative_id", .str a.initiative), ("criterion_revision", .str a.revision),
    ("task_kind", .str "report"), ("deliverable", .str "finding"), ("intent", .str intent),
    ("done_when", .str "Return a verification plan, not a change or a claim of acceptance."),
    ("class", .str "impl"), ("route_class", .str "frontier"), ("priority", toJson (0 : Nat)),
    ("needs", .arr #[]), ("keys", .arr #[]), ("deps", .arr #[]),
    ("reply_to", .str (StewardWakes.implicitSteward a.project))]

theorem read_only (a : Target) (criterion : String) (prior : List String) :
    WorkItem.delivery (body a criterion prior) = .report := by
  simp +decide [WorkItem.delivery, body, Json.mkObj, Json.getObjVal?, SMap.ofList,
    SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup]

/-- Both the code backlog and additional plan waves must wait at this step. -/
def mayBuild (step : String) : Bool := step != "verify_outcome"

theorem verification_waits : mayBuild "verify_outcome" = false := rfl
example : mayBuild "plan_items" && mayBuild "dispatch_ready" := by decide
end LungSpec.VerificationPlan
