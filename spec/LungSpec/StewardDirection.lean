import LungSpec.StewardWakes
import LungSpec.WorkProfile
import LungSpec.WorkItem
import LungSpec.PoolRowsRead

/-! Decision 0053 duties 2 and 5: when there is no initiative to plan, ask
what is worth pursuing. A named assessment buys one finding, never authority
to activate its proposal. As for named implementation grants, the pool's
unique send key, not a read followed by a local counter, consumes the grant. -/
namespace LungSpec.StewardDirection
open LeanJson.Compat StewardWakes

/-- Only a live plan opportunity, with goals but no active initiative.
Use raw row presence: a malformed initiative is not an empty plan. -/
def eligible (effects : List StewardWakes.Effect) (goals active : List String) : Bool :=
  !goals.isEmpty && active.isEmpty && effects.any fun e => match e with
    | .stewardAction .plan => true
    | _ => false

theorem active_excluded (es : List StewardWakes.Effect) (goals : List String) (i : String) (rest : List String) :
    eligible es goals (i :: rest) = false := by simp [eligible]

example : eligible [.stewardAction .plan] ["goal"] [] = true := rfl
example : eligible [.shadowProposal .plan] ["goal"] [] = false := rfl
example : eligible [.stewardAction .quiet] ["goal"] [] = false := rfl

/-- A single operator-named grant. No implicit assessment under standing
terms. The project, identity and key must agree with the grant. -/
structure Mandate where
  id : String
  project : String
  projectId : String
  revision : String
  context : String

def mandate (funding : Json) (pid steward : String) : Option Mandate := do
  let .obj grants ← WorkProfile.assignments funding | none
  let [(id, grant)] := grants.toList | none
  let field := fun k => (grant.getObjValAs? String k).toOption
  guard (field "kind" == some "direction" && field "project_id" == some pid)
  let project ← field "project"
  let rev ← field "criterion_revision"
  let context ← field "context"
  guard (WorkItem.validProject project && poolOutcomeAddress project steward &&
    !pid.isEmpty && !rev.isEmpty && !context.trimAscii.isEmpty && WorkItem.validProject id &&
    id == s!"direction-{pid}-{rev}")
  return ⟨id, project, pid, rev, context⟩

def body (a : Mandate) (goals : List String) : Json :=
  let intent := "Assess the project's next worthwhile outcome, not an implementation plan. Read the cited project sources in the checkout. A scorecard is evidence at its recorded revision, not authority. Compare its mission_blob and stories_blob with the checkout's MISSION.md and USER_STORIES.md when supplied; report differences and use the current sources. Compare unmet objectives with recent evidence and existing commitments. Respect holds; do not repeat paused or blocked work. Recommend one outcome with its goal, source, rationale, observable done_when and required authority, or explain why to wait. Do not change state, publish or commission work.\nOperator context: " ++ a.context ++ "\nProject goals and initiative dispositions:\n" ++ String.intercalate "\n" goals
  Json.mkObj [("project", .str a.project), ("project_id", .str a.projectId),
    ("criterion_revision", .str a.revision), ("task_kind", .str "report"),
    ("deliverable", .str "finding"), ("intent", .str intent),
    ("done_when", .str "Return a justified proposal or reason to wait, without changes."),
    ("class", .str "impl"), ("priority", toJson (0 : Nat)), ("needs", .arr #[]), ("keys", .arr #[]), ("deps", .arr #[]),
    ("reply_to", .str (implicitSteward a.project))]

/-- Check the actual worker discriminator, not just the name of a grant. -/
theorem read_only (a : Mandate) (goals : List String) : WorkItem.delivery (body a goals) = .report := by
  simp +decide [WorkItem.delivery, body, Json.mkObj, Json.getObjVal?, SMap.ofList,
    SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup]

private def sample := Json.mkObj [("task_budget", Json.mkObj [("assignments", Json.mkObj
  [("direction-p-r", Json.mkObj [("kind", .str "direction"), ("project", .str "demo"),
    ("project_id", .str "p"), ("criterion_revision", .str "r"), ("context", .str "Brief"),
    ("allowance_usd", .str "0.40"), ("fuse_usd", .str "0.75")])])])]
#guard (mandate sample "p" "steward:demo").map (·.id) == some "direction-p-r"
example : (mandate sample "p" "steward:other").isSome = false := by decide +kernel
example : (mandate sample "q" "steward:demo").isSome = false := by decide +kernel

-- A missing scheduler field makes the whole shared snapshot unreadable.
-- Test the funded body plus the id inserted by lung.send with the dispatch decoder.
#guard (do
  let a ← mandate sample "p" "steward:demo"
  let j ← WorkProfile.fundedBody sample "pool" a.id none (body a ["goal"])
  let r ← (PoolRowsRead.bodyOf (j.setObjVal! "id" (.str a.id))).toOption
  return r.id == a.id && r.retries == 0 && WorkItem.delivery j == .report) == some true
end LungSpec.StewardDirection
