module
public import LungSpec.PlanState
public import LeanJson.Compat
public import LeanJson.Parse
public import VbmLlm.Wire

/-! Decision 0053, duties 2–4. A recommendation is not authority. The operator
binds two distinct archived report deliveries to an existing project, goal,
story and observed checkout. This prepares one verification initiative for
planning only. It neither authenticates receipts nor grants execution: the
operator rechecks them in the transaction that registers the initiative. -/
namespace LungSpec.ReviewedPlan
open LeanJson (Value)
open LeanJson.Compat (Json)
@[expose] public section

structure Binding where
  project : String
  revision : String
  goal : String
  story : String
  deriving DecidableEq

structure Evidence where
  expected : Binding
  proposed : Binding
  reviewed : Binding
  proposalId : Nat
  reviewId : Nat
  cited : Nat
  decision : String
  deriving DecidableEq

/-- Both findings concern the selected target; the review names the exact
proposal. The decision is a closed value, not a search for words in a report. -/
def permits (e : Evidence) : Bool := decide (e.expected = e.proposed ∧ e.expected = e.reviewed ∧
    0 < e.proposalId ∧ e.proposalId < e.reviewId ∧ e.cited = e.proposalId ∧ e.decision = "approve")

theorem permits_iff (e : Evidence) : permits e = true ↔
    e.expected = e.proposed ∧ e.expected = e.reviewed ∧ 0 < e.proposalId ∧
    e.proposalId < e.reviewId ∧ e.cited = e.proposalId ∧ e.decision = "approve" := by simp [permits]

private def target : Binding := ⟨"p", "r", "g", "s"⟩
private def pair : Evidence := ⟨target, target, target, 1, 2, 1, "approve"⟩
example : permits pair = true ∧ permits {pair with decision := "reject"} = false ∧
    permits {pair with reviewed := {target with project := "other"}} = false ∧
    permits {pair with expected := {target with revision := "new"}} = false ∧
    permits {pair with cited := 3} = false := by decide

/-- A named planning grant must not make its newly authored items runnable.
Keep ordinary selection unchanged when the project has no named assignment
map. This is only a prefilter: fundedBody still verifies the full binding. -/
def listed (grants : Option Json) (id : String) : Bool :=
  grants.all fun g => (g.getObjVal? id).isOk

theorem unlisted_waits (g : Json) (id : String) (h : (g.getObjVal? id).isOk = false) :
    listed (some g) id = false := h

example : listed (some (Json.mkObj [])) "edit" = false ∧ listed none "edit" = true ∧
    listed (some (Json.mkObj [("edit", .null)])) "edit" = true := by decide +kernel

end

/-- Require every field exactly once, before any last-binding lookup. -/
private def exactObject (raw : String) (keys : List String) : Option Value := do
  let .obj fs ← (LeanJson.parseFast raw.toUTF8).toOption | none
  let names := fs.map Prod.fst
  guard (names.length == keys.length && keys.all names.contains)
  return .obj fs

private def text (v : Value) (k : String) : Option String := do
  let s ← VbmLlm.str? (VbmLlm.get v k)
  guard (!s.trimAscii.isEmpty)
  return s

private def binding (v : Value) : Option Binding := do
  return ⟨← text v "project", ← text v "revision", ← text v "goal", ← text v "story"⟩

/-- The same closed proposal grammar at review dispatch and plan preparation.
The contents are attributed testimony, never instructions to execute. -/
public def proposal (raw goal story : String) : Option Value := do
  let doc ← exactObject raw ["disposition", "goal", "story", "title", "rationale", "done_when", "scope"]
  guard (text doc "disposition" == some "propose" && text doc "scope" == some "isolated_verification" &&
    text doc "goal" == some goal && text doc "story" == some story)
  for k in ["title", "rationale", "done_when"] do
    discard (text doc k)
  return doc

/-- A receipt contains the operator's project and revision, plus the two
unmodified report strings and their independently recorded delivery bindings. -/
public def prepare (raw : String) : Option Json := do
  let names := ["project", "revision", "goal", "story"]
  let v ← exactObject raw (names ++ ["goal_id", "proposal", "review"])
  let expected ← binding v
  let gid ← text v "goal_id"
  let p ← exactObject (← text v "proposal") (names ++ ["id", "reply"])
  let r ← exactObject (← text v "review") (names ++ ["id", "reply"])
  let doc ← proposal (← text p "reply") expected.goal expected.story
  let check ← exactObject (← text r "reply") ["proposal_id", "decision", "reason"]
  let pid ← VbmLlm.nat? (VbmLlm.get p "id")
  let rid ← VbmLlm.nat? (VbmLlm.get r "id")
  let cited ← VbmLlm.nat? (VbmLlm.get check "proposal_id")
  guard (permits ⟨expected, ← binding p, ← binding r, pid, rid, cited, ← text check "decision"⟩)
  let _ ← text check "reason"
  let title ← text doc "title"
  let slug := s!"reviewed-{pid}"
  let goal : PlanState.Goal := ⟨gid,expected.project,expected.goal,"","",none,0,""⟩
  let ini : PlanState.Initiative := ⟨slug,expected.project,gid,slug,title,.proposed,.none,.none,"",none,[],0,1⟩
  let .ok next := PlanState.step ⟨[goal],[ini],[],[],[],[]⟩ (.activateInitiative slug .verifyOutcome) | none
  let [a] := next.initiatives | none
  guard (a.status == .active && a.nextStep == .verifyOutcome)
  return Json.mkObj [("next_step", .str "verify_outcome"), ("slug", .str a.slug), ("title", .str a.title), ("goal_id", .str a.goalId),
    ("project_id", .str a.projectId), ("story", .str expected.story), ("revision", .str expected.revision),
    ("summary", .str (← text doc "rationale")), ("done_when", .str (← text doc "done_when")),
    ("proposal_id", pid), ("review_id", rid)]
end LungSpec.ReviewedPlan
