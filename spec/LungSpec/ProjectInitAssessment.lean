import LungSpec.ReviewLaunch

/-! Product practice, references/acceptance-evidence.md: “Independent validation”
and “Observation”. The publisher attests identities and observations. Distinct
canonical identifiers rule out literal self-review, not aliases or shared error
sources. This is a record of testimony, never a grant or a verdict generator. -/
namespace LungSpec.StoryAssessment
open LeanJson.Compat

private def text (j : Json) (k : String) := (j.getObjValAs? String k).toOption.getD ""

/-- Copying an assessment onto a different project, story, criterion, evidence,
qualification or verdict is not a reassessment. The assessed product pin may
precede the commit that publishes the account. -/
def matchesStory (pid : String) (s a : Json) : Bool :=
  !pid.trimAscii.isEmpty && (ReviewLaunch.text s "id").isSome &&
  text a "project_id" == pid && text a "story_id" == text s "id" &&
  ["story", "done_when", "evidence", "qualification", "verdict"].all fun k =>
    (s.getObjValAs? String k).isOk && a.getObjValD k == s.getObjValD k

def supported (a : Json) : Bool :=
  ["producer", "assessor", "assessed_at", "evidence_ref", "observation", "control",
    "independence_basis"].all (fun k => (ReviewLaunch.text a k).isSome) &&
  text a "producer" != text a "assessor" && ReviewLaunch.oid (text a "product_revision") &&
  ["passed", "failed", "unknown"].contains (text a "result") &&
  (text a "verdict" != "Satisfied" || text a "result" == "passed")

/-- Unattributed legacy stories remain readable. Explicit null or malformed
records do not silently become legacy stories. -/
def accepts (pid : String) (s : Json) : Bool :=
  match s.getObjVal? "assessment" with
  | .error _ => true
  | .ok a => matchesStory pid s a && supported a

/-- A review of an isolated journey cannot follow a change in epic scope. -/
def acceptsAt (pid goal : String) (epic s : Json) : Bool :=
  accepts pid s && match s.getObjVal? "assessment" with
  | .error _ => true
  | .ok a => !goal.trimAscii.isEmpty && (ReviewLaunch.text epic "id").isSome &&
    text a "goal_id" == goal && a.getObjValD "epic_id" == epic.getObjValD "id" &&
    (epic.getObjValAs? String "scope").isOk && a.getObjValD "scope" == epic.getObjValD "scope"

theorem attached_iff (pid : String) (s a : Json) (h : s.getObjVal? "assessment" = .ok a) :
    accepts pid s = true ↔ matchesStory pid s a = true ∧ supported a = true := by
  simp [accepts,h]

theorem satisfied_requires_pass (a : Json) (h : supported a = true) (v : text a "verdict" = "Satisfied") :
    text a "producer" ≠ text a "assessor" ∧ text a "result" = "passed" := by
  simp [supported,v] at h
  grind

private def sample := (Json.parse r#"{"project_id":"p","story_id":"s","story":"Retry","done_when":"One charge",
  "evidence":"One receipt","qualification":"isolated","verdict":"Satisfied","producer":"a","assessor":"b",
  "assessed_at":"2027-01-01T00:00:00Z","evidence_ref":"receipt:1","observation":"One charge after retry",
  "control":"Lost response","independence_basis":"Separate observer at recipient","result":"passed",
  "product_revision":"0123456789012345678901234567890123456789"}"#).toOption.getD .null
private def linked := (sample.setObjVal! "id" (.str "s")).setObjVal! "assessment" sample
#guard (linked.getObjVal? "assessment").toOption == some sample && accepts "p" linked
#guard supported sample && text sample "verdict" == "Satisfied"
#guard !supported (sample.setObjVal! "assessor" (.str "a"))
#guard !supported (sample.setObjVal! "result" (.str "failed"))
#guard !supported (sample.setObjVal! "assessor" (.str " a "))
#guard !accepts "p" (linked.setObjVal! "assessment" .null)
#guard accepts "p" sample
#guard !accepts "p" (linked.setObjVal! "done_when" (.str "Changed"))

private def journey := Json.mkObj [("id",.str "e"),("scope",.str "test")]
private def scopedStory := linked.setObjVal! "assessment" (((sample.setObjVal! "goal_id" (.str "g")).setObjVal!
  "epic_id" (.str "e")).setObjVal! "scope" (.str "test"))
#guard acceptsAt "p" "g" journey scopedStory
#guard !acceptsAt "p" "other" journey scopedStory
#guard !acceptsAt "p" "g" (journey.setObjVal! "id" (.str "other")) scopedStory
#guard !acceptsAt "p" "g" (journey.setObjVal! "scope" (.str "live")) scopedStory

/-- One ordered snapshot, including gaps, per recorded publication. Never join
old assessments to current initiative IDs or infer dates from publication order. -/
def sql := r#"select jsonb_build_object('project_id',s.project_id,'current',s.metadata->'mandate',
 'history',coalesce(s.metadata->'mandate_history','[]'::jsonb))
 from lung.scopes s where s.project_id=:'pid'::uuid and s.scope_id=s.project_id
 and s.kind='project' and s.status='active'"#

private def entry (pid id : String) (generation : Nat) (card : Json) : Except String Json := do
  let pins := ["revision", "mission_blob", "stories_blob"]
  unless pins.all (fun k => ReviewLaunch.oid (text card k)) do throw "invalid history pins"
  let mut found := Json.null
  for (goal,g) in (← (← card.getObjVal? "goals").getObj?).toList do
    for e in (← (← g.getObjVal? "epics").getArr?) do
      for s in (← (← e.getObjVal? "stories").getArr?) do
        if (← s.getObjValAs? String "id") != id then continue
        if found != .null then throw "ambiguous story history"
        unless acceptsAt pid goal e s do throw "invalid assessment binding"
        let attribution := if (s.getObjVal? "assessment").isOk then "declared" else "unattributed"
        found := Json.mkObj [("goal_id",.str goal),("epic_id",e.getObjValD "id"),("scope",e.getObjValD "scope"),
          ("attribution",.str attribution),("story",s)]
  return Json.mkObj ([("generation",toJson generation),("record",found)] ++
    pins.map fun k => (k, card.getObjValD k))

def render (pid id raw : String) : Except String Json := do
  let doc ← Json.parse raw
  unless !pid.trimAscii.isEmpty && !id.trimAscii.isEmpty && text doc "project_id" == pid do throw "invalid project or story"
  let past ← (← doc.getObjVal? "history").getArr?
  let cards := past.push (← doc.getObjVal? "current")
  let entries ← cards.toList.zipIdx.mapM fun (c,n) => entry pid id n c
  unless entries.any (fun e => e.getObjValD "record" != .null) do throw "unknown story"
  return Json.mkObj [("project_id",.str pid),("story_id",.str id),("current_generation",toJson past.size),
    ("publications",.arr entries.toArray)]

end LungSpec.StoryAssessment
