import LungSpec.Media
import LungSpec.ProjectInitAssessment
import LungSpec.ReviewLaunch
import LungSpec.QueueConn

/-! Product practice, references/database-publication.md, “Publish only with
explicit write authority”. A trusted operator reviews the preview and supplies
that exact plan. Neither Git coordinates nor an operator profile authenticate
approval. Check structure and references, not the truth of editorial claims. -/
namespace LungSpec.Mandate
open LeanJson.Compat

private def field (j : Json) (k : String) := j.getObjValD k
private def text (j : Json) (k : String) : String :=
  (j.getObjValAs? String k).toOption.getD ""
private def present (j : Json) (ks : List String) : Bool :=
  ks.all fun k => !(text j k).trimAscii.isEmpty
private def located (j : Json) (k : String := "line") : Bool :=
  ((j.getObjValAs? Nat k).toOption.getD 0) > 0
private def rows (j : Json) (k : String) :=
  ((field j k).getArr?.toOption.getD #[]).toList
private def pairs (j : Json) := (j.getObj?.toOption.map (·.toList)).getD []
private def unique (xs : List Json) : Bool :=
  let ids := xs.map (text · "id")
  !ids.isEmpty && decide ids.Nodup && ids.all (fun s => !s.isEmpty && s == s.trimAscii.toString)

private def story (s : Json) : Bool :=
  present s ["story", "done_when", "evidence"] && located s && located s "verdict_line" &&
  (s.getObjValAs? String "qualification").isOk &&
  ["Satisfied","Partial","Missing","Unverified","Deferred"].contains (text s "verdict")

private def epic (history : Json) (ids : List String) (e : Json) : Bool :=
  let refs := rows e "results"
  let links := rows e "history"
  present e ["title"] && located e && (e.getObjValAs? String "scope").isOk &&
  (field e "results").getArr?.isOk && decide (refs.map Json.compress).Nodup &&
  refs.all (fun r => ids.any fun i => r == .str i) &&
  (field e "history").getArr?.isOk && decide (links.map (text · "initiative_id")).Nodup &&
  links.all (fun h => present h ["initiative_id", "slug"] &&
    field history (text h "initiative_id") == field h "slug") &&
  !(rows e "stories").isEmpty && (rows e "stories").all story

/-- Complete coverage of the active goal set, with project-local initiative
links. Cross-cutting epics may have no direct KR (e.g. engineering constraints). -/
def valid (state card : Json) : Bool :=
  let goals := pairs (field card "goals")
  let results := goals.flatMap fun g => rows g.2 "results"
  let epics := goals.flatMap fun g => rows g.2 "epics"
  unique results && unique epics && unique (epics.flatMap (rows · "stories")) &&
  goals.length == (pairs (field state "goals")).length &&
  goals.all fun (id, g) =>
    let live := field (field state "goals") id
    let rs := rows g "results"
    let es := rows g "epics"
    present g ["slug", "title", "objective"] && located g &&
    field live "slug" == field g "slug" && field live "title" == field g "title" &&
    !rs.isEmpty && !es.isEmpty &&
    rs.all (fun r => present r ["label", "target", "kpi", "baseline"] && located r &&
      es.any fun e => (rows e "results").contains (field r "id")) &&
    es.all (epic (field state "initiatives") (rs.map (text · "id"))) &&
    es.all fun e => (rows e "stories").all (StoryAssessment.acceptsAt (text state "project_id") id e)

/-- Git reads the three coordinates in order in the operator's checkout. -/
def bound (project git : String) (state card : Json) : Bool :=
  let pins := ["revision", "mission_blob", "stories_blob"].map (text card ·)
  present state ["project_id", "mission"] && text state "project_id" == project &&
    pins.all ReviewLaunch.oid && git == String.intercalate "\n" pins ++ "\n"

/-- Only the exact reviewed predecessor may advance. A separate read
checks the postcondition; a failed transport is never permission to retry. -/
def allowed (auth : QueueConn.Authority) (expected actual : Json) (source shape : Bool) : Bool :=
  auth == .operatorProfile && expected == actual && source && shape

theorem allowed_iff (a : QueueConn.Authority) (x y : Json) (s v : Bool) :
    allowed a x y s v = true ↔ a = .operatorProfile ∧ x = y ∧ s = true ∧ v = true := by
  cases a <;> simp [allowed, and_assoc]

#guard allowed .operatorProfile (.str "before") (.str "before") true true
#guard !allowed .operatorProfile (.str "before") (.str "moved") true true
#guard !allowed .enrolledWorker .null .null true true

/-- Carry the full JSON on stdin, not in argv. PostgreSQL 16 rejects duplicate
keys before normalization. The ASCII base64 alphabet contains no SQL quotes. -/
private def payload (s : String) :=
  "convert_from(decode('" ++ Media.encodeBase64 s.toUTF8 ++ "','base64'),'UTF8')"

/-- Only the mission, current mandate and project-local bindings are exposed.
Publish rechecks the same snapshot under a serializable scope lock. -/
def snapshot :=
  "select jsonb_build_object('project_id',p.project_id,'mission',p.problem_statement,\n" ++
  "'goals',(select jsonb_object_agg(g.goal_id,jsonb_build_object('slug',g.slug,'title',g.title)) from lung.goals g where g.project_id=p.project_id and g.horizon<>'archived' and g.slug<>'unassigned'),\n" ++
  "'initiatives',(select jsonb_object_agg(i.initiative_id,i.slug) from lung.initiatives i where i.project_id=p.project_id),\n" ++
  "'generation',coalesce(jsonb_array_length(s.metadata->'mandate_history'),0),'mandate',s.metadata->'mandate') from lung.projects p join lung.scopes s on s.project_id=p.project_id and s.scope_id=p.project_id\n" ++
  "where p.project_id=:'pid'::uuid and p.status='active' and s.kind='project' and s.status='active' and s.metadata->>'problem_statement'=p.problem_statement"

def readSql (raw : String) :=
  "select jsonb_build_object('state',(" ++ snapshot ++ "),'input',case when doc is json object with unique keys then doc::jsonb end) from (select " ++ payload raw ++ " doc) input;"

def publishSql (expected card : Json) :=
  "begin isolation level serializable;\n" ++
  "update lung.scopes set metadata=jsonb_set(case when coalesce(jsonb_typeof(metadata->'mandate'),'null')='null' then metadata else jsonb_set(metadata,'{mandate_history}',coalesce(metadata->'mandate_history','[]'::jsonb) || jsonb_build_array(metadata->'mandate')) end,'{mandate}'," ++ payload card.compress ++ "::jsonb),updated_at=now()\n" ++
  "where scope_id=:'pid'::uuid and project_id=scope_id and pg_has_role(current_user,(select relowner from pg_catalog.pg_class where oid='lung.scopes'::regclass),'USAGE') and (" ++ snapshot ++ ")=" ++ payload expected.compress ++ "::jsonb returning true;\ncommit;"

inductive Mode where
  | preview | publish | verify
  deriving DecidableEq, Repr

/-- Only publish can request a mutation, and not on replay of an applied plan. -/
def write? (mode : Mode) (auth : QueueConn.Authority) (expected actual card : Json)
    (project git : String) : Option String :=
  if mode == .publish && field actual "mandate" != card &&
      allowed auth expected actual (bound project git actual card) (valid actual card) then
    some (publishSql expected card)
  else none

theorem write_iff (m : Mode) (a : QueueConn.Authority) (x y c : Json) (p g : String) :
    (write? m a x y c p g).isSome = true ↔ m = .publish ∧ field y "mandate" ≠ c ∧
      a = .operatorProfile ∧ x = y ∧ bound p g y c = true ∧ valid y c = true := by
  simp [write?, allowed_iff, and_assoc]

/-- Joint witness for write_iff: a fresh, complete, unmeasured objective. -/
private def initial := Json.mkObj [("project_id",.str "p"),("mission",.str "m"),
  ("goals",Json.mkObj [("g",Json.mkObj [("slug",.str "O"),("title",.str "T")])])]
private def pin := "0123456789012345678901234567890123456789"
private def witness := Json.parse ("{\"revision\":\"" ++ pin ++ "\",\"mission_blob\":\"" ++ pin ++
  "\",\"stories_blob\":\"" ++ pin ++ r#"","goals":{"g":{"slug":"O","title":"T","line":1,"objective":"o",
  "results":[{"id":"r","line":2,"label":"l","target":"t","baseline":"unknown","kpi":"k"}],
  "epics":[{"id":"e","line":3,"title":"t","scope":"","history":[],"results":["r"],
  "stories":[{"id":"s","line":4,"verdict_line":4,"story":"s","done_when":"d","verdict":"Unverified",
  "evidence":"not exercised","qualification":""}]}]}}}"#)
#guard (write? .publish .operatorProfile initial initial (witness.toOption.getD .null) "p"
  (pin ++ "\n" ++ pin ++ "\n" ++ pin ++ "\n")).isSome

/-- PG supplies a typed normalized document or null on malformed/ambiguous
input. The complete prior binding accompanies the candidate in the preview. -/
def run (mode : Mode) (auth : QueueConn.Authority) (project git raw : String)
    (query : String → IO (Except String String)) : IO (Except String Json) := do
  if auth != .operatorProfile then return .error "operator profile required"
  let .ok response ← query (readSql raw) | return .error "cannot read project or input"
  let .ok doc := Json.parse response | return .error "invalid store response"
  let state := field doc "state"
  let input := field doc "input"
  let card := if mode == .preview then input else field input "candidate"
  let prior := field input "expected"
  unless bound project git state card do return .error "project, mission or Git binding mismatch"
  unless valid state card do return .error "invalid scorecard or project references"
  if mode == .preview then return .ok (Json.mkObj [("expected",state),("candidate",card)])
  let .obj binding := prior | return .error "missing predecessor"
  unless (prior.getObjVal? "mandate").isOk && input == Json.mkObj [("expected",prior),("candidate",card)] do
    return .error "invalid preview envelope"
  let .ok generation := prior.getObjValAs? Nat "generation" | return .error "missing generation"
  let advance := field prior "mandate" != .null && field prior "mandate" != card
  let wanted := Json.obj ((binding.insert "mandate" card).insert "generation"
    (toJson (if advance then generation + 1 else generation)))
  let receipt := Json.mkObj [("verified",toJson true),("project_id",.str project),
    ("revision",field card "revision")]
  if state == wanted then return .ok receipt
  let some sql := write? mode auth prior state card project git
    | return .error "not current or stale preview"
  let .ok "t" ← query sql | return .error "publication unconfirmed; verify before retry"
  let .ok readback ← query (readSql "{}") | return .error "readback unavailable; verify before retry"
  let .ok next := Json.parse readback | return .error "malformed readback; verify before retry"
  if field next "state" != wanted then return .error "readback mismatch; reconcile before retry"
  return .ok receipt

end LungSpec.Mandate
