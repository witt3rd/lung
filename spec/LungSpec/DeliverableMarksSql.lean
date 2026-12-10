module

public import LeanJson.Compat
public import LungSpec.DeliverableMarks

/-! # LungSpec.DeliverableMarksSql: SQL & JSON boundary contract for `public.lung_record_deliverable_mark` (I-24, migration 0046)

STATUS: unwired (branch by abstraction, decision 0081; `StewardRun` and `impl/Lung/Steward.lean` wire it in a follow-up change).

Pure, total SQL & JSON boundary specification for calling `public.lung_record_deliverable_mark`
(`pool/migrations/0046_deliverable_marks_and_triggers.json`) via parameterised `psql` (`-v` bindings,
never spliced into SQL):

1. **Typed call request (`RecordMarkCall`) & fail-closed validation (`buildRecordMarkCall`)**:
   - Reuses `LungSpec.DeliverableMarks` (`MarkActor`, `MarkRecorder`, `VerifierKind`, `MarkStatus`,
     `trimAsciiStr`, `normalizeCommitSha`).
   - Refuses `.model` actors (`SqlCallRefusal.forbiddenModel`), blank `initiativeId`
     (`SqlCallRefusal.emptyInitiativeId`), and blank `deliverableId`
     (`SqlCallRefusal.emptyDeliverableId`) — matching migration 0046's runtime/gate/owner-only
     check and `btrim(deliverable_id) <> ''` constraint.
2. **Parameterised SQL & `-v` bindings (`recordDeliverableMarkSql`, `recordDeliverableMarkVars`)**:
   - Emits `select public.lung_record_deliverable_mark(:'initiative_id'::uuid, :'deliverable_id', ...)::text`
     with exact named `-v` bindings (`initiative_id`, `deliverable_id`, `verifier_kind`,
     `verifier_ref`, `commit_sha`, `status`, `recorded_by`, `detail`).
   - `recordDeliverableMarkVars_keys` proves the exact 8-key binding contract and `recorded_by` is
     always an authorized `MarkRecorder.toWire` (`"runtime"`, `"gate"`, or `"owner"`, never `"model"`).
3. **JSON response decoder (`RecordMarkResult`, `decodeRecordMarkResult`)**:
   - Decodes the JSONB return value of `public.lung_record_deliverable_mark` (`ok`, `mark_id`,
     `initiative_id`, `deliverable_id`, `status`, `recorded_by`), failing closed on malformed JSON,
     `ok != true`, missing/empty identifiers, invalid `MarkStatus`, or unauthorized `recorded_by`
     (including `"model"`).

Generic: no host, project, person, or vendor is named; everything is data.
Every conditional theorem has a concrete non-vacuity `example` witness beside it. -/

@[expose] public section

namespace LungSpec.DeliverableMarksSql

open LeanJson.Compat
open LungSpec.DeliverableMarks

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Request, Validated Call & Refusals -/

/-- Caller-supplied inputs for `public.lung_record_deliverable_mark`. -/
structure RecordMarkInput where
  initiativeId : String
  deliverableId : String
  verifierKind : VerifierKind
  verifierRef : String := ""
  commitSha : Option String := none
  status : MarkStatus := .verified
  actor : MarkActor
  detail : String := ""
  deriving DecidableEq, Repr

/-- Validated, authorization-checked arguments for `public.lung_record_deliverable_mark`.
    `recordedBy` is guaranteed to be `.runtime`, `.gate`, or `.owner` (never `.model`). -/
structure RecordMarkCall where
  initiativeId : String
  deliverableId : String
  verifierKind : VerifierKind
  verifierRef : String
  commitSha : Option String
  status : MarkStatus
  recordedBy : MarkRecorder
  detail : String
  deriving DecidableEq, Repr

/-- Typed refusals when constructing a `RecordMarkCall` or decoding its SQL JSON result. -/
inductive SqlCallRefusal where
  | forbiddenModel
  | emptyInitiativeId
  | emptyDeliverableId
  | invalidJson (detail : String)
  | notOk
  | missingField (field : String)
  | invalidStatus (raw : String)
  | forbiddenRecordedBy (raw : String)
  deriving DecidableEq, Repr

/-- Human-readable refusal message. -/
def SqlCallRefusal.message : SqlCallRefusal → String
  | .forbiddenModel => "forbidden: only runtime, gate, or owner may stamp deliverable marks (never models)"
  | .emptyInitiativeId => "initiative_id must be non-empty"
  | .emptyDeliverableId => "deliverable_id must be non-empty"
  | .invalidJson d => s!"invalid JSON from lung_record_deliverable_mark: {d}"
  | .notOk => "lung_record_deliverable_mark returned ok = false"
  | .missingField f => s!"missing or empty field '{f}' in lung_record_deliverable_mark result"
  | .invalidStatus s => s!"invalid status '{s}' in lung_record_deliverable_mark result"
  | .forbiddenRecordedBy s => s!"forbidden recorded_by '{s}' in lung_record_deliverable_mark result"

/-- Fail-closed constructor for `RecordMarkCall`:
    1. Refuses `.model` with `.forbiddenModel`.
    2. Refuses blank `initiativeId` with `.emptyInitiativeId`.
    3. Refuses blank `deliverableId` with `.emptyDeliverableId`.
    4. Trims `initiativeId` / `deliverableId` and normalizes optional `commitSha`. -/
def buildRecordMarkCall (inp : RecordMarkInput) : Except SqlCallRefusal RecordMarkCall :=
  match inp.actor.toRecorder? with
  | none => .error .forbiddenModel
  | some rec =>
    let initId := trimAsciiStr inp.initiativeId
    if initId.isEmpty then
      .error .emptyInitiativeId
    else
      let delivId := trimAsciiStr inp.deliverableId
      if delivId.isEmpty then
        .error .emptyDeliverableId
      else
        .ok {
          initiativeId := initId
          deliverableId := delivId
          verifierKind := inp.verifierKind
          verifierRef := inp.verifierRef
          commitSha := normalizeCommitSha inp.commitSha
          status := inp.status
          recordedBy := rec
          detail := inp.detail
        }

/-! ## Parameterised SQL & `-v` Bindings -/

/-- Parameterised `psql` query calling `public.lung_record_deliverable_mark` from migration 0046.
    All values are passed via `-v` bindings (never spliced into SQL text). -/
def recordDeliverableMarkSql : String :=
  "select public.lung_record_deliverable_mark(" ++
  ":'initiative_id'::uuid, " ++
  ":'deliverable_id', " ++
  ":'verifier_kind', " ++
  ":'verifier_ref', " ++
  "nullif(:'commit_sha', ''), " ++
  ":'status', " ++
  ":'recorded_by', " ++
  ":'detail'" ++
  ")::text"

/-- Named `psql -v` bindings for `recordDeliverableMarkSql`. -/
def recordDeliverableMarkVars (c : RecordMarkCall) : List (String × String) :=
  [
    ("initiative_id", c.initiativeId),
    ("deliverable_id", c.deliverableId),
    ("verifier_kind", c.verifierKind.toWire),
    ("verifier_ref", c.verifierRef),
    ("commit_sha", c.commitSha.getD ""),
    ("status", c.status.toWire),
    ("recorded_by", c.recordedBy.toWire),
    ("detail", c.detail)
  ]

/-! ## JSON Result Decoder -/

/-- Decoded JSONB return payload of `public.lung_record_deliverable_mark`. -/
structure RecordMarkResult where
  markId : String
  initiativeId : String
  deliverableId : String
  status : MarkStatus
  recordedBy : MarkRecorder
  deriving DecidableEq, Repr

def reqNonEmptyStr (j : Json) (field : String) : Except SqlCallRefusal String :=
  match j.getObjValAs? String field with
  | .ok s =>
    let t := trimAsciiStr s
    if t.isEmpty then .error (.missingField field) else .ok t
  | .error _ => .error (.missingField field)

/-- Decode the JSONB result of `public.lung_record_deliverable_mark`, failing closed on
    malformed JSON, `ok != true`, missing fields, invalid `status`, or unauthorized `recorded_by`. -/
def decodeRecordMarkResultJson (j : Json) : Except SqlCallRefusal RecordMarkResult := do
  let ok ← match j.getObjValAs? Bool "ok" with
    | .ok true => pure true
    | .ok false => .error .notOk
    | .error _ => .error (.missingField "ok")
  let _ := ok
  let markId ← reqNonEmptyStr j "mark_id"
  let initiativeId ← reqNonEmptyStr j "initiative_id"
  let deliverableId ← reqNonEmptyStr j "deliverable_id"
  let statusStr ← reqNonEmptyStr j "status"
  let status ← match MarkStatus.ofWire statusStr with
    | .ok st => pure st
    | .error _ => .error (.invalidStatus statusStr)
  let recStr ← reqNonEmptyStr j "recorded_by"
  let recordedBy ← match MarkRecorder.ofWire recStr with
    | .ok r => pure r
    | .error _ => .error (.forbiddenRecordedBy recStr)
  pure { markId, initiativeId, deliverableId, status, recordedBy }

/-- Parse raw `psql` stdout text and decode the `RecordMarkResult`. -/
def decodeRecordMarkResult (raw : String) : Except SqlCallRefusal RecordMarkResult := do
  let j ← match Json.parse raw with
    | .ok v => pure v
    | .error e => .error (.invalidJson e)
  decodeRecordMarkResultJson j

/-! ## Proved Theorems & Non-Vacuity Witnesses -/

/-- Any `.model` actor is unconditionally refused with `.forbiddenModel`. -/
theorem buildRecordMarkCall_refuses_model (inp : RecordMarkInput)
    (hmodel : inp.actor = .model) :
    buildRecordMarkCall inp = .error .forbiddenModel := by
  simp [buildRecordMarkCall, hmodel, MarkActor.toRecorder?]

example :
    buildRecordMarkCall {
      initiativeId := "11111111-1111-1111-1111-111111111111"
      deliverableId := "del-1"
      verifierKind := .tier1Script
      actor := .model
    } = .error .forbiddenModel := rfl

/-- `recordDeliverableMarkVars` always binds the exact 8 named `psql -v` parameters expected by
    `recordDeliverableMarkSql`, and `recorded_by` is never `"model"`. -/
theorem recordDeliverableMarkVars_keys (c : RecordMarkCall) :
    (recordDeliverableMarkVars c).map Prod.fst =
      ["initiative_id", "deliverable_id", "verifier_kind", "verifier_ref",
       "commit_sha", "status", "recorded_by", "detail"] ∧
    c.recordedBy.toWire ≠ "model" := by
  refine ⟨rfl, ?_⟩
  cases c.recordedBy <;> decide

/-- A validated `RecordMarkCall` always carries a non-empty `initiativeId` and `deliverableId`,
    and `recordedBy` is strictly one of `.runtime`, `.gate`, or `.owner`. -/
theorem buildRecordMarkCall_sound (inp : RecordMarkInput) (c : RecordMarkCall)
    (hok : buildRecordMarkCall inp = .ok c) :
    c.initiativeId ≠ "" ∧
    c.deliverableId ≠ "" ∧
    (c.recordedBy = .runtime ∨ c.recordedBy = .gate ∨ c.recordedBy = .owner) := by
  unfold buildRecordMarkCall at hok
  cases hrec : inp.actor.toRecorder? with
  | none => simp [hrec] at hok
  | some rec =>
    simp only [hrec] at hok
    split at hok
    · simp at hok
    · split at hok
      · simp at hok
      · simp only [Except.ok.injEq] at hok
        subst hok
        refine ⟨?_, ?_, ?_⟩
        · simp_all [String.isEmpty]
        · simp_all [String.isEmpty]
        · cases rec <;> simp

example :
    ∃ c, buildRecordMarkCall {
      initiativeId := " 11111111-1111-1111-1111-111111111111 "
      deliverableId := " del-1 "
      verifierKind := .leanTarget
      verifierRef := "LungSpec.DeliverableMarksSql"
      commitSha := some " deadbeef "
      status := .verified
      actor := .gate
      detail := "tier1 green"
    } = .ok c ∧
    c.initiativeId = "11111111-1111-1111-1111-111111111111" ∧
    c.deliverableId = "del-1" ∧
    c.commitSha = some "deadbeef" :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- `decodeRecordMarkResultJson` fails closed if `recorded_by` is `"model"` or any unknown actor. -/
theorem decodeRecordMarkResultJson_refuses_model :
    decodeRecordMarkResultJson
      (Json.mkObj [
        ("ok", .bool true),
        ("mark_id", .str "m1"),
        ("initiative_id", .str "i1"),
        ("deliverable_id", .str "d1"),
        ("status", .str "verified"),
        ("recorded_by", .str "model")
      ]) = .error (.forbiddenRecordedBy "model") := rfl

/-- `decodeRecordMarkResultJson` fails closed when `ok` is `false`. -/
theorem decodeRecordMarkResultJson_not_ok :
    decodeRecordMarkResultJson
      (Json.mkObj [("ok", .bool false)]) = .error .notOk := rfl

/-- `decodeRecordMarkResultJson` fails closed when `deliverable_id` is empty/whitespace. -/
theorem decodeRecordMarkResultJson_empty_deliverable :
    decodeRecordMarkResultJson
      (Json.mkObj [
        ("ok", .bool true),
        ("mark_id", .str "m1"),
        ("initiative_id", .str "i1"),
        ("deliverable_id", .str "   "),
        ("status", .str "verified"),
        ("recorded_by", .str "gate")
      ]) = .error (.missingField "deliverable_id") := rfl

/-- Non-vacuity witness for `decodeRecordMarkResultJson` on a valid `public.lung_record_deliverable_mark` JSONB payload. -/
theorem witness_decodeRecordMarkResultJson_ok :
    decodeRecordMarkResultJson
      (Json.mkObj [
        ("ok", .bool true),
        ("mark_id", .str "m1"),
        ("initiative_id", .str "i1"),
        ("deliverable_id", .str "d1"),
        ("status", .str "verified"),
        ("recorded_by", .str "gate")
      ]) = .ok {
        markId := "m1"
        initiativeId := "i1"
        deliverableId := "d1"
        status := .verified
        recordedBy := .gate
      } := rfl

end LungSpec.DeliverableMarksSql
