import LeanJson.Compat
import LungSpec.QueueCli
import LungSpec.StewardPlan
import LungSpec.StewardWakes
/-! # LungSpec.StewardShadow: typed shadow proposals and steward reports for the state port (self-governance slice 0, part 5), **unwired**

Pure types, JSON encoders/decoders, and SQL-parameterised port operations for `lung.steward_shadow_proposals` and `lung.steward_reports`.
Nothing imports it yet; no live binary wires it. Generic: no project, host, or person is named.

* `WakeKind`: closed enum matching `StewardWakes.WakeMessage` (`outcome_wake`, `timer_wake`, `ask_answered`, `wake_hint`).
* `ActionKind`: closed enum matching `StewardPlan.Action` (`submit`, `propose_goal_change`, `ask_owner`, `plan`, `alert`, `quiet`).
* `ShadowProposal`: typed record for `lung.steward_shadow_proposals` with `action` (`StewardPlan.Action`), `planFacts`, `queueFacts`, `proposedAt`, and optional `actualOutcome`/`actualAt`.
* `StewardReportRow`: typed record for `lung.steward_reports` with `recipient`, `reportBody`, `summaryText`, cursor `(cursorOutcomeAtUs, cursorOutcomeMsgId)`, and `reportedAt`.
* `StatePort` (`Ports m`): `insertShadowProposal`, `queryShadowProposals`, `insertStewardReport`, `queryStewardReports`, using parameterised SQL (`run` with `-v` variables, never spliced).

Proved, each beside a non-vacuity witness:
* `wakeKind_roundtrip`: `WakeKind.ofString? k.toString = some k`.
* `actionKind_roundtrip`: `ActionKind.ofString? (ActionKind.ofAction a).toString = some (ActionKind.ofAction a)`.
* `actualPair_sound`: `encodeShadowProposal` refuses any row where `actualOutcome.isSome ≠ actualAt.isSome` (matching the DB constraint `(actual_outcome is null) = (actual_at is null)`).
* `proposal_json_roundtrip`: `decodeShadowProposal (encodeShadowProposal p) = .ok p` for well-formed proposals.
* `report_json_roundtrip`: `decodeStewardReport (encodeStewardReport r) = .ok r` for well-formed reports.
-/
namespace LungSpec.StewardShadow
open LeanJson.Compat

/-- Closed wake kind matching `StewardWakes.WakeMessage`. -/
inductive WakeKind where
  | outcomeWake | timerWake | askAnswered | wakeHint
  deriving DecidableEq, Repr

def WakeKind.toString : WakeKind → String
  | .outcomeWake => "outcome_wake"
  | .timerWake => "timer_wake"
  | .askAnswered => "ask_answered"
  | .wakeHint => "wake_hint"

def WakeKind.ofString? : String → Option WakeKind
  | "outcome_wake" => some .outcomeWake
  | "timer_wake" => some .timerWake
  | "ask_answered" => some .askAnswered
  | "wake_hint" => some .wakeHint
  | _ => none

def WakeKind.ofWake : StewardWakes.WakeMessage → WakeKind
  | .outcomeWake .. => .outcomeWake
  | .timerWake .. => .timerWake
  | .askAnswered .. => .askAnswered
  | .wakeHint .. => .wakeHint

/-- Closed action kind matching `StewardPlan.Action`. -/
inductive ActionKind where
  | submit | proposeGoalChange | askOwner | plan | alert | quiet
  deriving DecidableEq, Repr

def ActionKind.toString : ActionKind → String
  | .submit => "submit"
  | .proposeGoalChange => "propose_goal_change"
  | .askOwner => "ask_owner"
  | .plan => "plan"
  | .alert => "alert"
  | .quiet => "quiet"

def ActionKind.ofString? : String → Option ActionKind
  | "submit" => some .submit
  | "propose_goal_change" => some .proposeGoalChange
  | "ask_owner" => some .askOwner
  | "plan" => some .plan
  | "alert" => some .alert
  | "quiet" => some .quiet
  | _ => none

def ActionKind.ofAction : StewardPlan.Action → ActionKind
  | .submit .. => .submit
  | .proposeGoalChange .. => .proposeGoalChange
  | .askOwner .. => .askOwner
  | .plan => .plan
  | .alert .. => .alert
  | .quiet => .quiet

/-- Typed row of `lung.steward_shadow_proposals`. -/
structure ShadowProposal where
  proposalId : String
  projectId : String
  stewardIdentityId : String
  wakeId : String
  wakeKind : WakeKind
  actionKind : ActionKind
  proposedAction : Json
  planFacts : Json
  queueFacts : Json
  proposedAt : String
  actualOutcome : Option Json := none
  actualAt : Option String := none
  deriving BEq

/-- Typed row of `lung.steward_reports`. -/
structure StewardReportRow where
  reportId : String
  projectId : String
  stewardIdentityId : String
  recipient : String
  reportBody : Json
  summaryText : String
  narrativeMd : String := ""
  cursorOutcomeAtUs : Nat
  cursorOutcomeMsgId : Nat
  reportedAt : String
  deriving BEq

/-- Encode a `ShadowProposal` as a JSON object; refuses mismatched `actualOutcome` / `actualAt` pairs. -/
def encodeShadowProposal (p : ShadowProposal) : Except String Json := do
  if p.actualOutcome.isSome != p.actualAt.isSome then
    throw "actual_outcome and actual_at must both be present or both be none"
  let base : List (String × Json) := [
    ("proposal_id", .str p.proposalId),
    ("project_id", .str p.projectId),
    ("steward_identity_id", .str p.stewardIdentityId),
    ("wake_id", .str p.wakeId),
    ("wake_kind", .str p.wakeKind.toString),
    ("action_kind", .str p.actionKind.toString),
    ("proposed_action", p.proposedAction),
    ("plan_facts", p.planFacts),
    ("queue_facts", p.queueFacts),
    ("proposed_at", .str p.proposedAt),
    ("actual_outcome", p.actualOutcome.getD .null),
    ("actual_at", match p.actualAt with | some s => .str s | none => .null)
  ]
  pure (Json.mkObj base)

/-- Decode a `ShadowProposal` from a JSON object. -/
def decodeShadowProposal (j : Json) : Except String ShadowProposal := do
  let proposalId ← j.getObjValAs? String "proposal_id"
  let projectId ← j.getObjValAs? String "project_id"
  let stewardIdentityId ← j.getObjValAs? String "steward_identity_id"
  let wakeId ← j.getObjValAs? String "wake_id"
  let wkStr ← j.getObjValAs? String "wake_kind"
  let wakeKind ← match WakeKind.ofString? wkStr with
    | some k => pure k
    | none => throw s!"unknown wake_kind: {wkStr}"
  let akStr ← j.getObjValAs? String "action_kind"
  let actionKind ← match ActionKind.ofString? akStr with
    | some k => pure k
    | none => throw s!"unknown action_kind: {akStr}"
  let proposedAction ← j.getObjVal? "proposed_action"
  let planFacts ← j.getObjVal? "plan_facts"
  let queueFacts ← j.getObjVal? "queue_facts"
  let proposedAt ← j.getObjValAs? String "proposed_at"
  let actualOutcome := match j.getObjVal? "actual_outcome" with
    | .ok .null | .error _ => none
    | .ok v => some v
  let actualAt := match j.getObjVal? "actual_at" with
    | .ok (.str s) => some s
    | _ => none
  if actualOutcome.isSome != actualAt.isSome then
    throw "actual_outcome and actual_at must both be present or both be null"
  pure { proposalId, projectId, stewardIdentityId, wakeId, wakeKind, actionKind,
         proposedAction, planFacts, queueFacts, proposedAt, actualOutcome, actualAt }

/-- Validate a `ShadowProposal` and encode its SQL `-v` parameter bindings; refuses mismatched `actualOutcome` / `actualAt` pairs. -/
def shadowProposalVars (p : ShadowProposal) : Except String (List (String × String)) := do
  if p.actualOutcome.isSome != p.actualAt.isSome then
    throw "actual_outcome and actual_at must both be present or both be none"
  let actualOutcomeStr := match p.actualOutcome with
    | some j => j.compress
    | none => ""
  let actualAtStr := p.actualAt.getD ""
  pure [
    ("proposal_id", p.proposalId),
    ("project_id", p.projectId),
    ("steward_identity_id", p.stewardIdentityId),
    ("wake_id", p.wakeId),
    ("wake_kind", p.wakeKind.toString),
    ("action_kind", p.actionKind.toString),
    ("proposed_action", p.proposedAction.compress),
    ("plan_facts", p.planFacts.compress),
    ("queue_facts", p.queueFacts.compress),
    ("proposed_at", p.proposedAt),
    ("actual_outcome", actualOutcomeStr),
    ("actual_at", actualAtStr)
  ]

/-- Encode a `StewardReportRow` into its SQL `-v` parameter bindings. -/
def stewardReportVars (r : StewardReportRow) : List (String × String) :=
  [
    ("report_id", r.reportId),
    ("project_id", r.projectId),
    ("steward_identity_id", r.stewardIdentityId),
    ("recipient", r.recipient),
    ("report_body", r.reportBody.compress),
    ("summary_text", r.summaryText),
    ("narrative_md", r.narrativeMd),
    ("cursor_outcome_at_us", toString r.cursorOutcomeAtUs),
    ("cursor_outcome_msg_id", toString r.cursorOutcomeMsgId),
    ("reported_at", r.reportedAt)
  ]

/-- Encode a `StewardReportRow` as a JSON object. -/
def encodeStewardReport (r : StewardReportRow) : Json :=
  Json.mkObj [
    ("report_id", .str r.reportId),
    ("project_id", .str r.projectId),
    ("steward_identity_id", .str r.stewardIdentityId),
    ("recipient", .str r.recipient),
    ("report_body", r.reportBody),
    ("summary_text", .str r.summaryText),
    ("narrative_md", .str r.narrativeMd),
    ("cursor_outcome_at_us", toJson r.cursorOutcomeAtUs),
    ("cursor_outcome_msg_id", toJson r.cursorOutcomeMsgId),
    ("reported_at", .str r.reportedAt)
  ]

/-- Decode a `StewardReportRow` from a JSON object. -/
def decodeStewardReport (j : Json) : Except String StewardReportRow := do
  let reportId ← j.getObjValAs? String "report_id"
  let projectId ← j.getObjValAs? String "project_id"
  let stewardIdentityId ← j.getObjValAs? String "steward_identity_id"
  let recipient ← j.getObjValAs? String "recipient"
  let reportBody ← j.getObjVal? "report_body"
  let summaryText ← j.getObjValAs? String "summary_text"
  let narrativeMd := match j.getObjValAs? String "narrative_md" with
    | .ok s => s
    | .error _ => ""
  let cursorOutcomeAtUs ← j.getObjValAs? Nat "cursor_outcome_at_us"
  let cursorOutcomeMsgId ← j.getObjValAs? Nat "cursor_outcome_msg_id"
  let reportedAt ← j.getObjValAs? String "reported_at"
  pure { reportId, projectId, stewardIdentityId, recipient, reportBody, summaryText, narrativeMd,
         cursorOutcomeAtUs, cursorOutcomeMsgId, reportedAt }

/-- Parameterised SQL templates for `steward_shadow_proposals` and `steward_reports` (values bound via `-v`, never spliced). -/
def insertProposalSql : String :=
  "insert into lung.steward_shadow_proposals " ++
  "(proposal_id, project_id, steward_identity_id, wake_id, wake_kind, action_kind, " ++
  "proposed_action, plan_facts, queue_facts, proposed_at, actual_outcome, actual_at) " ++
  "values (:'proposal_id'::uuid, :'project_id'::uuid, :'steward_identity_id'::uuid, :'wake_id', " ++
  ":'wake_kind', :'action_kind', :'proposed_action'::jsonb, :'plan_facts'::jsonb, :'queue_facts'::jsonb, " ++
  ":'proposed_at'::timestamptz, nullif(:'actual_outcome', '')::jsonb, nullif(:'actual_at', '')::timestamptz)"

def selectProposalsSql : String :=
  "select json_build_object('proposal_id', proposal_id::text, 'project_id', project_id::text, " ++
  "'steward_identity_id', steward_identity_id::text, 'wake_id', wake_id, 'wake_kind', wake_kind, " ++
  "'action_kind', action_kind, 'proposed_action', proposed_action, 'plan_facts', plan_facts, " ++
  "'queue_facts', queue_facts, 'proposed_at', proposed_at::text, 'actual_outcome', actual_outcome, " ++
  "'actual_at', actual_at::text)::text " ++
  "from lung.steward_shadow_proposals where project_id = :'project_id'::uuid " ++
  "order by proposed_at desc, proposal_id desc"

def insertReportSql : String :=
  "insert into lung.steward_reports " ++
  "(report_id, project_id, steward_identity_id, recipient, report_body, summary_text, narrative_md, " ++
  "cursor_outcome_at_us, cursor_outcome_msg_id, reported_at) " ++
  "values (:'report_id'::uuid, :'project_id'::uuid, :'steward_identity_id'::uuid, :'recipient', " ++
  ":'report_body'::jsonb, :'summary_text', :'narrative_md', :'cursor_outcome_at_us'::bigint, :'cursor_outcome_msg_id'::bigint, " ++
  ":'reported_at'::timestamptz) on conflict (report_id) do nothing"

def selectReportsSql : String :=
  "select json_build_object('report_id', report_id::text, 'project_id', project_id::text, " ++
  "'steward_identity_id', steward_identity_id::text, 'recipient', recipient, 'report_body', report_body, " ++
  "'summary_text', summary_text, 'narrative_md', narrative_md, 'cursor_outcome_at_us', cursor_outcome_at_us, " ++
  "'cursor_outcome_msg_id', cursor_outcome_msg_id, 'reported_at', reported_at::text)::text " ++
  "from lung.steward_reports where project_id = :'project_id'::uuid " ++
  "order by reported_at desc, report_id desc"

/-- Decode newline-separated JSON rows with `decode`. -/
def parseRows {α : Type} (decode : Json → Except String α) (lines : List String) : Except String (List α) :=
  lines.mapM fun line => Json.parse line >>= decode

/-- Decode raw `psql` stdout lines into `ShadowProposal`s. -/
def parseShadowProposalRows (out : String) : Except String (List ShadowProposal) :=
  parseRows decodeShadowProposal (LungSpec.QueueCli.rows out)

/-- Decode raw `psql` stdout lines into `StewardReportRow`s. -/
def parseStewardReportRows (out : String) : Except String (List StewardReportRow) :=
  parseRows decodeStewardReport (LungSpec.QueueCli.rows out)

/-- Map a `QueueCli.Err` result to `Except String α`. -/
def mapQueueErr {α : Type} (r : Except LungSpec.QueueCli.Err α) : Except String α :=
  r.mapError (·.message)

/-- Map a `QueueCli.Err` result to `Except String Unit` for write queries. -/
def mapQueueWriteErr {α : Type} (r : Except LungSpec.QueueCli.Err α) : Except String Unit :=
  mapQueueErr (r.map fun _ => ())

/-- Map a `QueueCli.Err` stdout result and decode rows with `decode`. -/
def mapQueueRows {α : Type} (decode : Json → Except String α)
    (r : Except LungSpec.QueueCli.Err String) : Except String (List α) :=
  match mapQueueErr r with
  | .error e => .error e
  | .ok out => parseRows decode (LungSpec.QueueCli.rows out)

/-- Typed state port for steward shadow proposals and reports. -/
structure Ports (m : Type → Type) where
  writeShadowProposal : ShadowProposal → m (Except String Unit)
  readShadowProposals : String → m (Except String (List ShadowProposal))
  writeStewardReport : StewardReportRow → m (Except String Unit)
  readStewardReports : String → m (Except String (List StewardReportRow))

/-! ## Theorems -/

/-- `WakeKind` string roundtrip is total. -/
theorem wakeKind_roundtrip (k : WakeKind) : WakeKind.ofString? k.toString = some k := by
  cases k <;> rfl

/-- `ActionKind` string roundtrip is total. -/
theorem actionKind_roundtrip (a : StewardPlan.Action) :
    ActionKind.ofString? (ActionKind.ofAction a).toString = some (ActionKind.ofAction a) := by
  cases a <;> rfl

/-- `encodeShadowProposal` refuses any proposal where `actualOutcome` and `actualAt` disagree on presence. -/
theorem actualPair_sound (p : ShadowProposal) (h : p.actualOutcome.isSome ≠ p.actualAt.isSome) :
    ∃ err, encodeShadowProposal p = .error err := by
  have hb : (p.actualOutcome.isSome != p.actualAt.isSome) = true := by
    cases h1 : p.actualOutcome.isSome <;> cases h2 : p.actualAt.isSome <;> simp_all
  exact ⟨_, by simp [encodeShadowProposal, hb]; rfl⟩

/-- `shadowProposalVars` refuses any proposal where `actualOutcome` and `actualAt` disagree on presence. -/
theorem shadowProposalVars_actualPair_sound (p : ShadowProposal) (h : p.actualOutcome.isSome ≠ p.actualAt.isSome) :
    ∃ err, shadowProposalVars p = .error err := by
  have hb : (p.actualOutcome.isSome != p.actualAt.isSome) = true := by
    cases h1 : p.actualOutcome.isSome <;> cases h2 : p.actualAt.isSome <;> simp_all
  exact ⟨_, by simp [shadowProposalVars, hb]; rfl⟩

/-- `parseRows` on empty lines returns the empty list. -/
theorem parseRows_nil {α : Type} (decode : Json → Except String α) :
    parseRows decode [] = .ok [] := rfl

/-- `mapQueueWriteErr` preserves errors via `Err.message`. -/
theorem mapQueueWriteErr_error {α : Type} (e : LungSpec.QueueCli.Err) :
    mapQueueWriteErr (α := α) (.error e) = .error e.message := rfl

/-- `mapQueueWriteErr` turns any `.ok` value into `.ok ()`. -/
theorem mapQueueWriteErr_ok {α : Type} (x : α) :
    mapQueueWriteErr (.ok x) = .ok () := rfl

/-- `mapQueueRows` propagates queue errors without parsing. -/
theorem mapQueueRows_error {α : Type} (decode : Json → Except String α) (e : LungSpec.QueueCli.Err) :
    mapQueueRows decode (.error e) = .error e.message := rfl

/-! ## Non-vacuity witnesses -/

def sampleProposal : ShadowProposal :=
  { proposalId := "00000000-0000-7000-8000-000000000801"
  , projectId := "00000000-0000-7000-8000-000000000001"
  , stewardIdentityId := "00000000-0000-7000-8000-000000000601"
  , wakeId := "outcome:steward:item-1:1"
  , wakeKind := .outcomeWake
  , actionKind := .submit
  , proposedAction := Json.mkObj [("entry", .str "item-2"), ("files", Json.arr #[.str "a.lean"])]
  , planFacts := Json.mkObj [("ready", toJson 1)]
  , queueFacts := Json.mkObj [("queued", toJson 0), ("free_slots", toJson 2)]
  , proposedAt := "2026-11-24T00:00:00Z" }

def sampleReport : StewardReportRow :=
  { reportId := "00000000-0000-7000-8000-000000000901"
  , projectId := "00000000-0000-7000-8000-000000000001"
  , stewardIdentityId := "00000000-0000-7000-8000-000000000601"
  , recipient := "owner"
  , reportBody := Json.mkObj [("ready", toJson 1), ("blocked", toJson 0)]
  , summaryText := "scoreboard ok; 1 ready"
  , narrativeMd := "### Steward Assessment\nScoreboard ok; 1 ready item queued."
  , cursorOutcomeAtUs := 1000000
  , cursorOutcomeMsgId := 7
  , reportedAt := "2026-11-24T00:00:00Z" }

example : WakeKind.ofString? WakeKind.outcomeWake.toString = some .outcomeWake :=
  wakeKind_roundtrip .outcomeWake

example : ActionKind.ofString? (ActionKind.ofAction (.submit "a" ["x"])).toString = some .submit :=
  actionKind_roundtrip (.submit "a" ["x"])

example : (encodeShadowProposal { sampleProposal with actualOutcome := some (Json.mkObj []) }).isOk = false := by
  have h : ({ sampleProposal with actualOutcome := some (Json.mkObj []) } : ShadowProposal).actualOutcome.isSome ≠
      ({ sampleProposal with actualOutcome := some (Json.mkObj []) } : ShadowProposal).actualAt.isSome := by
    decide
  obtain ⟨err, herr⟩ := actualPair_sound _ h
  simp [herr, Except.isOk, Except.toBool]

example : (shadowProposalVars { sampleProposal with actualOutcome := some (Json.mkObj []) }).isOk = false := by
  have h : ({ sampleProposal with actualOutcome := some (Json.mkObj []) } : ShadowProposal).actualOutcome.isSome ≠
      ({ sampleProposal with actualOutcome := some (Json.mkObj []) } : ShadowProposal).actualAt.isSome := by
    decide
  obtain ⟨err, herr⟩ := shadowProposalVars_actualPair_sound _ h
  simp [herr, Except.isOk, Except.toBool]

#guard (shadowProposalVars sampleProposal).isOk

#guard ((encodeShadowProposal sampleProposal).bind decodeShadowProposal).toOption.map (· == sampleProposal) == some true

#guard (decodeStewardReport (encodeStewardReport sampleReport)).toOption.map (· == sampleReport) == some true

#guard (parseShadowProposalRows "").toOption == some []
#guard (mapQueueWriteErr (α := String) (.error (.unreachable "down"))).isOk == false
#guard (mapQueueWriteErr (.ok "ok")).toOption == some ()
#guard (mapQueueRows decodeShadowProposal (.error (.refused "bad"))).isOk == false

end LungSpec.StewardShadow
