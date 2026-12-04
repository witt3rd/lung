import LeanJson.Compat
import LungSpec.IncidentSignature
import LungSpec.Incident
import LungSpec.Triage
import LungSpec.InvestigationBrief
import LungSpec.AutonomyClass
import LungSpec.Addressing
import LungSpec.StewardAskPersist

/-! # LungSpec.TriageWake: pure S3 self-healing triage step composing `IncidentSignature`, `Incident`, `Triage`, `InvestigationBrief`, and `AutonomyClass` (I-08 S3, **unwired**)

Composes the five S1/S2 self-healing specifications into a single total, deterministic state-transition
and effect-planning machine `stepTriage : TriageWakeMsg → TriageInputs → TriageResult` for Slice S3
(`docs/studies/self-healing/design.md` §10.3; decision `0078`):

1. Projects a typed `TriageWakeMsg` (e.g. a `blocked` run outcome) via `IncidentSignature.signatureOf`
   without reading prose (`reason`, `summary`) or per-instance identifiers (`itemId`, `runId`, `msgId`).
2. Deduplicates into an existing `Incident` (`Incident.recordOccurrence`) or opens a new one
   (`Incident.openNew`).
3. Evaluates `Triage.decide` over typed `TriageFacts` and `TriageJudge` (failing closed toward
   requeuing a first transient occurrence once, and always investigating repeats even when `Judge` is
   `.unavailable`).
4. Emits typed DB/queue effects:
   - `requeueOnce` for `requeueOnceOnly`
   - `enqueueInvestigation` with `profile = "investigator"` and `readOnly = true` plus a pure typed
     brief from `InvestigationBrief.render` for `openInvestigation` / `reopenAndInvestigate`
   - `AutonomyClass.classify`-gated `enqueueFix` (`withinAutonomy`) or 7-part `emitDecisionCard`
     (`mustAskOwner`) for `applyOrSuggestKnownFix`
   - 7-part `emitDecisionCard` for `escalateImmediate` (including `kind = .meta`)
   - `IncidentEvent` audit records for every transition.

Unwired spec module (branch by abstraction, decision `0081`): imported by nothing in `impl/`.
Generic: names no machine, network address, project, vendor, or person.

## What is proved (each with a non-vacuity witness)
* `wake_never_chains`: every `TriageWakeMsg` addresses `to = some steward` and `replyTo = none`.
* `stepTriage_meta_never_investigates`: `incidentKind = .meta` always yields `.escalateImmediate`,
  `incident.state = .escalated`, never emits `enqueueInvestigation` / `requeueOnce` / `enqueueFix`,
  and emits a well-formed `DecisionCard`.
* `stepTriage_active_dedupes`: an active non-`meta` incident (`investigating | fixProposed | fixLanded`)
  dedupes to `.attachEvidenceOnly`, increments `occurrenceCount` by 1, preserves state, and never
  emits `enqueueInvestigation` or `requeueOnce`.
* `stepTriage_repeat_opens_read_only_investigator`: a second occurrence (`existingIncident` in `.open`
  with `occurrenceCount ≥ 1`, non-`meta`, no known fix) always yields `.openInvestigation` with
  `incident.state = .investigating` and a read-only `profile = "investigator"` item, even when
  `Judge` is `.unavailable`.
* `stepTriage_first_transient_requeues_once`: a first transient occurrence (`existingIncident = none`,
  `blockKind ∈ retryKinds`, `alreadyRetried = false`, non-`meta`, no known fix) with `.unavailable`
  `Judge` yields `.requeueOnceOnly` and emits `requeueOnce` without `enqueueInvestigation`.
* `stepTriage_known_fix_protected_never_enqueues`: when `AutonomyClass.classify` returns
  `.mustAskOwner floors`, `stepTriage` never emits `enqueueFix` and always emits a well-formed
  `DecisionCard`.
* `stepTriage_all_investigations_readOnly`: every `enqueueInvestigation` emitted has
  `profile = "investigator"` and `readOnly = true`.
* `stepTriage_all_cards_wellFormed`: every `emitDecisionCard` emitted satisfies `row.wellFormed = true`.

incubating: candidate vbm-self-heal (composable self-healing triage step). -/

namespace LungSpec.TriageWake

open LeanJson.Compat
open LungSpec.IncidentSignature
open LungSpec.Incident
open LungSpec.Triage
open LungSpec.InvestigationBrief
open LungSpec.AutonomyClass
open LungSpec.StewardAskPersist
open LungSpec.PlanState

/-- Closed kind string for a triage inbox wake message. -/
def triageWakeKind : String := "triage_wake"

/-- Typed triage inbox wake message produced on a `blocked` / `reap` run outcome. -/
structure TriageWakeMsg where
  steward : String
  project : String
  itemId : String
  runId : String
  msgId : String := ""
  gen : Nat := 0
  atSec : Nat
  incidentKind : IncidentKind
  blockKind : Option VbmWork.Kind := none
  runFailedCause : Option LungSpec.RunFailedCause.RunFailedCause := none
  model : Option String := none
  provider : Option String := none
  hostClass : Option String := none
  failingStage : LungSpec.FlightRecord.Phase
  commit : Option String := none
  image : String := ""
  flightRecordId : Option String := none
  eventSeqStart : Nat := 0
  eventSeqEnd : Nat := 0
  alreadyRetried : Bool := false
  deriving DecidableEq, Repr

/-- Deterministic idempotency key for a `TriageWakeMsg`. -/
def TriageWakeMsg.idempotencyKey (w : TriageWakeMsg) : String :=
  s!"triage:{w.steward}:{w.project}:{w.itemId}:{w.gen}:{w.atSec}"

/-- Inbox addressing: always `to = some steward`, never `replyTo` (a wake never chains). -/
def TriageWakeMsg.address (w : TriageWakeMsg) : Addressing.Addressing :=
  { to := some w.steward }

/-- Project a `TriageWakeMsg` to an `IncidentInput` (zero prose fields). -/
def TriageWakeMsg.toIncidentInput (w : TriageWakeMsg) : IncidentInput :=
  { project := w.project
    incidentKind := w.incidentKind
    blockKind := w.blockKind
    runFailedCause := w.runFailedCause
    model := w.model
    provider := w.provider
    hostClass := w.hostClass
    failingStage := w.failingStage
    commit := w.commit
    image := w.image
    itemId := w.itemId
    runId := w.runId
    msgId := w.msgId }

/-- Project a `TriageWakeMsg` to a typed `Occurrence`. -/
def TriageWakeMsg.toOccurrence (w : TriageWakeMsg) : Occurrence :=
  { seenAt := w.atSec
    commit := w.commit
    evidence :=
      { outcomeId := w.msgId
        runId := w.runId
        flightRecordId := w.flightRecordId
        eventSeqStart := w.eventSeqStart
        eventSeqEnd := w.eventSeqEnd } }

/-- Project a `TriageWakeMsg` to an `OccurrenceEvidence` handle entry for `InvestigationBrief.render`. -/
def TriageWakeMsg.toOccurrenceEvidence (w : TriageWakeMsg) : OccurrenceEvidence :=
  { evidence := w.toOccurrence.evidence
    commit := w.commit
    image := w.image }

/-- Read-only investigation item enqueued into the pool under `profile = "investigator"`. -/
structure InvestigationItem where
  itemId : String
  project : String
  incidentId : String
  profile : String
  readOnly : Bool
  address : Addressing.Addressing
  brief : String
  deriving DecidableEq, Repr

/-- Typed audit event kinds emitted into `lung.incident_events`. -/
inductive IncidentEventKind where
  | opened
  | deduped
  | requeued
  | investigationQueued
  | fixProposed
  | escalated
  | reopened
  deriving DecidableEq, Repr

/-- Typed audit event emitted on every triage step. -/
structure IncidentEvent where
  incidentId : String
  kind : IncidentEventKind
  fromState : Option IncidentState
  toState : IncidentState
  commit : Option String
  atSec : Nat
  deriving DecidableEq, Repr

/-- Typed effects emitted by `stepTriage`. -/
inductive TriageEffect where
  | upsertIncident (incident : Incident)
  | recordOccurrence (incidentId : String) (occ : Occurrence)
  | emitEvent (event : IncidentEvent)
  | requeueOnce (itemId : String) (retryItemId : String)
  | enqueueInvestigation (item : InvestigationItem)
  | enqueueFix (incidentId : String) (action : ProposedAction)
  | emitDecisionCard (row : AskPersistRow)
  deriving DecidableEq, Repr

def TriageEffect.isInvestigation : TriageEffect → Bool
  | .enqueueInvestigation _ => true
  | _ => false

def TriageEffect.isRequeue : TriageEffect → Bool
  | .requeueOnce .. => true
  | _ => false

def TriageEffect.isEnqueueFix : TriageEffect → Bool
  | .enqueueFix .. => true
  | _ => false

def TriageEffect.isDecisionCard : TriageEffect → Bool
  | .emitDecisionCard _ => true
  | _ => false

/-- Caller-supplied inputs for `stepTriage` (all policy and thresholds are data). -/
structure TriageInputs where
  existingIncident : Option Incident := none
  newIncidentId : String
  investigationItemId : String
  retryKinds : List VbmWork.Kind
  hasVerifiedMemory : Bool := false
  knownFixApplicable : Bool := false
  knownFixAction : Option ProposedAction := none
  recalledNotes : List RecalledMemory := []
  occurrences : List OccurrenceEvidence := []
  policy : AutonomyPolicy
  thresholds : LungSpec.Judge.Thresholds := LungSpec.Judge.Thresholds.default
  judge : TriageJudge := TriageJudge.unavailable
  askCtx : AskContext
  deriving DecidableEq, Repr

/-- Result of one pure `stepTriage` evaluation. -/
structure TriageResult where
  signature : IncidentSignature
  decision : TriageDecision
  incident : Incident
  effects : List TriageEffect
  deriving DecidableEq, Repr

private def isTransientBlock (retryKinds : List VbmWork.Kind) : Option VbmWork.Kind → Bool
  | some k => retryKinds.contains k
  | none => false

private def mkCard
    (ctx : AskContext) (w : TriageWakeMsg) (inc : Incident)
    (reasonCode question whyYours severity summary : String)
    (approveId approveLabel : String) (floored : Bool) : AskPersistRow :=
  let tkey := s!"self_heal:{ctx.projectId}:{inc.id}:{reasonCode}"
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := question
    reasonCode := reasonCode
    whyYours := whyYours
    worstConsequence :=
      { likelihood := "medium"
        severity := severity
        reversibility := "undoable"
        summary := summary }
    options :=
      [ { id := approveId, label := approveLabel, recommended := true }
      , { id := "decline_and_park", label := "Keep incident parked and do not mutate", recommended := false } ]
    silenceDefault := .wait
    controls := [approveId, "decline_and_park"]
    evidenceRefs :=
      [ ("project_id", ctx.projectId)
      , ("steward_identity_id", ctx.stewardIdentityId)
      , ("wake_id", ctx.wakeId)
      , ("incident_id", inc.id)
      , ("item_id", w.itemId)
      , ("run_id", w.runId) ]
    status := .open
    stage := .proposed
    floored := floored
    priorityRank := if floored then 0 else 1
    threadKey := tkey }

/-- Build a 7-part `DecisionCard` when a `meta` or escalated incident cannot be handled autonomously. -/
def mkEscalatedCard (ctx : AskContext) (w : TriageWakeMsg) (inc : Incident) : AskPersistRow :=
  mkCard ctx w inc "incident_escalated"
    s!"Incident '{inc.id}' escalated (kind={inc.kind.name}); review evidence and choose next step?"
    "Meta-failures and escalated incidents never auto-investigate or auto-mutate."
    "high"
    s!"Leaving '{inc.id}' unresolved keeps affected work items blocked until reviewed."
    "acknowledge_and_assign" "Acknowledge escalation and assign manual fix" true

/-- Build a 7-part `DecisionCard` when a known fix hits a non-compensatory `AutonomyClass` floor. -/
def mkProtectedFixCard (ctx : AskContext) (w : TriageWakeMsg) (inc : Incident)
    (_floors : List AutonomyFloor) : AskPersistRow :=
  mkCard ctx w inc "must_ask_owner"
    s!"Proposed fix for incident '{inc.id}' triggers autonomy floor(s); authorize owner action?"
    "AutonomyClass classified the proposed fix as mustAskOwner (protected, secret, governance, outside-project, irreversible, or over-ceiling)."
    "high"
    s!"Applying a floored fix without owner approval violates constitutive safety for {inc.id}."
    "approve_floored_fix" "Authorize owner-gated fix" true

/-- Build a 7-part `DecisionCard` when a verified memory note exists without a concrete `ProposedAction`. -/
def mkKnownFixReviewCard (ctx : AskContext) (w : TriageWakeMsg) (inc : Incident) : AskPersistRow :=
  mkCard ctx w inc "known_fix_needs_action"
    s!"Verified memory matched incident '{inc.id}' without an executable ProposedAction; review?"
    "Memory matched this signature, but no typed ProposedAction was supplied to classify."
    "medium"
    s!"Incident '{inc.id}' remains unfixed until a concrete action is approved or queued."
    "queue_manual_fix" "Queue concrete fix item" false

/-- Build a read-only `InvestigationItem` with `profile = "investigator"` and `InvestigationBrief.render`. -/
def mkInvestigationItem (w : TriageWakeMsg) (inp : TriageInputs) (inc : Incident) : InvestigationItem :=
  let briefInputs : BriefInputs :=
    { incident := inc
      occurrences := inp.occurrences ++ [w.toOccurrenceEvidence]
      recalledNotes := inp.recalledNotes
      policy := inp.policy }
  { itemId := inp.investigationItemId
    project := inc.project
    incidentId := inc.id
    profile := "investigator"
    readOnly := true
    address :=
      { profile := some "investigator"
        replyTo := some w.steward
        thread := some inc.id }
    brief := InvestigationBrief.render briefInputs }

/-- Base incident before applying the triage decision (`recordOccurrence` on existing, else `openNew`). -/
def baseIncident (w : TriageWakeMsg) (inp : TriageInputs) : Incident × Option IncidentState :=
  let sig := IncidentSignature.signatureOf w.toIncidentInput
  let occ := w.toOccurrence
  match inp.existingIncident with
  | some prev => (Incident.recordOccurrence prev occ, some prev.state)
  | none => (Incident.openNew inp.newIncidentId sig occ, none)

/-- Typed `TriageFacts` derived from `w`, `inp`, and `inc0`. -/
def triageFactsOf (w : TriageWakeMsg) (inp : TriageInputs) (inc0 : Incident) : TriageFacts :=
  let sig := IncidentSignature.signatureOf w.toIncidentInput
  { incidentState := inc0.state
    occurrenceCount := inc0.occurrenceCount
    isMeta := (inc0.kind == .«meta»)
    isTransientKind := isTransientBlock inp.retryKinds sig.blockKind
    alreadyRetried := w.alreadyRetried
    hasVerifiedMemory := inp.hasVerifiedMemory
    knownFixApplicable := inp.knownFixApplicable }

/-- **Pure S3 self-healing triage step**: composes `IncidentSignature.signatureOf`,
    `Incident.openNew`/`recordOccurrence`, `Triage.decide`, `InvestigationBrief.render`, and
    `AutonomyClass.classify`. -/
def stepTriage (w : TriageWakeMsg) (inp : TriageInputs) : TriageResult :=
  let sig := IncidentSignature.signatureOf w.toIncidentInput
  let occ := w.toOccurrence
  let pair := baseIncident w inp
  let inc0 := pair.1
  let fromSt := pair.2
  let facts := triageFactsOf w inp inc0
  let dec := Triage.decide inp.thresholds facts inp.judge
  match dec with
  | .escalateImmediate =>
    let incFinal := { inc0 with state := .escalated }
    let card := mkEscalatedCard inp.askCtx w incFinal
    let incWithCard := { incFinal with decisionId := some card.askId }
    { signature := sig
      decision := dec
      incident := incWithCard
      effects :=
        [ .upsertIncident incWithCard
        , .recordOccurrence incWithCard.id occ
        , .emitEvent { incidentId := incWithCard.id, kind := .escalated, fromState := fromSt, toState := .escalated, commit := w.commit, atSec := w.atSec }
        , .emitDecisionCard card ] }
  | .attachEvidenceOnly =>
    { signature := sig
      decision := dec
      incident := inc0
      effects :=
        [ .upsertIncident inc0
        , .recordOccurrence inc0.id occ
        , .emitEvent { incidentId := inc0.id, kind := .deduped, fromState := fromSt, toState := inc0.state, commit := w.commit, atSec := w.atSec } ] }
  | .requeueOnceOnly =>
    { signature := sig
      decision := dec
      incident := inc0
      effects :=
        [ .upsertIncident inc0
        , .recordOccurrence inc0.id occ
        , .emitEvent { incidentId := inc0.id, kind := .requeued, fromState := fromSt, toState := inc0.state, commit := w.commit, atSec := w.atSec }
        , .requeueOnce w.itemId (w.itemId ++ "-retry") ] }
  | .openInvestigation =>
    let incFinal := { inc0 with state := .investigating, investigationId := some inp.investigationItemId }
    let invItem := mkInvestigationItem w inp incFinal
    { signature := sig
      decision := dec
      incident := incFinal
      effects :=
        [ .upsertIncident incFinal
        , .recordOccurrence incFinal.id occ
        , .emitEvent { incidentId := incFinal.id, kind := .investigationQueued, fromState := fromSt, toState := .investigating, commit := w.commit, atSec := w.atSec }
        , .enqueueInvestigation invItem ] }
  | .reopenAndInvestigate =>
    let incFinal := { inc0 with state := .investigating, investigationId := some inp.investigationItemId }
    let invItem := mkInvestigationItem w inp incFinal
    { signature := sig
      decision := dec
      incident := incFinal
      effects :=
        [ .upsertIncident incFinal
        , .recordOccurrence incFinal.id occ
        , .emitEvent { incidentId := incFinal.id, kind := .reopened, fromState := fromSt, toState := .reopened, commit := w.commit, atSec := w.atSec }
        , .emitEvent { incidentId := incFinal.id, kind := .investigationQueued, fromState := some .reopened, toState := .investigating, commit := w.commit, atSec := w.atSec }
        , .enqueueInvestigation invItem ] }
  | .applyOrSuggestKnownFix =>
    match inp.knownFixAction with
    | some act =>
      match AutonomyClass.classify inp.policy act with
      | .withinAutonomy =>
        let incFinal := { inc0 with state := .fixProposed }
        { signature := sig
          decision := dec
          incident := incFinal
          effects :=
            [ .upsertIncident incFinal
            , .recordOccurrence incFinal.id occ
            , .emitEvent { incidentId := incFinal.id, kind := .fixProposed, fromState := fromSt, toState := .fixProposed, commit := w.commit, atSec := w.atSec }
            , .enqueueFix incFinal.id act ] }
      | .mustAskOwner floors =>
        let incFinal := { inc0 with state := .escalated }
        let card := mkProtectedFixCard inp.askCtx w incFinal floors
        let incWithCard := { incFinal with decisionId := some card.askId }
        { signature := sig
          decision := dec
          incident := incWithCard
          effects :=
            [ .upsertIncident incWithCard
            , .recordOccurrence incWithCard.id occ
            , .emitEvent { incidentId := incWithCard.id, kind := .escalated, fromState := fromSt, toState := .escalated, commit := w.commit, atSec := w.atSec }
            , .emitDecisionCard card ] }
    | none =>
      let incFinal := { inc0 with state := .escalated }
      let card := mkKnownFixReviewCard inp.askCtx w incFinal
      let incWithCard := { incFinal with decisionId := some card.askId }
      { signature := sig
        decision := dec
        incident := incWithCard
        effects :=
          [ .upsertIncident incWithCard
          , .recordOccurrence incWithCard.id occ
          , .emitEvent { incidentId := incWithCard.id, kind := .escalated, fromState := fromSt, toState := .escalated, commit := w.commit, atSec := w.atSec }
          , .emitDecisionCard card ] }

/-! ## Theorems -/

/-- **Non-chaining wake addressing**: every `TriageWakeMsg` addresses `to = some steward` and `replyTo = none`. -/
theorem wake_never_chains (w : TriageWakeMsg) :
    w.address.to = some w.steward ∧ w.address.replyTo = none :=
  ⟨rfl, rfl⟩

private theorem str_append_ne_empty_right (a b : String) (hb : b ≠ "") : a ++ b ≠ "" := by
  intro h
  have h1 := congrArg String.length h
  simp [String.length_append] at h1
  exact hb h1.2

private theorem mkCard_wellFormed
    (ctx : AskContext) (w : TriageWakeMsg) (inc : Incident)
    (rc q wy sev sum aid albl : String) (fl : Bool)
    (hrc : rc ≠ "") (hq : q ≠ "") (hwy : wy ≠ "") (hsum : sum ≠ "") :
    (mkCard ctx w inc rc q wy sev sum aid albl fl).wellFormed = true := by
  have h1 : rc.isEmpty = false := by simp [String.isEmpty, hrc]
  have h2 : q.isEmpty = false := by simp [String.isEmpty, hq]
  have h3 : wy.isEmpty = false := by simp [String.isEmpty, hwy]
  have h4 : sum.isEmpty = false := by simp [String.isEmpty, hsum]
  have h5 : (s!"self_heal:{ctx.projectId}:{inc.id}:{rc}").isEmpty = false := by
    have : toString rc ≠ "" := by simpa [toString] using hrc
    simp [String.isEmpty, this]
  simp [mkCard, AskPersistRow.wellFormed, h1, h2, h3, h4, h5]

theorem mkEscalatedCard_wellFormed (ctx : AskContext) (w : TriageWakeMsg) (inc : Incident) :
    (mkEscalatedCard ctx w inc).wellFormed = true := by
  apply mkCard_wellFormed
  · decide
  · exact str_append_ne_empty_right _ _ (by decide)
  · decide
  · exact str_append_ne_empty_right _ _ (by decide)

private theorem str_append_ne_empty_left (a b : String) (ha : a ≠ "") : a ++ b ≠ "" := by
  intro h
  have h1 := congrArg String.length h
  simp [String.length_append] at h1
  exact ha h1.1

theorem mkProtectedFixCard_wellFormed (ctx : AskContext) (w : TriageWakeMsg) (inc : Incident)
    (floors : List AutonomyFloor) :
    (mkProtectedFixCard ctx w inc floors).wellFormed = true := by
  apply mkCard_wellFormed
  · decide
  · exact str_append_ne_empty_right _ _ (by decide)
  · decide +kernel
  · exact str_append_ne_empty_right _ _ (by decide)

theorem mkKnownFixReviewCard_wellFormed (ctx : AskContext) (w : TriageWakeMsg) (inc : Incident) :
    (mkKnownFixReviewCard ctx w inc).wellFormed = true := by
  apply mkCard_wellFormed
  · decide
  · exact str_append_ne_empty_right _ _ (by decide)
  · decide
  · exact str_append_ne_empty_right _ _ (by decide)

/-- **Every `DecisionCard` emitted by `stepTriage` is 7-part `wellFormed`.** -/
theorem stepTriage_all_cards_wellFormed (w : TriageWakeMsg) (inp : TriageInputs) :
    ∀ e ∈ (stepTriage w inp).effects, ∀ row, e = .emitDecisionCard row → row.wellFormed = true := by
  intro e he row hEq
  subst hEq
  unfold stepTriage at he
  dsimp only at he
  cases hdec : Triage.decide inp.thresholds (triageFactsOf w inp (baseIncident w inp).1) inp.judge <;>
    simp only [hdec] at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false, TriageEffect.emitDecisionCard.injEq] at he
    rcases he with h | h | h | h
    · cases h
    · cases h
    · cases h
    · subst h; exact mkEscalatedCard_wellFormed _ _ _
  · simp at he
  · cases hact : inp.knownFixAction with
    | none =>
      simp only [hact, List.mem_cons, List.not_mem_nil, or_false, TriageEffect.emitDecisionCard.injEq] at he
      rcases he with h | h | h | h
      · cases h
      · cases h
      · cases h
      · subst h; exact mkKnownFixReviewCard_wellFormed _ _ _
    | some act =>
      cases hcls : AutonomyClass.classify inp.policy act with
      | withinAutonomy =>
        simp [hact, hcls] at he
      | mustAskOwner floors =>
        simp only [hact, hcls, List.mem_cons, List.not_mem_nil, or_false, TriageEffect.emitDecisionCard.injEq] at he
        rcases he with h | h | h | h
        · cases h
        · cases h
        · cases h
        · subst h; exact mkProtectedFixCard_wellFormed _ _ _ _
  · simp at he
  · simp at he
  · simp at he

/-- **Every investigation item enqueued by `stepTriage` is read-only under `profile = "investigator"`.** -/
theorem stepTriage_all_investigations_readOnly (w : TriageWakeMsg) (inp : TriageInputs) :
    ∀ e ∈ (stepTriage w inp).effects, ∀ item, e = .enqueueInvestigation item →
      item.profile = "investigator" ∧ item.readOnly = true := by
  intro e he item hEq
  subst hEq
  unfold stepTriage at he
  dsimp only at he
  cases hdec : Triage.decide inp.thresholds (triageFactsOf w inp (baseIncident w inp).1) inp.judge <;>
    simp only [hdec] at he
  · simp at he
  · simp at he
  · cases hact : inp.knownFixAction with
    | none => simp [hact] at he
    | some act =>
      cases hcls : AutonomyClass.classify inp.policy act <;> simp [hact, hcls] at he
  · simp only [List.mem_cons, List.not_mem_nil, or_false, TriageEffect.enqueueInvestigation.injEq] at he
    rcases he with h | h | h | h | h
    · cases h
    · cases h
    · cases h
    · cases h
    · subst h; exact ⟨rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, TriageEffect.enqueueInvestigation.injEq] at he
    rcases he with h | h | h | h
    · cases h
    · cases h
    · cases h
    · subst h; exact ⟨rfl, rfl⟩
  · simp at he

/-- **`meta` incidents never loop**: when `w.incidentKind = .meta` (and any existing incident also has
    `kind = .meta`), `stepTriage` always decides `.escalateImmediate`, ends in `.escalated`, emits
    a well-formed `DecisionCard`, and never emits `enqueueInvestigation`, `requeueOnce`, or `enqueueFix`. -/
theorem stepTriage_meta_never_investigates (w : TriageWakeMsg) (inp : TriageInputs)
    (hMetaNew : w.incidentKind = .«meta»)
    (hMetaPrev : ∀ prev, inp.existingIncident = some prev → prev.kind = .«meta») :
    let res := stepTriage w inp
    res.decision = .escalateImmediate ∧
    res.incident.state = .escalated ∧
    (∀ e ∈ res.effects, e.isInvestigation = false ∧ e.isRequeue = false ∧ e.isEnqueueFix = false) ∧
    (∃ row, TriageEffect.emitDecisionCard row ∈ res.effects ∧ row.wellFormed = true) := by
  have hKind : (baseIncident w inp).1.kind = .«meta» := by
    unfold baseIncident
    cases hEx : inp.existingIncident with
    | none => simp [openNew, signatureOf, TriageWakeMsg.toIncidentInput, hMetaNew]
    | some prev =>
      have hp := hMetaPrev prev hEx
      simp [recordOccurrence, hp]
  have hDec : Triage.decide inp.thresholds (triageFactsOf w inp (baseIncident w inp).1) inp.judge =
      .escalateImmediate := by
    apply Triage.decide_meta_escalates
    simp [triageFactsOf, hKind]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold stepTriage; simp [hDec]
  · unfold stepTriage; simp [hDec]
  · intro e he
    unfold stepTriage at he
    simp only [hDec] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · unfold stepTriage
    simp only [hDec]
    refine ⟨mkEscalatedCard inp.askCtx w { (baseIncident w inp).1 with state := .escalated }, ?_, mkEscalatedCard_wellFormed _ _ _⟩
    simp

/-- **Active incident deduplication**: an existing non-`meta` incident in `investigating | fixProposed | fixLanded`
    dedupes to `.attachEvidenceOnly`, increments `occurrenceCount` by 1, preserves state, and never
    emits `enqueueInvestigation` or `requeueOnce`. -/
theorem stepTriage_active_dedupes (w : TriageWakeMsg) (inp : TriageInputs) (prev : Incident)
    (hEx : inp.existingIncident = some prev)
    (hNotMeta : prev.kind ≠ .«meta»)
    (hActive : prev.state = .investigating ∨ prev.state = .fixProposed ∨ prev.state = .fixLanded) :
    let res := stepTriage w inp
    res.decision = .attachEvidenceOnly ∧
    res.incident.state = prev.state ∧
    res.incident.occurrenceCount = prev.occurrenceCount + 1 ∧
    (∀ e ∈ res.effects, e.isInvestigation = false ∧ e.isRequeue = false) := by
  have hInv := Incident.investigating_dedupes prev w.toOccurrence hNotMeta hActive
  have hStActive : (recordOccurrence prev w.toOccurrence).state.isActiveWork = true := by
    rw [hInv.1]
    rcases hActive with h | h | h <;> simp [h, IncidentState.isActiveWork]
  have hk : (prev.kind == .«meta») = false := beq_false_of_ne hNotMeta
  have hBase : (baseIncident w inp).1 = recordOccurrence prev w.toOccurrence := by
    simp [baseIncident, hEx]
  have hDec : Triage.decide inp.thresholds (triageFactsOf w inp (baseIncident w inp).1) inp.judge =
      .attachEvidenceOnly := by
    rw [hBase]
    apply Triage.decide_active_dedupes
    · simp [triageFactsOf, recordOccurrence, hk]
    · simpa [triageFactsOf] using hStActive
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold stepTriage; simp [hDec]
  · unfold stepTriage; dsimp only; rw [hDec]; dsimp only; rw [hBase]; exact hInv.1
  · unfold stepTriage; dsimp only; rw [hDec]; dsimp only; rw [hBase]; exact hInv.2.1
  · intro e he
    unfold stepTriage at he
    simp only [hDec, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

/-- **Repeat always opens one read-only investigator**: a second occurrence (`existingIncident = some prev`
    in `.open` with `prev.occurrenceCount ≥ 1`, non-`meta`, no applicable known fix) always yields
    `.openInvestigation`, transitions `incident.state` to `.investigating`, and emits a read-only
    `profile = "investigator"` item, even when `Judge` is `.unavailable`. -/
theorem stepTriage_repeat_opens_read_only_investigator (w : TriageWakeMsg) (inp : TriageInputs) (prev : Incident)
    (hEx : inp.existingIncident = some prev)
    (hNotMeta : prev.kind ≠ .«meta»)
    (hOpen : prev.state = .«open»)
    (hCount : prev.occurrenceCount ≥ 1)
    (hNoFix : (inp.hasVerifiedMemory && inp.knownFixApplicable) = false) :
    let res := stepTriage w inp
    res.decision = .openInvestigation ∧
    res.incident.state = .investigating ∧
    (∃ item, TriageEffect.enqueueInvestigation item ∈ res.effects ∧
      item.profile = "investigator" ∧ item.readOnly = true) := by
  have hk : (prev.kind == .«meta») = false := beq_false_of_ne hNotMeta
  have hRecSt : (recordOccurrence prev w.toOccurrence).state = .«open» := by
    simp [recordOccurrence, nextStateOnOccurrence, hk, hOpen]
  have hRecCnt : (recordOccurrence prev w.toOccurrence).occurrenceCount ≥ 2 := by
    simp only [recordOccurrence]
    omega
  have hBase : (baseIncident w inp).1 = recordOccurrence prev w.toOccurrence := by
    simp [baseIncident, hEx]
  have hDec : Triage.decide inp.thresholds (triageFactsOf w inp (baseIncident w inp).1) inp.judge =
      .openInvestigation := by
    rw [hBase]
    apply Triage.decide_repeat_always_investigates
    · simp [triageFactsOf, recordOccurrence, hk]
    · simp [triageFactsOf, hRecSt, IncidentState.isActiveWork]
    · simp [triageFactsOf, hRecSt]
    · exact hNoFix
    · right; simpa [triageFactsOf] using hRecCnt
  refine ⟨?_, ?_, ?_⟩
  · unfold stepTriage; simp [hDec]
  · unfold stepTriage; simp [hDec]
  · unfold stepTriage
    simp only [hDec]
    refine ⟨mkInvestigationItem w inp { (baseIncident w inp).1 with state := .investigating, investigationId := some inp.investigationItemId }, ?_, rfl, rfl⟩
    simp

/-- **First transient occurrence requeues once without investigating**: when `existingIncident = none`,
    `w.incidentKind ≠ .meta`, `w.blockKind = some k` with `k ∈ inp.retryKinds`, `w.alreadyRetried = false`,
    no known fix, and `inp.judge = .unavailable`, `stepTriage` yields `.requeueOnceOnly` and emits
    `requeueOnce` without `enqueueInvestigation`. -/
theorem stepTriage_first_transient_requeues_once (w : TriageWakeMsg) (inp : TriageInputs)
    (k : VbmWork.Kind)
    (hNew : inp.existingIncident = none)
    (hNotMeta : w.incidentKind ≠ .«meta»)
    (hBlk : w.blockKind = some k)
    (hRetryKind : inp.retryKinds.contains k = true)
    (hNotRetried : w.alreadyRetried = false)
    (hNoFix : (inp.hasVerifiedMemory && inp.knownFixApplicable) = false)
    (hJudge : inp.judge = .unavailable) :
    let res := stepTriage w inp
    res.decision = .requeueOnceOnly ∧
    TriageEffect.requeueOnce w.itemId (w.itemId ++ "-retry") ∈ res.effects ∧
    (∀ e ∈ res.effects, e.isInvestigation = false) := by
  have hk : (w.incidentKind == .«meta») = false := beq_false_of_ne hNotMeta
  have hOpenSt : (openNew inp.newIncidentId (signatureOf w.toIncidentInput) w.toOccurrence).state = .«open» := by
    simp [openNew, signatureOf, TriageWakeMsg.toIncidentInput, hk]
  have hOpenCnt : (openNew inp.newIncidentId (signatureOf w.toIncidentInput) w.toOccurrence).occurrenceCount = 1 := rfl
  have hTrans : isTransientBlock inp.retryKinds (signatureOf w.toIncidentInput).blockKind = true := by
    simp [signatureOf, TriageWakeMsg.toIncidentInput, hBlk, isTransientBlock]
    exact List.elem_iff.mp hRetryKind
  have hBase : (baseIncident w inp).1 = openNew inp.newIncidentId (signatureOf w.toIncidentInput) w.toOccurrence := by
    simp [baseIncident, hNew]
  have hDec : Triage.decide inp.thresholds (triageFactsOf w inp (baseIncident w inp).1) inp.judge =
      .requeueOnceOnly := by
    rw [hBase, hJudge]
    apply Triage.decide_first_transient_unavailable_requeues
    · simp [triageFactsOf, openNew, signatureOf, TriageWakeMsg.toIncidentInput, hk]
    · simpa [triageFactsOf] using hOpenSt
    · simpa [triageFactsOf] using hOpenCnt
    · exact hNoFix
    · simpa [triageFactsOf] using hTrans
    · exact hNotRetried
  refine ⟨?_, ?_, ?_⟩
  · unfold stepTriage; simp [hDec]
  · unfold stepTriage; simp [hDec]
  · intro e he
    unfold stepTriage at he
    simp only [hDec, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl

/-- **Protected/floored known fixes never enqueue**: when `dec = .applyOrSuggestKnownFix` and
    `AutonomyClass.classify inp.policy act = .mustAskOwner floors`, `stepTriage` never emits
    `enqueueFix` and always emits a well-formed `DecisionCard`. -/
theorem stepTriage_known_fix_protected_never_enqueues (w : TriageWakeMsg) (inp : TriageInputs)
    (act : ProposedAction) (floors : List AutonomyFloor)
    (hAct : inp.knownFixAction = some act)
    (hFloor : AutonomyClass.classify inp.policy act = .mustAskOwner floors)
    (hDecEq : (stepTriage w inp).decision = .applyOrSuggestKnownFix) :
    (∀ e ∈ (stepTriage w inp).effects, e.isEnqueueFix = false) ∧
    (∃ row, TriageEffect.emitDecisionCard row ∈ (stepTriage w inp).effects ∧ row.wellFormed = true) := by
  have hDec : Triage.decide inp.thresholds (triageFactsOf w inp (baseIncident w inp).1) inp.judge =
      .applyOrSuggestKnownFix := by
    have h0 := hDecEq
    unfold stepTriage at h0
    dsimp only at h0
    cases hd : Triage.decide inp.thresholds (triageFactsOf w inp (baseIncident w inp).1) inp.judge with
    | escalateImmediate => simp [hd] at h0
    | attachEvidenceOnly => simp [hd] at h0
    | requeueOnceOnly => simp [hd] at h0
    | openInvestigation => simp [hd] at h0
    | reopenAndInvestigate => simp [hd] at h0
    | applyOrSuggestKnownFix => rfl
  unfold stepTriage
  dsimp only
  simp only [hDec]
  simp only [hAct, hFloor]
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> rfl
  · refine ⟨mkProtectedFixCard inp.askCtx w { (baseIncident w inp).1 with state := .escalated } floors, ?_, mkProtectedFixCard_wellFormed _ _ _ _⟩
    simp

/-! ## Non-vacuity witnesses -/

private def samplePolicy : AutonomyPolicy :=
  { protectedPaths := ["scripts/tier1.sh", "scripts/protected-paths.txt"]
    governancePaths := ["AGENTS.md", "docs/decisions/"]
    spendCeilingPico := 5000000000000 }

private def sampleAskCtx : AskContext :=
  { tenantId := "00000000-0000-4000-8000-000000000001"
    projectId := "00000000-0000-4000-8000-000000000002"
    stewardIdentityId := "00000000-0000-4000-8000-000000000003"
    wakeId := "wake-triage-1" }

private def sampleWake (itemId : String) : TriageWakeMsg :=
  { steward := "steward:proj-a"
    project := "proj-a"
    itemId := itemId
    runId := s!"run-{itemId}"
    msgId := s!"msg-{itemId}"
    atSec := 1000
    incidentKind := .failure
    blockKind := some .runFailed
    runFailedCause := some (.agentFailed .provider)
    model := some "m1"
    provider := some "p1"
    hostClass := some "omarchy"
    failingStage := .rounds
    commit := some "sha1"
    image := "img-1" }

private def baseInputs : TriageInputs :=
  { newIncidentId := "inc-1"
    investigationItemId := "inv-1"
    retryKinds := [.runFailed, .noAccess]
    policy := samplePolicy
    askCtx := sampleAskCtx }

/-- Witness (1st transient `runFailed` with `.unavailable` Judge): requeues once, no investigation. -/
theorem witness_first_transient_requeues :
    let res := stepTriage (sampleWake "item-1") baseInputs
    res.decision = .requeueOnceOnly ∧
    res.incident.state = .«open» ∧
    res.incident.occurrenceCount = 1 ∧
    (TriageEffect.requeueOnce "item-1" "item-1-retry" ∈ res.effects) ∧
    (res.effects.all (fun e => !e.isInvestigation)) = true := by
  decide +kernel

/-- Witness (2nd occurrence of `runFailed`, `.unavailable` Judge): opens one read-only `investigator` item. -/
theorem witness_second_occurrence_investigates :
    let res1 := stepTriage (sampleWake "item-1") baseInputs
    let res2 := stepTriage (sampleWake "item-2") { baseInputs with existingIncident := some res1.incident }
    res2.decision = .openInvestigation ∧
    res2.incident.state = .investigating ∧
    res2.incident.occurrenceCount = 2 ∧
    (res2.effects.any (fun e => match e with
      | .enqueueInvestigation it => it.profile == "investigator" && it.readOnly && !it.brief.isEmpty
      | _ => false)) = true := by
  decide +kernel

/-- Witness (3rd occurrence while `investigating`): dedupes without spawning a second investigation. -/
theorem witness_third_occurrence_dedupes :
    let res1 := stepTriage (sampleWake "item-1") baseInputs
    let res2 := stepTriage (sampleWake "item-2") { baseInputs with existingIncident := some res1.incident }
    let res3 := stepTriage (sampleWake "item-3") { baseInputs with existingIncident := some res2.incident }
    res3.decision = .attachEvidenceOnly ∧
    res3.incident.state = .investigating ∧
    res3.incident.occurrenceCount = 3 ∧
    (res3.effects.all (fun e => !e.isInvestigation && !e.isRequeue)) = true := by
  decide +kernel

/-- Witness (`meta` incident): escalates immediately with a 7-part well-formed `DecisionCard` and never investigates. -/
theorem witness_meta_escalates :
    let wMeta : TriageWakeMsg := { sampleWake "inv-1" with incidentKind := .«meta» }
    let res := stepTriage wMeta baseInputs
    res.decision = .escalateImmediate ∧
    res.incident.state = .escalated ∧
    (res.effects.all (fun e => !e.isInvestigation && !e.isRequeue && !e.isEnqueueFix)) = true ∧
    (res.effects.any (fun e => match e with | .emitDecisionCard row => row.wellFormed | _ => false)) = true := by
  decide +kernel

/-- Witness (known fix hitting protected path): emits well-formed `DecisionCard` and never enqueues fix. -/
theorem witness_protected_known_fix_asks_owner :
    let act : ProposedAction :=
      { paths := ["scripts/tier1.sh"]
        outsideProject := false
        reversible := true
        touchesSecret := false
        touchesGovernance := false
        estimatedSpendPico := 100 }
    let inp : TriageInputs :=
      { baseInputs with
        hasVerifiedMemory := true
        knownFixApplicable := true
        knownFixAction := some act }
    let res := stepTriage (sampleWake "item-1") inp
    res.decision = .applyOrSuggestKnownFix ∧
    res.incident.state = .escalated ∧
    (res.effects.all (fun e => !e.isEnqueueFix)) = true ∧
    (res.effects.any (fun e => match e with | .emitDecisionCard row => row.wellFormed | _ => false)) = true := by
  decide +kernel

/-- Witness (non-chaining wake addressing). -/
theorem witness_wake_never_chains :
    (sampleWake "item-1").address.to = some "steward:proj-a" ∧
    (sampleWake "item-1").address.replyTo = none := by
  decide

end LungSpec.TriageWake
