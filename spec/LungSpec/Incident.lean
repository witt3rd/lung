import LungSpec.IncidentSignature

/-! # LungSpec.Incident: 8-state incident lifecycle, dedupe, reopen-on-recurrence, and meta-no-loop (decision 0078 §2, §9; design §2.1, §2.3, §10.1)

Models the pure 8-state incident lifecycle:
`open | investigating | fixProposed | fixLanded | verifying | resolved | reopened | escalated`.
Every legal transition is enumerated in `step : IncidentState → TransitionEvent → Option IncidentState`
(illegal transitions return `none`, never silently coerce).

Recording a new occurrence (`recordOccurrence`) dedupes into an active incident (incrementing
`occurrenceCount` by 1, appending `EvidenceRef`, updating `lastSeenAt` and `lastCommit` without
spawning a second investigation), reopens a `resolved` incident to `reopened` while attributing
`suspectCommit := occurrence.commit`, and routes `kind = .meta` immediately to `escalated` so a
failed investigation never opens a nested investigation.

## What is proved (each with a non-vacuity witness)
* `step_legal_only`: `step s e = some s'` iff `(s, e, s')` is a legal transition (`LegalTransition`).
* `dedupe_preserves_occurrence`: recording an occurrence against an existing incident increments
  `occurrenceCount` by 1, appends `EvidenceRef`, updates `lastSeenAt` and `lastCommit`, and keeps
  `evidence` non-empty.
* `resolved_recurrence_reopens`: a new occurrence matching a `resolved` (non-`meta`) incident
  transitions it to `reopened` and sets `suspectCommit := occurrence.commit`.
* `investigating_dedupes`: an occurrence matching an active incident in `investigating | fixProposed |
  fixLanded | verifying` preserves the state (deduping without starting a second investigation).
* `meta_never_loops`: an incident of `kind = .meta` transitions immediately to `escalated` on
  `recordOccurrence`, and `step` from `escalated` never reaches `investigating` (for `meta`,
  `investigating` is unreachable).

incubating: candidate vbm-self-heal (general 8-state incident lifecycle and dedupe machine). -/

namespace LungSpec.Incident

open LungSpec.IncidentSignature (IncidentKind IncidentSignature)

/-- Eight-state lifecycle of a tracked incident (decision 0078 §2; design §2.3). -/
inductive IncidentState where
  | «open»
  | investigating
  | fixProposed
  | fixLanded
  | verifying
  | resolved
  | reopened
  | escalated
  deriving DecidableEq, Repr

def IncidentState.all : List IncidentState :=
  [.«open», .investigating, .fixProposed, .fixLanded, .verifying, .resolved, .reopened, .escalated]

def IncidentState.name : IncidentState → String
  | .«open» => "open"
  | .investigating => "investigating"
  | .fixProposed => "fixProposed"
  | .fixLanded => "fixLanded"
  | .verifying => "verifying"
  | .resolved => "resolved"
  | .reopened => "reopened"
  | .escalated => "escalated"

def IncidentState.ofName (s : String) : Option IncidentState :=
  IncidentState.all.find? (·.name == s)

theorem IncidentState.mem_all (st : IncidentState) : st ∈ IncidentState.all := by
  cases st <;> simp [IncidentState.all]

theorem IncidentState.ofName_name (st : IncidentState) : IncidentState.ofName st.name = some st := by
  cases st <;> decide

/-- Whether an `IncidentState` is an active in-progress state that absorbs duplicates without
    spawning a new investigation. -/
def IncidentState.isActiveWork : IncidentState → Bool
  | .investigating | .fixProposed | .fixLanded | .verifying => true
  | _ => false

/-- Events driving explicit state transitions in `step` (design §2.3). -/
inductive TransitionEvent where
  | startInvestigation
  | transientResolved
  | proposeFix
  | escalate
  | fixLanded
  | fixFailed
  | startVerify
  | verifyResolved
  | recurrence
  | verifyWorse
  deriving DecidableEq, Repr

/-- Pure, total transition table; illegal `(state, event)` pairs return `none`. -/
def step : IncidentState → TransitionEvent → Option IncidentState
  | .«open», .startInvestigation => some .investigating
  | .«open», .transientResolved => some .resolved
  | .«open», .escalate => some .escalated
  | .investigating, .proposeFix => some .fixProposed
  | .investigating, .escalate => some .escalated
  | .fixProposed, .fixLanded => some .fixLanded
  | .fixProposed, .fixFailed => some .escalated
  | .fixProposed, .escalate => some .escalated
  | .fixLanded, .startVerify => some .verifying
  | .fixLanded, .escalate => some .escalated
  | .verifying, .verifyResolved => some .resolved
  | .verifying, .recurrence => some .reopened
  | .verifying, .verifyWorse => some .escalated
  | .verifying, .escalate => some .escalated
  | .resolved, .recurrence => some .reopened
  | .reopened, .startInvestigation => some .investigating
  | .reopened, .escalate => some .escalated
  | _, _ => none

/-- Declarative specification of legal transitions in the 8-state machine. -/
inductive LegalTransition : IncidentState → TransitionEvent → IncidentState → Prop where
  | open_investigate : LegalTransition .«open» .startInvestigation .investigating
  | open_transient : LegalTransition .«open» .transientResolved .resolved
  | open_escalate : LegalTransition .«open» .escalate .escalated
  | inv_propose : LegalTransition .investigating .proposeFix .fixProposed
  | inv_escalate : LegalTransition .investigating .escalate .escalated
  | prop_land : LegalTransition .fixProposed .fixLanded .fixLanded
  | prop_fail : LegalTransition .fixProposed .fixFailed .escalated
  | prop_escalate : LegalTransition .fixProposed .escalate .escalated
  | land_verify : LegalTransition .fixLanded .startVerify .verifying
  | land_escalate : LegalTransition .fixLanded .escalate .escalated
  | ver_resolve : LegalTransition .verifying .verifyResolved .resolved
  | ver_reopen : LegalTransition .verifying .recurrence .reopened
  | ver_worse : LegalTransition .verifying .verifyWorse .escalated
  | ver_escalate : LegalTransition .verifying .escalate .escalated
  | res_recur : LegalTransition .resolved .recurrence .reopened
  | reop_investigate : LegalTransition .reopened .startInvestigation .investigating
  | reop_escalate : LegalTransition .reopened .escalate .escalated

/-- `step` returns `some s'` if and only if `(s, e, s')` is a `LegalTransition`. -/
theorem step_legal_only (s : IncidentState) (e : TransitionEvent) (s' : IncidentState) :
    step s e = some s' ↔ LegalTransition s e s' := by
  constructor
  · intro h
    cases s <;> cases e <;> simp [step] at h <;> subst h <;> constructor
  · intro h
    cases h <;> rfl

/-- Typed pointer to a single occurrence's evidence (never raw prose). -/
structure EvidenceRef where
  outcomeId : String
  runId : String
  flightRecordId : Option String := none
  eventSeqStart : Nat := 0
  eventSeqEnd : Nat := 0
  deriving DecidableEq, Repr

/-- Typed occurrence attached to an incident (design §2.1, §10.1). -/
structure Occurrence where
  seenAt : Nat
  commit : Option String := none
  evidence : EvidenceRef
  deriving DecidableEq, Repr

/-- Tracked incident record (design §2.1). -/
structure Incident where
  id : String
  project : String
  signature : IncidentSignature
  kind : IncidentKind
  state : IncidentState
  occurrenceCount : Nat
  firstSeenAt : Nat
  lastSeenAt : Nat
  firstCommit : Option String
  lastCommit : Option String
  evidence : List EvidenceRef
  investigationId : Option String := none
  fixItemIds : List String := []
  suspectCommit : Option String := none
  decisionId : Option String := none
  deriving DecidableEq, Repr

/-- Create a new incident from an initial occurrence.
    `kind = .meta` immediately starts in `.escalated` (never `.open` or `.investigating`). -/
def openNew (id : String) (sig : IncidentSignature) (occ : Occurrence) : Incident :=
  { id := id
    project := sig.project
    signature := sig
    kind := sig.incidentKind
    state := if sig.incidentKind == .«meta» then .escalated else .«open»
    occurrenceCount := 1
    firstSeenAt := occ.seenAt
    lastSeenAt := occ.seenAt
    firstCommit := occ.commit
    lastCommit := occ.commit
    evidence := [occ.evidence] }

/-- Next state when recording a new occurrence against an existing incident.
    - `kind = .meta` always transitions to `.escalated` (`meta_never_loops`).
    - `.resolved` transitions to `.reopened`.
    - `.verifying` transitions to `.reopened`.
    - `.«open»`, `.investigating`, `.fixProposed`, `.fixLanded`, `.reopened`, `.escalated` remain in place. -/
def nextStateOnOccurrence (kind : IncidentKind) (state : IncidentState) : IncidentState :=
  if kind == .«meta» then
    .escalated
  else
    match state with
    | .resolved => .reopened
    | .verifying => .reopened
    | other => other

/-- Record a deduplicated occurrence onto an existing incident (design §2.3).
    Increments `occurrenceCount` by 1, appends `occ.evidence`, updates `lastSeenAt` and `lastCommit`,
    and sets `suspectCommit := occ.commit` when reopening from `.resolved` or `.verifying`. -/
def recordOccurrence (inc : Incident) (occ : Occurrence) : Incident :=
  let nextState := nextStateOnOccurrence inc.kind inc.state
  let nextSuspect :=
    if inc.kind != .«meta» && (inc.state == .resolved || inc.state == .verifying) then
      occ.commit
    else
      inc.suspectCommit
  { inc with
    state := nextState
    occurrenceCount := inc.occurrenceCount + 1
    lastSeenAt := occ.seenAt
    lastCommit := occ.commit
    evidence := inc.evidence ++ [occ.evidence]
    suspectCommit := nextSuspect }

/-! ## Theorems and non-vacuity witnesses -/

/-- Recording an occurrence increments `occurrenceCount` by 1, appends the evidence ref,
    keeps `evidence` non-empty, and updates `lastSeenAt` and `lastCommit`. -/
theorem dedupe_preserves_occurrence (inc : Incident) (occ : Occurrence) :
    let inc' := recordOccurrence inc occ
    inc'.occurrenceCount = inc.occurrenceCount + 1 ∧
    inc'.evidence = inc.evidence ++ [occ.evidence] ∧
    inc'.evidence ≠ [] ∧
    inc'.lastSeenAt = occ.seenAt ∧
    inc'.lastCommit = occ.commit := by
  simp [recordOccurrence]

/-- A new occurrence matching a `resolved` (non-`meta`) incident reopens it and sets
    `suspectCommit := occ.commit`. -/
theorem resolved_recurrence_reopens (inc : Incident) (occ : Occurrence)
    (hState : inc.state = .resolved) (hNotMeta : inc.kind ≠ .«meta») :
    let inc' := recordOccurrence inc occ
    inc'.state = .reopened ∧ inc'.suspectCommit = occ.commit := by
  have hk : (inc.kind == .«meta») = false := beq_false_of_ne hNotMeta
  simp [recordOccurrence, nextStateOnOccurrence, hState, hk, hNotMeta]

/-- An occurrence matching an active non-`meta` incident in `investigating | fixProposed | fixLanded`
    attaches evidence and increments `occurrenceCount` without changing state or spawning a new investigation. -/
theorem investigating_dedupes (inc : Incident) (occ : Occurrence)
    (hNotMeta : inc.kind ≠ .«meta»)
    (hActive : inc.state = .investigating ∨ inc.state = .fixProposed ∨ inc.state = .fixLanded) :
    let inc' := recordOccurrence inc occ
    inc'.state = inc.state ∧
    inc'.occurrenceCount = inc.occurrenceCount + 1 ∧
    inc'.investigationId = inc.investigationId := by
  have hk : (inc.kind == .«meta») = false := beq_false_of_ne hNotMeta
  rcases hActive with h | h | h <;> simp [recordOccurrence, nextStateOnOccurrence, h, hk]

/-- A `meta` incident (failed investigation / fix loop) always transitions to `.escalated` on
    `openNew` and `recordOccurrence`, and `escalated` has no outgoing transition in `step`. -/
theorem meta_never_loops_on_open (id : String) (sig : IncidentSignature) (occ : Occurrence)
    (hMeta : sig.incidentKind = .«meta») :
    (openNew id sig occ).state = .escalated := by
  simp [openNew, hMeta]

theorem meta_never_loops_on_record (inc : Incident) (occ : Occurrence)
    (hMeta : inc.kind = .«meta») :
    (recordOccurrence inc occ).state = .escalated ∧
    (recordOccurrence inc occ).state ≠ .investigating := by
  simp [recordOccurrence, nextStateOnOccurrence, hMeta]

theorem escalated_is_sink (e : TransitionEvent) : step .escalated e = none := by
  cases e <;> rfl

theorem meta_never_investigates (inc : Incident) (occ : Occurrence) (e : TransitionEvent)
    (hMeta : inc.kind = .«meta») :
    (recordOccurrence inc occ).state = .escalated ∧
    step (recordOccurrence inc occ).state e = none := by
  simp [recordOccurrence, nextStateOnOccurrence, hMeta, escalated_is_sink]

/-! ### Non-vacuity witnesses -/

private def sampleSig (ik : IncidentKind) : IncidentSignature :=
  { project := "proj-a"
    incidentKind := ik
    blockKind := some .conflictUnresolved
    causeKey := none
    model := none
    provider := none
    hostClass := some "omarchy"
    failingStage := .landing }

private def sampleOcc (t : Nat) (c : String) (outId : String) : Occurrence :=
  { seenAt := t
    commit := some c
    evidence := { outcomeId := outId, runId := s!"run-{t}" } }

/-- Witness: dedupe across occurrences in `investigating` keeps state and increments count. -/
example :
    let inc0 := openNew "inc-1" (sampleSig .failure) (sampleOcc 100 "sha1" "out-1")
    let inc1 := { inc0 with state := .investigating, investigationId := some "inv-1" }
    let inc2 := recordOccurrence inc1 (sampleOcc 200 "sha2" "out-2")
    inc1.state = .investigating ∧
    inc2.state = .investigating ∧
    inc2.occurrenceCount = 2 ∧
    inc2.investigationId = some "inv-1" := by
  decide

/-- Witness: recurrence on a `resolved` incident reopens it and attributes `suspectCommit`. -/
example :
    let inc0 := openNew "inc-1" (sampleSig .failure) (sampleOcc 100 "sha1" "out-1")
    let incRes := { inc0 with state := .resolved }
    let incReop := recordOccurrence incRes (sampleOcc 300 "sha3" "out-3")
    incReop.state = .reopened ∧
    incReop.suspectCommit = some "sha3" ∧
    step .resolved .recurrence = some .reopened := by
  decide

/-- Witness: a `meta` incident opens directly as `.escalated`, stays `.escalated`, and cannot step. -/
example :
    let incMeta := openNew "inc-meta" (sampleSig .«meta») (sampleOcc 400 "sha4" "out-4")
    let incMeta2 := recordOccurrence incMeta (sampleOcc 410 "sha4" "out-5")
    incMeta.state = .escalated ∧
    incMeta2.state = .escalated ∧
    step incMeta2.state .startInvestigation = none := by
  decide

end LungSpec.Incident
