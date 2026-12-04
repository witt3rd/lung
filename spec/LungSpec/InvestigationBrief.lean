import LungSpec.Incident
import LungSpec.AutonomyClass

/-! # LungSpec.InvestigationBrief: pure typed investigation brief rendering and `InvestigationOutcome` (decision 0078 §4; design §4, §10.1)

Generates the read-only investigation brief purely from typed data and opaque evidence handles
(`Incident`, `OccurrenceEvidence`, `RecalledMemory`, `AutonomyPolicy`), never from unvalidated prose
or host-local files, and defines the closed three-way `InvestigationOutcome` (`diagnosed`,
`needsOwner`, `inconclusive`).

Nothing here performs I/O, reads prose, truncates, or names a project, host, or person.

## What is proved (each with a non-vacuity witness)
* `render_deterministic`: `render` is a pure deterministic function of `BriefInputs`.
* `render_typed_only`: `render` depends solely on the typed `Incident`, `OccurrenceEvidence` handles,
  `RecalledMemory` handles, and `AutonomyPolicy` data.
* `render_nonempty`: `render` always produces a non-empty brief for any `BriefInputs`.
* `outcome_hasEvidence_iff`: `InvestigationOutcome.hasEvidence` is `true` iff `evidence` is non-empty.

incubating: candidate vbm-self-heal (pure typed investigation brief renderer and outcome). -/

namespace LungSpec.InvestigationBrief

open LungSpec.IncidentSignature (IncidentKind IncidentSignature CauseKey)
open LungSpec.Incident (Incident IncidentState EvidenceRef)
open LungSpec.AutonomyClass (AutonomyPolicy ProposedAction)

/-- Typed pointer to an occurrence's evidence and opaque handles (no raw prose). -/
structure OccurrenceEvidence where
  evidence : EvidenceRef
  journalHandle : Option String := none
  commit : Option String := none
  image : String := ""
  deriving DecidableEq, Repr

/-- Typed reference to a recalled memory note by opaque handle (never raw unvalidated prose). -/
structure RecalledMemory where
  bank : String
  noteId : String
  source : String
  date : String
  textHandle : String
  verified : Bool := false
  deriving DecidableEq, Repr

/-- Pure typed inputs to `render` (decision 0078 §4; design §10.1). -/
structure BriefInputs where
  incident : Incident
  occurrences : List OccurrenceEvidence
  recalledNotes : List RecalledMemory
  policy : AutonomyPolicy
  deriving DecidableEq, Repr

/-- Candidate lesson emitted by a `diagnosed` investigation for reflective retain (`0076`). -/
structure CandidateNote where
  cause : String
  fixPattern : String
  appliesToProject : Bool
  evidence : List EvidenceRef
  deriving DecidableEq, Repr

/-- Closed three-way typed outcome of a read-only investigation (design §4). -/
inductive InvestigationOutcome where
  | diagnosed (cause : String) (evidence : List EvidenceRef) (proposals : List ProposedAction)
      (lesson : Option CandidateNote)
  | needsOwner (question : String) (evidence : List EvidenceRef) (recommendation : String)
  | inconclusive (evidence : List EvidenceRef) (reason : String)
  deriving DecidableEq, Repr

/-- Extract the typed `EvidenceRef` list from any `InvestigationOutcome`. -/
def InvestigationOutcome.evidence : InvestigationOutcome → List EvidenceRef
  | .diagnosed _ ev _ _ => ev
  | .needsOwner _ ev _ => ev
  | .inconclusive ev _ => ev

/-- Whether an `InvestigationOutcome` cites at least one typed `EvidenceRef`. -/
def InvestigationOutcome.hasEvidence (o : InvestigationOutcome) : Bool :=
  !o.evidence.isEmpty

private def optStr : Option String → String
  | some s => s
  | none => "none"

private def renderCauseKey : CauseKey → String
  | .setupStep step code => s!"setupStep({reprStr step},{code})"
  | .badItem => "badItem"
  | .leaseLapsed => "leaseLapsed"
  | .agentFailed kind => s!"agentFailed({reprStr kind})"
  | .commitFailed code => s!"commitFailed({code})"
  | .workerLeftNoReport code => s!"workerLeftNoReport({code})"
  | .orchestratorNoReport code => s!"orchestratorNoReport({code})"
  | .unrecorded => "unrecorded"

/-- Render an `IncidentSignature` from its closed typed fields only. -/
def renderSignature (sig : IncidentSignature) : String :=
  let bk := match sig.blockKind with | some k => k.name | none => "none"
  let ck := match sig.causeKey with | some c => renderCauseKey c | none => "none"
  s!"project={sig.project} kind={sig.incidentKind.name} block={bk} cause={ck} " ++
  s!"model={optStr sig.model} provider={optStr sig.provider} " ++
  s!"hostClass={optStr sig.hostClass} stage={reprStr sig.failingStage}"

/-- Render one `OccurrenceEvidence` handle entry without reading any prose. -/
def renderOccurrence (oe : OccurrenceEvidence) : String :=
  let ev := oe.evidence
  s!"- outcome={ev.outcomeId} run={ev.runId} flight={optStr ev.flightRecordId} " ++
  s!"seq={ev.eventSeqStart}..{ev.eventSeqEnd} journal={optStr oe.journalHandle} " ++
  s!"commit={optStr oe.commit} image={oe.image}"

/-- Render one `RecalledMemory` handle entry. -/
def renderMemory (m : RecalledMemory) : String :=
  s!"- bank={m.bank} note={m.noteId} source={m.source} date={m.date} " ++
  s!"verified={m.verified} handle={m.textHandle}"

/-- Render `AutonomyPolicy` ceilings and path patterns from policy data. -/
def renderPolicy (p : AutonomyPolicy) : String :=
  let prot := if p.protectedPaths.isEmpty then "none" else String.intercalate "," p.protectedPaths
  let gov := if p.governancePaths.isEmpty then "none" else String.intercalate "," p.governancePaths
  s!"protected={prot}
governance={gov}
spendCeilingPico={p.spendCeilingPico}"

/-- **Pure typed brief renderer** (decision 0078 §4; design §4): builds the read-only
    investigation brief exclusively from typed `Incident` fields, `OccurrenceEvidence` handles,
    `RecalledMemory` handles, and `AutonomyPolicy` data. -/
def render (inputs : BriefInputs) : String :=
  let inc := inputs.incident
  let occLines :=
    if inputs.occurrences.isEmpty then "- none"
    else String.intercalate "\n" (inputs.occurrences.map renderOccurrence)
  let memLines :=
    if inputs.recalledNotes.isEmpty then "- none"
    else String.intercalate "\n" (inputs.recalledNotes.map renderMemory)
  s!"# Investigation Brief: {inc.id}\n" ++
  s!"project: {inc.project}\n" ++
  s!"state: {inc.state.name}\n" ++
  s!"occurrences: {inc.occurrenceCount} (first={inc.firstSeenAt}, last={inc.lastSeenAt})\n" ++
  s!"commits: first={optStr inc.firstCommit} last={optStr inc.lastCommit} suspect={optStr inc.suspectCommit}\n" ++
  s!"signature: {renderSignature inc.signature}\n\n" ++
  s!"## Evidence Handles\n{occLines}\n\n" ++
  s!"## Recalled Memory Handles\n{memLines}\n\n" ++
  s!"## Autonomy Policy\n{renderPolicy inputs.policy}\n\n" ++
  "## Contract\n" ++
  "Read-only repository mount. Return one typed InvestigationOutcome: " ++
  "diagnosed | needsOwner | inconclusive."

/-! ## Theorems and non-vacuity witnesses -/

/-- `render` is a pure deterministic function of `BriefInputs`. -/
theorem render_deterministic (a b : BriefInputs) (h : a = b) : render a = render b :=
  congrArg render h

/-- `render` depends solely on the typed `Incident`, `OccurrenceEvidence` handles,
    `RecalledMemory` handles, and `AutonomyPolicy` data. -/
theorem render_typed_only (a b : BriefInputs)
    (hInc : a.incident = b.incident)
    (hOcc : a.occurrences = b.occurrences)
    (hMem : a.recalledNotes = b.recalledNotes)
    (hPol : a.policy = b.policy) :
    render a = render b := by
  cases a; cases b
  simp only at hInc hOcc hMem hPol
  subst hInc; subst hOcc; subst hMem; subst hPol
  rfl

/-- `render` always produces a non-empty brief for any `BriefInputs`. -/
theorem render_nonempty (inputs : BriefInputs) : render inputs ≠ "" := by
  intro h
  unfold render at h
  have h1 := congrArg String.length h
  simp [String.length_append] at h1

/-- `InvestigationOutcome.hasEvidence` holds iff `evidence` is non-empty. -/
theorem outcome_hasEvidence_iff (o : InvestigationOutcome) :
    o.hasEvidence = true ↔ o.evidence ≠ [] := by
  cases o <;> simp [InvestigationOutcome.hasEvidence, InvestigationOutcome.evidence]

/-! ### Non-vacuity witnesses -/

private def sampleSig : IncidentSignature :=
  { project := "proj-a"
    incidentKind := .failure
    blockKind := some .runFailed
    causeKey := some (.agentFailed .provider)
    model := some "m1"
    provider := some "p1"
    hostClass := some "omarchy"
    failingStage := .rounds }

private def sampleEv1 : EvidenceRef :=
  { outcomeId := "out-1", runId := "run-1", flightRecordId := some "fr-1", eventSeqStart := 1, eventSeqEnd := 58 }

private def sampleEv2 : EvidenceRef :=
  { outcomeId := "out-2", runId := "run-2", flightRecordId := some "fr-2", eventSeqStart := 1, eventSeqEnd := 12 }

private def sampleIncident : Incident :=
  { id := "inc-42"
    project := "proj-a"
    signature := sampleSig
    kind := .failure
    state := .investigating
    occurrenceCount := 2
    firstSeenAt := 1000
    lastSeenAt := 2000
    firstCommit := some "sha1"
    lastCommit := some "sha2"
    evidence := [sampleEv1, sampleEv2]
    investigationId := some "inv-42" }

private def sampleInputs : BriefInputs :=
  { incident := sampleIncident
    occurrences :=
      [ { evidence := sampleEv1, journalHandle := some "jnl-1", commit := some "sha1", image := "img-1" }
      , { evidence := sampleEv2, journalHandle := some "jnl-2", commit := some "sha2", image := "img-1" } ]
    recalledNotes :=
      [ { bank := "lung-class-worker", noteId := "n-1", source := "lung:run-0:report", date := "2026-11-22", textHandle := "mem-h1", verified := true } ]
    policy :=
      { protectedPaths := ["scripts/tier1.sh"], governancePaths := ["AGENTS.md"], spendCeilingPico := 5000000000000 } }

/-- Witness: `render` produces a non-empty typed brief from handles without prose. -/
example :
    render sampleInputs ≠ "" ∧
    render sampleInputs = render { sampleInputs with policy := sampleInputs.policy } :=
  ⟨render_nonempty sampleInputs, rfl⟩

/-- Witness: all three `InvestigationOutcome` variants construct valid typed outcomes with evidence semantics. -/
example :
    let d : InvestigationOutcome :=
      .diagnosed "transient TLS read closed request" [sampleEv1, sampleEv2]
        [{ paths := ["impl/Lung/Http.lean"], outsideProject := false, reversible := true,
           touchesSecret := false, touchesGovernance := false, estimatedSpendPico := 100000000000 }]
        (some { cause := "TLS read", fixPattern := "resume on transient error", appliesToProject := false, evidence := [sampleEv1] })
    let n : InvestigationOutcome :=
      .needsOwner "allow outbound fetch in jail?" [sampleEv1] "keep jail offline; prefetch in prepare"
    let i : InvestigationOutcome :=
      .inconclusive [sampleEv1] "missing flight record"
    d.hasEvidence = true ∧ n.hasEvidence = true ∧ i.hasEvidence = true := by
  decide

end LungSpec.InvestigationBrief
