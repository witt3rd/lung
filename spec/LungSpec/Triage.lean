import LungSpec.Incident
import LungSpec.Judge

/-! # LungSpec.Triage: truth table over typed facts and Judge answers (decision 0078 §3; design §3, §10.1)

Determines how to handle an incoming incident occurrence (or anomaly) using **only** typed facts
(`TriageFacts`, `IncidentState`, `IncidentKind`) and typed `Judge` (`noul`) answers (`TriageJudge`),
never reading prose (`reason`, `summary`, `logText`) and never using a hardcoded count threshold like
"investigate on N=3".

Key design invariants (design §3, §10.1):
1. `kind = .meta` (a failed investigation or fix-loop failure) **always** escalates immediately
   (`escalateImmediate`) so a failed investigation never opens a nested investigation.
2. Active in-progress states (`investigating`, `fixProposed`, `fixLanded`, `verifying`) dedupe
   by attaching evidence only (`attachEvidenceOnly`) without spawning a second investigation.
3. A verified memory note with an applicable known fix skips redundant diagnosis
   (`applyOrSuggestKnownFix`).
4. A recurrence on a `resolved` incident reopens and investigates (`reopenAndInvestigate`).
5. A repeat (`occurrenceCount ≥ 2`, or `state = .reopened`) of a non-meta, non-active incident
   **always** opens an investigation (`openInvestigation`), even when the Judge is `unavailable`
   (`.failed` or `.unsettled`).
6. On a first occurrence (`occurrenceCount ≤ 1` in `.open`), we never spend on an investigation for a
   first-time transient infrastructure blip (`isTransientKind = true`, `!alreadyRetried`):
   - if `plausiblyTransient` is `yes` and `isRepeatOrSystemic` is `no`, we `requeueOnceOnly`;
   - if `Judge` is `unavailable` on a `isTransientKind` first occurrence, we fail toward
     `requeueOnceOnly` (without spending on an investigation);
   - if `!isTransientKind` or `isRepeatOrSystemic = yes`, and `worthInvestigating = yes` (or Judge
     is unavailable on a non-transient block), we `openInvestigation`;
   - if a first occurrence is neither transient-requeueable nor worth investigating (e.g.,
     `worthInvestigating = no`), we `attachEvidenceOnly`.

## What is proved (each conditional theorem has a non-vacuity `example` beside it)
* `decide_total`: `decide` is total and deterministic over all inputs.
* `decide_meta_escalates`: `isMeta = true` always yields `.escalateImmediate`.
* `decide_active_dedupes`: active non-`meta` states (`investigating`, `fixProposed`, `fixLanded`,
  `verifying`) always yield `.attachEvidenceOnly`.
* `decide_known_fix_applies`: non-`meta`, non-active incidents with `hasVerifiedMemory = true` and
  `knownFixApplicable = true` yield `.applyOrSuggestKnownFix`.
* `decide_resolved_reopens`: non-`meta` recurrence on `.resolved` (without an applicable known fix)
  always yields `.reopenAndInvestigate`.
* `decide_repeat_always_investigates`: any repeat (`occurrenceCount ≥ 2` or `state = .reopened`)
  of a non-`meta`, non-active, non-`resolved` incident (without an applicable known fix) **always**
  yields `.openInvestigation`, **even when all Judge answers are `.failed` or `.unsettled`**.
* `decide_first_transient_requeues`: a first transient occurrence (`occurrenceCount = 1`,
  `isTransientKind = true`, `alreadyRetried = false`, `state = .open`, non-`meta`, no known fix)
  with `plausiblyTransient = .answer p` (`tri p = .yes`) and `isRepeatOrSystemic = .answer q`
  (`tri q = .no`) yields `.requeueOnceOnly`.
* `decide_first_transient_unavailable_requeues`: when Judge is `.failed` on a first transient
  occurrence, `decide` still yields `.requeueOnceOnly` (never spending on an investigation).
* `decide_first_non_transient_unavailable_investigates`: when Judge is `.failed` on a first
  non-transient occurrence (`isTransientKind = false`), `decide` fails closed toward safety with
  `.openInvestigation`.

incubating: candidate vbm-self-heal (general typed-facts + Judge triage truth table). -/

namespace LungSpec.Triage

open LungSpec.Incident (IncidentState)
open LungSpec.Judge (Judgment Thresholds Tri)

/-- Typed facts computed deterministically from the incident record, occurrence, and memory recall.
    Contains no prose fields (`reason`, `summary`, `logText`). -/
structure TriageFacts where
  incidentState : IncidentState
  occurrenceCount : Nat
  isMeta : Bool
  isTransientKind : Bool
  alreadyRetried : Bool
  hasVerifiedMemory : Bool
  knownFixApplicable : Bool
  deriving DecidableEq, Repr

/-- Typed `Judge` (`noul`) answers for a triage occurrence.
    Every field defaults to `.failed` (fail-closed) when the Judge is unreachable or undecodable. -/
structure TriageJudge where
  isRepeatOrSystemic : Judgment := .failed
  plausiblyTransient : Judgment := .failed
  worthInvestigating : Judgment := .failed
  deriving DecidableEq, Repr

/-- The all-unavailable Judge (fail-closed baseline). -/
def TriageJudge.unavailable : TriageJudge :=
  { isRepeatOrSystemic := .failed
    plausiblyTransient := .failed
    worthInvestigating := .failed }

/-- Outcomes of the `Triage.decide` truth table (design §3, §10.1). -/
inductive TriageDecision where
  | escalateImmediate
  | attachEvidenceOnly
  | applyOrSuggestKnownFix
  | reopenAndInvestigate
  | openInvestigation
  | requeueOnceOnly
  deriving DecidableEq, Repr

def TriageDecision.all : List TriageDecision :=
  [ .escalateImmediate
  , .attachEvidenceOnly
  , .applyOrSuggestKnownFix
  , .reopenAndInvestigate
  , .openInvestigation
  , .requeueOnceOnly ]

def TriageDecision.name : TriageDecision → String
  | .escalateImmediate => "escalateImmediate"
  | .attachEvidenceOnly => "attachEvidenceOnly"
  | .applyOrSuggestKnownFix => "applyOrSuggestKnownFix"
  | .reopenAndInvestigate => "reopenAndInvestigate"
  | .openInvestigation => "openInvestigation"
  | .requeueOnceOnly => "requeueOnceOnly"

def TriageDecision.ofName (s : String) : Option TriageDecision :=
  TriageDecision.all.find? (·.name == s)

theorem TriageDecision.mem_all (d : TriageDecision) : d ∈ TriageDecision.all := by
  cases d <;> simp [TriageDecision.all]

theorem TriageDecision.ofName_name (d : TriageDecision) : TriageDecision.ofName d.name = some d := by
  cases d <;> decide

/-- Band a `Judgment` into `Option Tri`: `.failed` yields `none` (unavailable), `.answer p` yields
    `some (t.tri p)`. -/
def bandOf (t : Thresholds) : Judgment → Option Tri
  | .answer p => some (t.tri p)
  | .failed => none

/-- First-occurrence decision helper when `facts.incidentState = .«open»` (or `.escalated` non-meta)
    and `facts.occurrenceCount ≤ 1`.
    Never spends on an investigation for a first transient occurrence unless the Judge confidently
    flags it as repeat/systemic (`isRepeatOrSystemic = yes`) and `worthInvestigating = yes`. -/
def decideFirstOccurrence (t : Thresholds) (facts : TriageFacts) (judge : TriageJudge) : TriageDecision :=
  let transientEligible := facts.isTransientKind && !facts.alreadyRetried
  match bandOf t judge.isRepeatOrSystemic, bandOf t judge.plausiblyTransient, bandOf t judge.worthInvestigating with
  | some .no, some .yes, _ =>
      if transientEligible then .requeueOnceOnly else .attachEvidenceOnly
  | some .yes, _, some .yes =>
      .openInvestigation
  | some .yes, _, some .no =>
      if transientEligible then .attachEvidenceOnly else .attachEvidenceOnly
  | _, _, some .yes =>
      if transientEligible then .requeueOnceOnly else .openInvestigation
  | _, _, some .no =>
      if transientEligible then .requeueOnceOnly else .attachEvidenceOnly
  | _, _, some .unsettled =>
      if transientEligible then .requeueOnceOnly else .openInvestigation
  | _, _, none =>
      -- Judge unavailable / failed closed: never spend on a first transient occurrence,
      -- and never silently drop a non-transient block.
      if transientEligible then .requeueOnceOnly else .openInvestigation

/-- **Total truth table `Triage.decide`** (decision 0078 §3; design §3).
    Evaluates typed facts first (meta-escalation, active-incident dedupe, verified memory fix,
    resolved-recurrence reopen, repeat-always-investigates), then consults `TriageJudge` only on
    first occurrences. -/
def decide (t : Thresholds) (facts : TriageFacts) (judge : TriageJudge) : TriageDecision :=
  if facts.isMeta then
    .escalateImmediate
  else if facts.incidentState.isActiveWork then
    .attachEvidenceOnly
  else if facts.hasVerifiedMemory && facts.knownFixApplicable then
    .applyOrSuggestKnownFix
  else if facts.incidentState == .resolved then
    .reopenAndInvestigate
  else if facts.incidentState == .reopened || facts.occurrenceCount ≥ 2 then
    .openInvestigation
  else
    decideFirstOccurrence t facts judge

/-! ## Theorems and non-vacuity witnesses -/

/-- `decide` is total and deterministic over all `Thresholds`, `TriageFacts`, and `TriageJudge`. -/
theorem decide_total (t : Thresholds) (facts : TriageFacts) (judge : TriageJudge) :
    ∃ d : TriageDecision, decide t facts judge = d :=
  ⟨decide t facts judge, rfl⟩

/-- `isMeta = true` always escalates immediately, never opening an investigation. -/
theorem decide_meta_escalates (t : Thresholds) (facts : TriageFacts) (judge : TriageJudge)
    (hMeta : facts.isMeta = true) :
    decide t facts judge = .escalateImmediate := by
  simp [decide, hMeta]

/-- An active non-`meta` incident (`investigating | fixProposed | fixLanded | verifying`) always
    dedupes by attaching evidence only. -/
theorem decide_active_dedupes (t : Thresholds) (facts : TriageFacts) (judge : TriageJudge)
    (hNotMeta : facts.isMeta = false)
    (hActive : facts.incidentState.isActiveWork = true) :
    decide t facts judge = .attachEvidenceOnly := by
  simp [decide, hNotMeta, hActive]

/-- A non-`meta`, non-active incident with verified memory and an applicable known fix always
    yields `.applyOrSuggestKnownFix`. -/
theorem decide_known_fix_applies (t : Thresholds) (facts : TriageFacts) (judge : TriageJudge)
    (hNotMeta : facts.isMeta = false)
    (hNotActive : facts.incidentState.isActiveWork = false)
    (hMem : facts.hasVerifiedMemory = true)
    (hFix : facts.knownFixApplicable = true) :
    decide t facts judge = .applyOrSuggestKnownFix := by
  simp [decide, hNotMeta, hNotActive, hMem, hFix]

/-- A recurrence on a `resolved` non-`meta` incident (without an applicable known fix) always
    reopens and investigates. -/
theorem decide_resolved_reopens (t : Thresholds) (facts : TriageFacts) (judge : TriageJudge)
    (hNotMeta : facts.isMeta = false)
    (hResolved : facts.incidentState = .resolved)
    (hNoFix : (facts.hasVerifiedMemory && facts.knownFixApplicable) = false) :
    decide t facts judge = .reopenAndInvestigate := by
  simp [decide, hNotMeta, hResolved, IncidentState.isActiveWork, hNoFix]

/-- **Repeat always investigates**: any repeat (`occurrenceCount ≥ 2` or `incidentState = .reopened`)
    of a non-`meta`, non-active, non-`resolved` incident (without an applicable known fix) **always**
    opens an investigation, regardless of `TriageJudge` (even when `Judge` is `.unavailable`). -/
theorem decide_repeat_always_investigates (t : Thresholds) (facts : TriageFacts) (judge : TriageJudge)
    (hNotMeta : facts.isMeta = false)
    (hNotActive : facts.incidentState.isActiveWork = false)
    (hNotResolved : facts.incidentState ≠ .resolved)
    (hNoFix : (facts.hasVerifiedMemory && facts.knownFixApplicable) = false)
    (hRepeat : facts.incidentState = .reopened ∨ facts.occurrenceCount ≥ 2) :
    decide t facts judge = .openInvestigation := by
  have hResFalse : (facts.incidentState == .resolved) = false := beq_false_of_ne hNotResolved
  rcases hRepeat with hReop | hCount
  · simp [decide, hNotMeta, hNoFix, hReop, IncidentState.isActiveWork]
  · simp [decide, hNotMeta, hNotActive, hNoFix, hResFalse, hCount]

/-- A first transient occurrence (`occurrenceCount = 1`, `state = .open`, `isTransientKind = true`,
    `alreadyRetried = false`, non-`meta`, no known fix) where Judge answers `plausiblyTransient = yes`
    and `isRepeatOrSystemic = no` yields `.requeueOnceOnly` (never spending on an investigation). -/
theorem decide_first_transient_requeues (t : Thresholds) (facts : TriageFacts) (judge : TriageJudge)
    (hNotMeta : facts.isMeta = false)
    (hOpen : facts.incidentState = .«open»)
    (hCount : facts.occurrenceCount = 1)
    (hNoFix : (facts.hasVerifiedMemory && facts.knownFixApplicable) = false)
    (hTrans : facts.isTransientKind = true)
    (hNotRetried : facts.alreadyRetried = false)
    {p q : Nat}
    (hSys : judge.isRepeatOrSystemic = .answer q) (hSysNo : t.tri q = .no)
    (hPlaus : judge.plausiblyTransient = .answer p) (hPlausYes : t.tri p = .yes) :
    decide t facts judge = .requeueOnceOnly := by
  simp [decide, decideFirstOccurrence, bandOf, hNotMeta, hOpen, hCount, IncidentState.isActiveWork,
    hNoFix, hTrans, hNotRetried, hSys, hSysNo, hPlaus, hPlausYes]

/-- When Judge is completely `.unavailable` on a first transient occurrence, `decide` still yields
    `.requeueOnceOnly` (never spending on an investigation). -/
theorem decide_first_transient_unavailable_requeues (t : Thresholds) (facts : TriageFacts)
    (hNotMeta : facts.isMeta = false)
    (hOpen : facts.incidentState = .«open»)
    (hCount : facts.occurrenceCount = 1)
    (hNoFix : (facts.hasVerifiedMemory && facts.knownFixApplicable) = false)
    (hTrans : facts.isTransientKind = true)
    (hNotRetried : facts.alreadyRetried = false) :
    decide t facts .unavailable = .requeueOnceOnly := by
  simp [decide, decideFirstOccurrence, bandOf, TriageJudge.unavailable, hNotMeta, hOpen, hCount,
    IncidentState.isActiveWork, hNoFix, hTrans, hNotRetried]

/-- When Judge is `.unavailable` on a first **non-transient** occurrence (`isTransientKind = false`),
    `decide` fails closed toward safety with `.openInvestigation`. -/
theorem decide_first_non_transient_unavailable_investigates (t : Thresholds) (facts : TriageFacts)
    (hNotMeta : facts.isMeta = false)
    (hOpen : facts.incidentState = .«open»)
    (hCount : facts.occurrenceCount = 1)
    (hNoFix : (facts.hasVerifiedMemory && facts.knownFixApplicable) = false)
    (hNotTrans : facts.isTransientKind = false) :
    decide t facts .unavailable = .openInvestigation := by
  simp [decide, decideFirstOccurrence, bandOf, TriageJudge.unavailable, hNotMeta, hOpen, hCount,
    IncidentState.isActiveWork, hNoFix, hNotTrans]

/-! ### Non-vacuity witnesses -/

private def baseFirstTransient : TriageFacts :=
  { incidentState := .«open»
    occurrenceCount := 1
    isMeta := false
    isTransientKind := true
    alreadyRetried := false
    hasVerifiedMemory := false
    knownFixApplicable := false }

private def baseFirstNonTransient : TriageFacts :=
  { baseFirstTransient with isTransientKind := false }

/-- Witness (C3, item 1): 1st `runFailed: provider` with Judge `plausiblyTransient = yes, isRepeatOrSystemic = no`
    -> `requeueOnceOnly`. -/
example :
    decide Thresholds.default baseFirstTransient
      { isRepeatOrSystemic := .answer 100
        plausiblyTransient := .answer 900
        worthInvestigating := .answer 200 } = .requeueOnceOnly := by
  decide +kernel

/-- Witness (C3, item 1, Judge unavailable): 1st transient occurrence with `.unavailable` Judge
    -> `requeueOnceOnly`. -/
example :
    decide Thresholds.default baseFirstTransient .unavailable = .requeueOnceOnly := by
  decide +kernel

/-- Witness (C3, item 2): 2nd occurrence (`occurrenceCount = 2`) -> `openInvestigation`, even with
    `.unavailable` Judge. -/
example :
    decide Thresholds.default { baseFirstTransient with occurrenceCount := 2 } .unavailable =
      .openInvestigation := by
  decide +kernel

/-- Witness (C3, items 3–30): active `investigating` incident -> `attachEvidenceOnly`. -/
example :
    decide Thresholds.default
      { baseFirstTransient with incidentState := .investigating, occurrenceCount := 3 }
      .unavailable = .attachEvidenceOnly := by
  decide +kernel

/-- Witness (C2): 1st `providerStall` (`isTransientKind = false`, `isRepeatOrSystemic = yes`,
    `worthInvestigating = yes`) -> `openInvestigation`. -/
example :
    decide Thresholds.default baseFirstNonTransient
      { isRepeatOrSystemic := .answer 850
        plausiblyTransient := .answer 150
        worthInvestigating := .answer 900 } = .openInvestigation := by
  decide +kernel

/-- Witness (1st non-transient, Judge unavailable): fails closed to `openInvestigation`. -/
example :
    decide Thresholds.default baseFirstNonTransient .unavailable = .openInvestigation := by
  decide +kernel

/-- Witness (`resolved` recurrence): reopens and investigates. -/
example :
    decide Thresholds.default
      { baseFirstTransient with incidentState := .resolved, occurrenceCount := 2 }
      .unavailable = .reopenAndInvestigate := by
  decide +kernel

/-- Witness (`hasVerifiedMemory && knownFixApplicable`): skips diagnosis via `applyOrSuggestKnownFix`. -/
example :
    decide Thresholds.default
      { baseFirstTransient with hasVerifiedMemory := true, knownFixApplicable := true }
      .unavailable = .applyOrSuggestKnownFix := by
  decide +kernel

/-- Witness (`isMeta = true`): always escalates immediately, never opens a nested investigation. -/
example :
    decide Thresholds.default
      { baseFirstTransient with isMeta := true, occurrenceCount := 2 }
      { isRepeatOrSystemic := .answer 900
        plausiblyTransient := .answer 100
        worthInvestigating := .answer 900 } = .escalateImmediate := by
  decide +kernel

end LungSpec.Triage
