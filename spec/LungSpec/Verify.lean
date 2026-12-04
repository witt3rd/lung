import LungSpec.Incident

/-! # LungSpec.Verify: exposure-based post-fix verification (decision 0078 §6; design §6, §10.1)

Models pure, exposure-based verification of a landed self-healing fix without fixed time windows
(`docs/limits.md`): once a proposed fix lands (`fixLanded` -> `verifying`, carrying `fixCommit`
and `imageDigest`), `assess` compares post-fix recurrence against pre-fix exposure from typed
`TelemetryEvent` / `HealthReport` counts using exact integer arithmetic (no floats).

* If `afterOccurrences > 0` and either the post-fix recurrence rate is not strictly lower than the
  pre-fix baseline rate (`afterOccurrences * beforeRuns ≥ beforeOccurrences * afterRuns`, or
  `beforeRuns = 0` / `afterRuns = 0`) OR the Judge confirms the same root cause recurred
  (`sameCauseRecurred = true`): `assess` returns `.reopen fixCommit`, transitioning the incident to
  `.reopened` with `suspectCommit := some fixCommit`.
* If `afterOccurrences = 0` and `afterRuns ≥ beforeRuns` (with `beforeRuns > 0` or Judge confirming
  comparable exposure): `assess` returns `.resolve fixCommit`.
* Otherwise (no recurrences yet and `afterRuns < beforeRuns`, or a lower non-zero rate pending more
  exposure / Judge confirmation): `assess` returns `.continueWatching`.

`applyAssessment` applies the `VerifyVerdict` to an `Incident` via `Incident.step`, attributing
`fixCommit` on resolution (`resolvedByCommit := some fixCommit`) or regression
(`suspectCommit := some fixCommit`).

## What is proved (each with a non-vacuity witness)
* `assess_total`: `assess` terminates and yields a `VerifyVerdict` for every input.
* `assess_reopens_on_recurrence`: when `afterOccurrences > 0` and rate is not strictly lower
  (including `afterOccurrences * beforeRuns ≥ beforeOccurrences * afterRuns`) or `sameCauseRecurred`,
  `assess` returns `.reopen exp.fixCommit`.
* `assess_resolves_on_clean_exposure`: when `afterOccurrences = 0`, `beforeRuns > 0`, and
  `beforeRuns ≤ afterRuns`, `assess` returns `.resolve exp.fixCommit`.
* `assess_no_premature_resolve`: when `afterRuns < beforeRuns` (and `recoveryConfirmed = false`),
  `assess` never returns `.resolve` (it returns `.continueWatching` when `afterOccurrences = 0`).
* `applyAssessment_reopen_sets_suspectCommit`: applying `.reopen c` to a `.verifying` incident
  transitions it to `.reopened` and sets `suspectCommit := some c`.
* `applyAssessment_resolve_transitions`: applying `.resolve c` to a `.verifying` incident
  transitions it to `.resolved` and preserves `fixCommit` attribution.

incubating: candidate vbm-self-heal (exposure-based post-fix verification without fixed clocks). -/

namespace LungSpec.Verify

open LungSpec.Incident (Incident IncidentState TransitionEvent step)

/-- Typed pre-fix and post-fix exposure counts from `TelemetryEvent` / `HealthReport` (no floats, no clocks). -/
structure Exposure where
  fixCommit : String
  imageDigest : String := ""
  /-- Number of runs in the same `(project, stage/route)` before `fixCommit`. -/
  beforeRuns : Nat
  /-- Number of occurrences of this `IncidentSignature` before `fixCommit`. -/
  beforeOccurrences : Nat
  /-- Number of runs in the same `(project, stage/route)` after `fixCommit`. -/
  afterRuns : Nat
  /-- Number of occurrences of this `IncidentSignature` after `fixCommit`. -/
  afterOccurrences : Nat
  deriving DecidableEq, Repr

/-- Typed optional Judge signals for ambiguous cases (design §6).
    `none` means Judge was not consulted or unavailable (fail-safe code-only path). -/
structure VerifyJudge where
  /-- Judge confirmed that a post-fix occurrence has the same root cause as the incident. -/
  sameCauseRecurred : Bool := false
  /-- Judge confirmed recovery on sufficient comparable exposure (e.g. when `beforeRuns = 0`). -/
  recoveryConfirmed : Bool := false
  deriving DecidableEq, Repr

/-- Outcome of evaluating post-fix exposure. -/
inductive VerifyVerdict where
  /-- Zero recurrences on at least as much exposure as before: incident is resolved by `fixCommit`. -/
  | resolve (fixCommit : String)
  /-- Signature recurred at non-lower rate or same root cause: reopen and blame `fixCommit`. -/
  | reopen (fixCommit : String)
  /-- Insufficient clean exposure so far: remain in `verifying`. -/
  | continueWatching
  deriving DecidableEq, Repr

/-- Exact integer comparison: is the post-fix recurrence rate strictly lower than the pre-fix rate?
    `K_after / E_after < K_before / E_before` iff `K_after * E_before < K_before * E_after`
    (requiring positive denominators `E_before > 0` and `E_after > 0`). -/
def strictlyLowerRate (exp : Exposure) : Bool :=
  exp.beforeRuns > 0 &&
  exp.afterRuns > 0 &&
  exp.afterOccurrences * exp.beforeRuns < exp.beforeOccurrences * exp.afterRuns

/-- Total, deterministic, exposure-based verification assessment (design §6, §10.1). -/
def assess (exp : Exposure) (judge : VerifyJudge := {}) : VerifyVerdict :=
  if exp.afterOccurrences > 0 then
    if judge.sameCauseRecurred || !strictlyLowerRate exp then
      .reopen exp.fixCommit
    else
      .continueWatching
  else
    if (exp.beforeRuns > 0 && exp.afterRuns ≥ exp.beforeRuns) || judge.recoveryConfirmed then
      .resolve exp.fixCommit
    else
      .continueWatching

/-- Result of applying a `VerifyVerdict` to an `Incident` in `.verifying`. -/
structure VerifyOutcome where
  incident : Incident
  verdict : VerifyVerdict
  attributedCommit : Option String
  deriving DecidableEq, Repr

/-- Apply a `VerifyVerdict` to an `Incident` using `Incident.step`.
    Returns `none` if the incident is not in a state allowing the verdict transition. -/
def applyAssessment (inc : Incident) (exp : Exposure) (judge : VerifyJudge := {}) : Option VerifyOutcome :=
  let verdict := assess exp judge
  match verdict with
  | .resolve c =>
    match step inc.state .verifyResolved with
    | some st' =>
      some { incident := { inc with state := st' }, verdict := verdict, attributedCommit := some c }
    | none => none
  | .reopen c =>
    match step inc.state .recurrence with
    | some st' =>
      some { incident := { inc with state := st', suspectCommit := some c }, verdict := verdict, attributedCommit := some c }
    | none => none
  | .continueWatching =>
    if inc.state == .verifying then
      some { incident := inc, verdict := verdict, attributedCommit := none }
    else
      none

/-! ## Theorems and non-vacuity witnesses -/

/-- `assess` is total over all exposure and judge inputs. -/
theorem assess_total (exp : Exposure) (judge : VerifyJudge) :
    ∃ v : VerifyVerdict, assess exp judge = v :=
  ⟨assess exp judge, rfl⟩

/-- Any post-fix recurrence (`afterOccurrences > 0`) whose rate is not strictly lower than the
    pre-fix rate reopens the incident and attributes `exp.fixCommit`. -/
theorem assess_reopens_on_recurrence (exp : Exposure) (judge : VerifyJudge)
    (hPos : exp.afterOccurrences > 0)
    (hRate : exp.beforeOccurrences * exp.afterRuns ≤ exp.afterOccurrences * exp.beforeRuns) :
    assess exp judge = .reopen exp.fixCommit := by
  have hNotLower : strictlyLowerRate exp = false := by
    simp [strictlyLowerRate]
    intro _ _
    omega
  simp [assess, hPos, hNotLower]

/-- If the Judge confirms the same root cause recurred (`sameCauseRecurred = true`) and
    `afterOccurrences > 0`, `assess` always reopens regardless of exposure counts. -/
theorem assess_reopens_on_confirmed_cause (exp : Exposure) (judge : VerifyJudge)
    (hPos : exp.afterOccurrences > 0)
    (hSame : judge.sameCauseRecurred = true) :
    assess exp judge = .reopen exp.fixCommit := by
  simp [assess, hPos, hSame]

/-- Clean exposure (`afterOccurrences = 0`) at least equal to pre-fix exposure (`beforeRuns > 0`
    and `beforeRuns ≤ afterRuns`) resolves the incident and attributes `exp.fixCommit`. -/
theorem assess_resolves_on_clean_exposure (exp : Exposure) (judge : VerifyJudge)
    (hZero : exp.afterOccurrences = 0)
    (hBefore : exp.beforeRuns > 0)
    (hExp : exp.beforeRuns ≤ exp.afterRuns) :
    assess exp judge = .resolve exp.fixCommit := by
  simp [assess, hZero, hBefore, hExp]

/-- No premature resolution: when `afterRuns < beforeRuns` (and Judge has not confirmed recovery),
    `assess` never returns `.resolve exp.fixCommit`; in particular, with `afterOccurrences = 0` it
    returns `.continueWatching`. -/
theorem assess_no_premature_resolve (exp : Exposure) (judge : VerifyJudge)
    (hLt : exp.afterRuns < exp.beforeRuns)
    (hNoConfirm : judge.recoveryConfirmed = false) :
    assess exp judge ≠ .resolve exp.fixCommit := by
  by_cases hOcc : exp.afterOccurrences > 0
  · by_cases hCond : (judge.sameCauseRecurred || !strictlyLowerRate exp) = true
    · simp [assess, hOcc, hCond]
    · simp [assess, hOcc, hCond]
  · have hZero : exp.afterOccurrences = 0 := by omega
    have hNotGe : ¬ (exp.beforeRuns ≤ exp.afterRuns) := by omega
    simp [assess, hZero, hNotGe, hNoConfirm]

theorem assess_continue_when_insufficient_clean_exposure (exp : Exposure) (judge : VerifyJudge)
    (hZero : exp.afterOccurrences = 0)
    (hLt : exp.afterRuns < exp.beforeRuns)
    (hNoConfirm : judge.recoveryConfirmed = false) :
    assess exp judge = .continueWatching := by
  have hNotGe : ¬ (exp.beforeRuns ≤ exp.afterRuns) := by omega
  simp [assess, hZero, hNotGe, hNoConfirm]

/-- Applying a `.reopen` verdict to a `.verifying` incident transitions it to `.reopened` and sets
    `suspectCommit := some exp.fixCommit`. -/
theorem applyAssessment_reopen_sets_suspectCommit
    (inc : Incident) (exp : Exposure) (judge : VerifyJudge)
    (hVerifying : inc.state = .verifying)
    (hAssess : assess exp judge = .reopen exp.fixCommit) :
    applyAssessment inc exp judge =
      some { incident := { inc with state := .reopened, suspectCommit := some exp.fixCommit }
             verdict := .reopen exp.fixCommit
             attributedCommit := some exp.fixCommit } := by
  simp [applyAssessment, hAssess, hVerifying, step]

/-- Applying a `.resolve` verdict to a `.verifying` incident transitions it to `.resolved` and
    attributes `exp.fixCommit`. -/
theorem applyAssessment_resolve_transitions
    (inc : Incident) (exp : Exposure) (judge : VerifyJudge)
    (hVerifying : inc.state = .verifying)
    (hAssess : assess exp judge = .resolve exp.fixCommit) :
    applyAssessment inc exp judge =
      some { incident := { inc with state := .resolved }
             verdict := .resolve exp.fixCommit
             attributedCommit := some exp.fixCommit } := by
  simp [applyAssessment, hAssess, hVerifying, step]

/-! ### Non-vacuity witnesses (worked cases C1, C3, and premature-watch guard) -/

private def sampleVerifyingInc : Incident :=
  { id := "inc-c1"
    project := "proj-a"
    signature :=
      { project := "proj-a"
        incidentKind := .failure
        blockKind := some .conflictUnresolved
        causeKey := none
        model := none
        provider := none
        hostClass := some "omarchy"
        failingStage := .landing }
    kind := .failure
    state := .verifying
    occurrenceCount := 11
    firstSeenAt := 1000
    lastSeenAt := 2000
    firstCommit := some "c0"
    lastCommit := some "c10"
    evidence := [{ outcomeId := "out-1", runId := "run-1" }]
    fixItemIds := ["fix-1"] }

/-- Witness (C1 resolved): 11 `conflictUnresolved` in 20 runs before fix; 20 clean runs after fix -> `.resolve` and `.resolved`. -/
example :
    let exp : Exposure :=
      { fixCommit := "fix-sha-c1"
        imageDigest := "sha256:abc"
        beforeRuns := 20
        beforeOccurrences := 11
        afterRuns := 20
        afterOccurrences := 0 }
    assess exp = .resolve "fix-sha-c1" ∧
    (applyAssessment sampleVerifyingInc exp).map (fun o => (o.incident.state, o.attributedCommit)) =
      some (.resolved, some "fix-sha-c1") := by
  decide

/-- Witness (C3 reopened): 3 `runFailed` in 10 runs before fix; 2 in 5 runs after fix (higher rate) -> `.reopen` with `suspectCommit`. -/
example :
    let exp : Exposure :=
      { fixCommit := "fix-sha-c3"
        beforeRuns := 10
        beforeOccurrences := 3
        afterRuns := 5
        afterOccurrences := 2 }
    assess exp = .reopen "fix-sha-c3" ∧
    (applyAssessment sampleVerifyingInc exp).map (fun o => (o.incident.state, o.incident.suspectCommit)) =
      some (.reopened, some "fix-sha-c3") := by
  decide

/-- Witness (no premature resolve): 0 recurrences in 10 runs when pre-fix exposure was 20 runs -> `.continueWatching`. -/
example :
    let exp : Exposure :=
      { fixCommit := "fix-sha-c1"
        beforeRuns := 20
        beforeOccurrences := 11
        afterRuns := 10
        afterOccurrences := 0 }
    assess exp = .continueWatching ∧
    (applyAssessment sampleVerifyingInc exp).map (fun o => o.incident.state) = some .verifying := by
  decide

end LungSpec.Verify
