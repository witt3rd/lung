import LeanJson.Compat
import LungSpec.MemoryMeasure
import LungSpec.ShadowGate
/-! # LungSpec.MemoryShadowGate: sequential shadow-gate evaluation over `MemoryMeasure.Tally` (I-20), **unwired**

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` yet,
and leaves `MemoryMeasure.lean` and all `Memory*.lean` / `CoreMain.lean` files untouched.

Implements the **Memory Recall & Retain** shadow gate (`docs/studies/shadow-gates.md` §2):
- Evaluates `MemoryMeasure.Tally` (over `memory.recall_judged` + `memory.helped`) together with
  land-rate / latency non-regression and `memory.cost` allowance against owner-configured
  `MemoryGateFloors` (zero `minSamples` or `minCyclesForUncollected` refused):
  - `futile_uncollected`: `0` shadow records across `≥ minCyclesForUncollected` enabled cycles.
  - `continue_sampling`: `totalSamples < minSamples` (when not uncollected).
  - `decisive_delete`: sample floor met and land-rate regression (`shadowLandPermille < baselineLandPermille`),
    latency regression (`shadowLatencyMs > baselineLatencyMs + maxLatencyRegressionMs`),
    cost over allowance (`memoryCostPico > costAllowancePico`), or non-zero helped signal with
    precision below floor / missed help (`skippedHelped`) above bound.
  - `futile_zero_disagreement`: sample floor met, no land/latency/cost regression, and zero `helped`
    signal (`injectedHelped + skippedHelped = 0`).
  - `decisive_promote`: sample floor met, non-zero `helped` signal, `injectedHelped` precision meets
    `minPrecisionPermille`, `skippedHelped` within `maxSkippedHelpedPermille`, land rate and latency
    non-regressing, and `memoryCostPico ≤ costAllowancePico`.
- Emits a validated 7-part `ImpactCard.DecisionCard` wrapped in a self-addressed
  `ShadowGate.SelfTriggerMessage` with `triggerKind = "memoryShadowDecisive"` whenever decisive
  (silence never approves).

All definitions are pure, total, generic, and free of I/O, clocks, floats, and hardcoded thresholds.

## What is proved (each conditional theorem has a non-vacuity `example` beside it)
- `memoryGateSpec_valid`: `memoryGateSpec.Valid = true`.
- `zero_floor_refused`: zero `minSamples` or `minCyclesForUncollected` is refused with `.zeroFloor`.
- `futile_uncollected_when_no_shadow`: zero shadow records across enough cycles yields `.futile_uncollected`.
- `regression_or_cost_deletes`: land-rate regression, latency regression, or cost over allowance after sample floor yields `.decisive_delete`.
- `futile_zero_helped_detected`: zero `helped` signal after sample floor (with no regression/cost violation) yields `.futile_zero_disagreement`.
- `promote_when_memory_passes`: precision, skipped bound, land rate, latency, and cost met with positive `helped` signal yields `.decisive_promote`.
- `decisive_emits_memory_trigger`: decisive verdicts raise a valid `memoryShadowDecisive` card and self-addressed trigger.
- `continue_emits_no_trigger`: `.continue_sampling` raises `none`.
-/

namespace LungSpec.MemoryShadowGate

open LeanJson.Compat
open LungSpec.Addressing
open LungSpec.ImpactCard
open LungSpec.ImpactKey (isNonEmpty)
open LungSpec.MemoryMeasure
open LungSpec.ShadowGate

/-- Gate metadata for Memory Recall & Retain (`docs/studies/shadow-gates.md` §2). -/
def memoryGateSpec : ShadowGateSpec :=
  { gateId := "memory-recall-retain"
  , triggerKind := "memoryShadowDecisive"
  , recordTypes := "memory.recall_judged + memory.helped + memory.cost + end"
  , promoteAction := "Enable memory and delete LUNG_MEMORY switch"
  , deleteAction := "Delete memory shadow wiring"
  , promoteConsequence := "Judged recall and reflective retain become active; LUNG_MEMORY switch deleted."
  , deleteConsequence := "Memory recall/retain wiring removed; baseline agent runs without memory." }

theorem memoryGateSpec_valid : memoryGateSpec.Valid = true := by decide

/-- Owner-configured floors and bounds for the Memory Recall & Retain shadow gate (data, never hardcoded). -/
structure MemoryGateFloors where
  minSamples              : Nat
  minCyclesForUncollected : Nat
  minPrecisionPermille    : Nat
  maxSkippedHelpedPermille : Nat
  maxLatencyRegressionMs  : Nat
  costAllowancePico       : Nat
  silenceDefault          : SilenceDefault := .wait
  reminderSchedule        : String := "owner-cadence"
  deriving DecidableEq, Repr

/-- Convert `MemoryGateFloors` into generic `ShadowGate.GateFloors`. -/
def MemoryGateFloors.toGateFloors (f : MemoryGateFloors) : GateFloors :=
  { minSamples := f.minSamples
  , minCyclesForUncollected := f.minCyclesForUncollected
  , silenceDefault := f.silenceDefault
  , reminderSchedule := f.reminderSchedule }

/-- Typed input joining `MemoryMeasure.Tally` with land-rate, latency, and `memory.cost` measurements. -/
structure MemoryGateInput where
  tally              : Tally
  shadowRecords      : Nat
  enabledCycles      : Nat
  baselineLandPermille : Nat
  shadowLandPermille : Nat
  baselineLatencyMs  : Nat
  shadowLatencyMs    : Nat
  memoryCostPico     : Nat
  evidenceRefs       : List String := []
  deriving DecidableEq, Repr

/-- Total recall events (`injected + skipped`) in `MemoryMeasure.Tally`. -/
def totalSamples (t : Tally) : Nat :=
  t.injected + t.skipped

/-- Total `helped` signal (`injectedHelped + skippedHelped`) in `MemoryMeasure.Tally`. -/
def helpedSignal (t : Tally) : Nat :=
  t.injectedHelped + t.skippedHelped

/-- Precision check: `injected > 0` and `injectedHelped / injected ≥ minPrecisionPermille / 1000`. -/
def precisionMet (f : MemoryGateFloors) (t : Tally) : Bool :=
  t.injected > 0 && decide (t.injectedHelped * 1000 ≥ f.minPrecisionPermille * t.injected)

/-- Missed-help bound: `skippedHelped / totalSamples ≤ maxSkippedHelpedPermille / 1000`. -/
def skippedHelpedBounded (f : MemoryGateFloors) (t : Tally) : Bool :=
  decide (t.skippedHelped * 1000 ≤ f.maxSkippedHelpedPermille * totalSamples t)

/-- Land rate non-regression: `shadowLandPermille ≥ baselineLandPermille`. -/
def landNonRegressing (inp : MemoryGateInput) : Bool :=
  decide (inp.shadowLandPermille ≥ inp.baselineLandPermille)

/-- Latency non-regression: `shadowLatencyMs ≤ baselineLatencyMs + maxLatencyRegressionMs`. -/
def latencyNonRegressing (f : MemoryGateFloors) (inp : MemoryGateInput) : Bool :=
  decide (inp.shadowLatencyMs ≤ inp.baselineLatencyMs + f.maxLatencyRegressionMs)

/-- Memory cost allowance: `memoryCostPico ≤ costAllowancePico`. -/
def costWithinAllowance (f : MemoryGateFloors) (inp : MemoryGateInput) : Bool :=
  decide (inp.memoryCostPico ≤ f.costAllowancePico)

/-- Project `MemoryGateInput` into generic `ShadowGate.GateMetrics`. -/
def toGateMetrics (f : MemoryGateFloors) (inp : MemoryGateInput) : GateMetrics :=
  let tot := totalSamples inp.tally
  let sig := helpedSignal inp.tally
  let safetyViolations :=
    (if landNonRegressing inp then 0 else 1) +
    (if latencyNonRegressing f inp then 0 else 1) +
    (if costWithinAllowance f inp then 0 else 1)
  let precOk := precisionMet f inp.tally
  let skipOk := skippedHelpedBounded f inp.tally
  let underperforms := decide (sig > 0) && (!precOk || !skipOk)
  let qualityMet := decide (sig > 0) && safetyViolations == 0 && precOk && skipOk
  { totalSamples := tot
  , disagreements := sig
  , shadowRecords := inp.shadowRecords
  , enabledCycles := inp.enabledCycles
  , safetyViolations := safetyViolations
  , qualityMet := qualityMet
  , underperforms := underperforms
  , baselineSummary :=
      "land_permille=" ++ toString inp.baselineLandPermille ++
      ", latency_ms=" ++ toString inp.baselineLatencyMs
  , shadowSummary :=
      "injected_helped=" ++ toString inp.tally.injectedHelped ++ "/" ++ toString inp.tally.injected ++
      ", skipped_helped=" ++ toString inp.tally.skippedHelped ++ "/" ++ toString inp.tally.skipped ++
      ", land_permille=" ++ toString inp.shadowLandPermille ++
      ", latency_ms=" ++ toString inp.shadowLatencyMs ++
      ", cost_pico=" ++ toString inp.memoryCostPico
  , evidenceRefs := inp.evidenceRefs }

/-- Evaluate the Memory Recall & Retain shadow gate against owner-configured `MemoryGateFloors`. -/
def evaluateMemoryGate (f : MemoryGateFloors) (inp : MemoryGateInput) : Except ShadowGate.Refusal GateVerdict :=
  evaluateGate f.toGateFloors (toGateMetrics f inp)

/-- Evaluate the gate and build the self-addressed `memoryShadowDecisive` inbox trigger when decisive. -/
def evaluateAndTrigger (selfIdentity : String) (f : MemoryGateFloors) (inp : MemoryGateInput) :
    Except ShadowGate.Refusal (GateVerdict × Option SelfTriggerMessage) := do
  let m := toGateMetrics f inp
  let v ← evaluateGate f.toGateFloors m
  pure (v, buildTrigger? selfIdentity memoryGateSpec f.toGateFloors m v)

/-! ## Theorems -/

/-- **Zero floor refused**: `minSamples = 0` or `minCyclesForUncollected = 0` is refused. -/
theorem zero_floor_refused (f : MemoryGateFloors) (inp : MemoryGateInput)
    (h : f.minSamples = 0 ∨ f.minCyclesForUncollected = 0) :
    evaluateMemoryGate f inp = .error .zeroFloor :=
  ShadowGate.zero_floor_refused f.toGateFloors _ h

/-- **Uncollected futility**: zero shadow records across `≥ minCyclesForUncollected` cycles yields `.futile_uncollected`. -/
theorem futile_uncollected_when_no_shadow (f : MemoryGateFloors) (inp : MemoryGateInput)
    (hMinS : 0 < f.minSamples) (hMinC : 0 < f.minCyclesForUncollected)
    (hZero : inp.shadowRecords = 0) (hCycles : f.minCyclesForUncollected ≤ inp.enabledCycles) :
    evaluateMemoryGate f inp = .ok .futile_uncollected :=
  ShadowGate.futile_uncollected_detected f.toGateFloors _ hMinS hMinC hZero hCycles

/-- **Regression or cost overrun deletes**: land-rate regression, latency regression, or cost over
allowance after the sample floor (and not uncollected) yields `.decisive_delete`. -/
theorem regression_or_cost_deletes (f : MemoryGateFloors) (inp : MemoryGateInput)
    (hMinS : 0 < f.minSamples) (hMinC : 0 < f.minCyclesForUncollected)
    (hNotUncoll : ¬(inp.shadowRecords = 0 ∧ f.minCyclesForUncollected ≤ inp.enabledCycles))
    (hSamples : f.minSamples ≤ totalSamples inp.tally)
    (hFail : inp.shadowLandPermille < inp.baselineLandPermille ∨
             inp.baselineLatencyMs + f.maxLatencyRegressionMs < inp.shadowLatencyMs ∨
             f.costAllowancePico < inp.memoryCostPico) :
    evaluateMemoryGate f inp = .ok .decisive_delete := by
  have h1 : f.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : f.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hLt : ¬(totalSamples inp.tally < f.minSamples) := Nat.not_lt.mpr hSamples
  have hSafePos : 0 < (toGateMetrics f inp).safetyViolations := by
    simp only [toGateMetrics, landNonRegressing, latencyNonRegressing, costWithinAllowance]
    rcases hFail with hL | hLat | hC
    · have hFalse : decide (inp.shadowLandPermille ≥ inp.baselineLandPermille) = false := by
        simp [Nat.not_le.mpr hL]
      simp [hFalse]; omega
    · have hFalse : decide (inp.shadowLatencyMs ≤ inp.baselineLatencyMs + f.maxLatencyRegressionMs) = false := by
        simp [Nat.not_le.mpr hLat]
      simp [hFalse]; omega
    · have hFalse : decide (inp.memoryCostPico ≤ f.costAllowancePico) = false := by
        simp [Nat.not_le.mpr hC]
      simp [hFalse]
  have hCond : (inp.shadowRecords == 0 && decide (inp.enabledCycles ≥ f.minCyclesForUncollected)) = false := by
    by_cases hs : inp.shadowRecords = 0
    · have hc : ¬(f.minCyclesForUncollected ≤ inp.enabledCycles) := fun hle => hNotUncoll ⟨hs, hle⟩
      simp [hs, hc]
    · simp [hs]
  have hSafeNe : (toGateMetrics f inp).safetyViolations > 0 := hSafePos
  unfold evaluateMemoryGate evaluateGate evaluateVerdict MemoryGateFloors.toGateFloors
  have hmTot : (toGateMetrics f inp).totalSamples = totalSamples inp.tally := rfl
  have hmShad : (toGateMetrics f inp).shadowRecords = inp.shadowRecords := rfl
  have hmCyc : (toGateMetrics f inp).enabledCycles = inp.enabledCycles := rfl
  simp [h1, h2, hmShad, hmCyc, hCond, hmTot, hLt, hSafeNe]

/-- **Zero helped signal futility**: sample floor met with no land/latency/cost regression and zero
`helped` signal (`injectedHelped + skippedHelped = 0`) yields `.futile_zero_disagreement`. -/
theorem futile_zero_helped_detected (f : MemoryGateFloors) (inp : MemoryGateInput)
    (hMinS : 0 < f.minSamples) (hMinC : 0 < f.minCyclesForUncollected)
    (hNotUncoll : ¬(inp.shadowRecords = 0 ∧ f.minCyclesForUncollected ≤ inp.enabledCycles))
    (hSamples : f.minSamples ≤ totalSamples inp.tally)
    (hLand : inp.baselineLandPermille ≤ inp.shadowLandPermille)
    (hLat : inp.shadowLatencyMs ≤ inp.baselineLatencyMs + f.maxLatencyRegressionMs)
    (hCost : inp.memoryCostPico ≤ f.costAllowancePico)
    (hZeroSig : helpedSignal inp.tally = 0) :
    evaluateMemoryGate f inp = .ok .futile_zero_disagreement := by
  have hSafe : (toGateMetrics f inp).safetyViolations = 0 := by
    simp [toGateMetrics, landNonRegressing, latencyNonRegressing, costWithinAllowance, hLand, hLat, hCost]
  have hUnder : (toGateMetrics f inp).underperforms = false := by
    simp [toGateMetrics, hZeroSig]
  exact ShadowGate.futile_zero_disagreement_detected f.toGateFloors (toGateMetrics f inp)
    hMinS hMinC hNotUncoll hSamples hSafe hUnder hZeroSig

/-- **Memory promotion**: sample floor met, positive `helped` signal, precision met, skipped help
bounded, land rate and latency non-regressing, and cost within allowance yields `.decisive_promote`. -/
theorem promote_when_memory_passes (f : MemoryGateFloors) (inp : MemoryGateInput)
    (hMinS : 0 < f.minSamples) (hMinC : 0 < f.minCyclesForUncollected)
    (hNotUncoll : ¬(inp.shadowRecords = 0 ∧ f.minCyclesForUncollected ≤ inp.enabledCycles))
    (hSamples : f.minSamples ≤ totalSamples inp.tally)
    (hSig : 0 < helpedSignal inp.tally)
    (hPrec : precisionMet f inp.tally = true)
    (hSkip : skippedHelpedBounded f inp.tally = true)
    (hLand : inp.baselineLandPermille ≤ inp.shadowLandPermille)
    (hLat : inp.shadowLatencyMs ≤ inp.baselineLatencyMs + f.maxLatencyRegressionMs)
    (hCost : inp.memoryCostPico ≤ f.costAllowancePico) :
    evaluateMemoryGate f inp = .ok .decisive_promote := by
  have h1 : f.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : f.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hLt : ¬(totalSamples inp.tally < f.minSamples) := Nat.not_lt.mpr hSamples
  have hCond : (inp.shadowRecords == 0 && decide (inp.enabledCycles ≥ f.minCyclesForUncollected)) = false := by
    by_cases hs : inp.shadowRecords = 0
    · have hc : ¬(f.minCyclesForUncollected ≤ inp.enabledCycles) := fun hle => hNotUncoll ⟨hs, hle⟩
      simp [hs, hc]
    · simp [hs]
  have hSafe : (toGateMetrics f inp).safetyViolations = 0 := by
    simp [toGateMetrics, landNonRegressing, latencyNonRegressing, costWithinAllowance, hLand, hLat, hCost]
  have hUnder : (toGateMetrics f inp).underperforms = false := by
    simp [toGateMetrics, hPrec, hSkip]
  have hQual : (toGateMetrics f inp).qualityMet = true := by
    simp [toGateMetrics, landNonRegressing, latencyNonRegressing, costWithinAllowance,
      hSig, hPrec, hSkip, hLand, hLat, hCost]
  have hDis : (toGateMetrics f inp).disagreements ≠ 0 := Nat.ne_of_gt hSig
  unfold evaluateMemoryGate evaluateGate evaluateVerdict MemoryGateFloors.toGateFloors
  have hmTot : (toGateMetrics f inp).totalSamples = totalSamples inp.tally := rfl
  have hmShad : (toGateMetrics f inp).shadowRecords = inp.shadowRecords := rfl
  have hmCyc : (toGateMetrics f inp).enabledCycles = inp.enabledCycles := rfl
  have hmDis : (toGateMetrics f inp).disagreements = helpedSignal inp.tally := rfl
  simp [h1, h2, hmShad, hmCyc, hCond, hmTot, hLt, hSafe, hUnder, hQual, hmDis, Nat.ne_of_gt hSig]

/-- **Decisive verdicts raise a valid `memoryShadowDecisive` card and self-addressed trigger**. -/
theorem decisive_emits_memory_trigger (selfId : String) (f : MemoryGateFloors) (inp : MemoryGateInput)
    (v : GateVerdict)
    (hEval : evaluateMemoryGate f inp = .ok v)
    (hDec : v.isDecisive = true)
    (hSelf : isNonEmpty selfId = true) :
    ∃ msg,
      evaluateAndTrigger selfId f inp = .ok (v, some msg) ∧
      msg.triggerKind = "memoryShadowDecisive" ∧
      msg.card.Valid = true ∧
      msg.address.valid = true ∧
      msg.address.to = some selfId ∧
      msg.address.replyTo = none := by
  have hEval' : evaluateGate f.toGateFloors (toGateMetrics f inp) = .ok v := hEval
  obtain ⟨card, msg, _, hCardValid, hTrig, hCardEq, hAddrValid, hTo, hReply⟩ :=
    ShadowGate.decisive_raises_card selfId memoryGateSpec f.toGateFloors
      (toGateMetrics f inp) v hDec memoryGateSpec_valid hSelf
  have hKind : msg.triggerKind = "memoryShadowDecisive" := by
    unfold buildTrigger? at hTrig
    simp [hSelf] at hTrig
    rcases hTrig with ⟨c, _, rfl⟩
    rfl
  refine ⟨msg, ?_, hKind, by simpa [hCardEq] using hCardValid, hAddrValid, hTo, hReply⟩
  show Except.bind (evaluateGate f.toGateFloors (toGateMetrics f inp))
      (fun v' => pure (v', buildTrigger? selfId memoryGateSpec f.toGateFloors (toGateMetrics f inp) v')) = .ok (v, some msg)
  rw [hEval']
  change Except.ok (v, buildTrigger? selfId memoryGateSpec f.toGateFloors (toGateMetrics f inp) v) = .ok (v, some msg)
  rw [hTrig]

/-- **Continue raises no trigger**: `.continue_sampling` produces `none` for the trigger message. -/
theorem continue_emits_no_trigger (selfId : String) (f : MemoryGateFloors) (inp : MemoryGateInput)
    (hEval : evaluateMemoryGate f inp = .ok .continue_sampling) :
    evaluateAndTrigger selfId f inp = .ok (.continue_sampling, none) := by
  have hEval' : evaluateGate f.toGateFloors (toGateMetrics f inp) = .ok .continue_sampling := hEval
  have hNo := (ShadowGate.continue_raises_no_card selfId memoryGateSpec f.toGateFloors
    (toGateMetrics f inp)).2
  show Except.bind (evaluateGate f.toGateFloors (toGateMetrics f inp))
      (fun v' => pure (v', buildTrigger? selfId memoryGateSpec f.toGateFloors (toGateMetrics f inp) v')) = .ok (.continue_sampling, none)
  rw [hEval']
  change Except.ok (GateVerdict.continue_sampling, buildTrigger? selfId memoryGateSpec f.toGateFloors (toGateMetrics f inp) GateVerdict.continue_sampling) = .ok (GateVerdict.continue_sampling, none)
  rw [hNo]

/-! ## Non-vacuity witnesses -/

private def sampleFloors : MemoryGateFloors :=
  { minSamples := 10
  , minCyclesForUncollected := 3
  , minPrecisionPermille := 600
  , maxSkippedHelpedPermille := 200
  , maxLatencyRegressionMs := 500
  , costAllowancePico := 1000000 }

private def samplePromoteInput : MemoryGateInput :=
  { tally := { injected := 8, injectedHelped := 6, injectedNotHelped := 1, injectedUnsettled := 1, skippedHelped := 1, skipped := 4 }
  , shadowRecords := 12
  , enabledCycles := 4
  , baselineLandPermille := 800
  , shadowLandPermille := 850
  , baselineLatencyMs := 1200
  , shadowLatencyMs := 1400
  , memoryCostPico := 500000
  , evidenceRefs := ["mem-recall-1", "mem-end-12"] }

private def sampleRegressionInput : MemoryGateInput :=
  { samplePromoteInput with shadowLandPermille := 700 }

private def sampleZeroHelpedInput : MemoryGateInput :=
  { samplePromoteInput with
    tally := { injected := 8, injectedHelped := 0, injectedNotHelped := 8, injectedUnsettled := 0, skippedHelped := 0, skipped := 4 } }

private def sampleUncollectedInput : MemoryGateInput :=
  { samplePromoteInput with
    tally := Tally.empty
    shadowRecords := 0
    enabledCycles := 3 }

private def sampleContinueInput : MemoryGateInput :=
  { samplePromoteInput with
    tally := { injected := 2, injectedHelped := 2, injectedNotHelped := 0, injectedUnsettled := 0, skippedHelped := 0, skipped := 1 }
    shadowRecords := 3
    enabledCycles := 1 }

/-- Witness for `memoryGateSpec_valid`, `zero_floor_refused`, `futile_uncollected_when_no_shadow`,
`regression_or_cost_deletes`, `futile_zero_helped_detected`, and `promote_when_memory_passes`. -/
example :
    memoryGateSpec.Valid = true ∧
    evaluateMemoryGate { sampleFloors with minSamples := 0 } samplePromoteInput = .error .zeroFloor ∧
    evaluateMemoryGate sampleFloors sampleUncollectedInput = .ok .futile_uncollected ∧
    evaluateMemoryGate sampleFloors sampleRegressionInput = .ok .decisive_delete ∧
    evaluateMemoryGate sampleFloors sampleZeroHelpedInput = .ok .futile_zero_disagreement ∧
    evaluateMemoryGate sampleFloors samplePromoteInput = .ok .decisive_promote ∧
    evaluateMemoryGate sampleFloors sampleContinueInput = .ok .continue_sampling := by
  exact ⟨memoryGateSpec_valid, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness for `decisive_emits_memory_trigger` and `continue_emits_no_trigger`. -/
example :
    (∃ msg,
      evaluateAndTrigger "steward:proj" sampleFloors samplePromoteInput = .ok (.decisive_promote, some msg) ∧
      msg.triggerKind = "memoryShadowDecisive" ∧
      msg.card.Valid = true) ∧
    evaluateAndTrigger "steward:proj" sampleFloors sampleContinueInput = .ok (.continue_sampling, none) := by
  refine ⟨?_, ?_⟩
  · have hEval : evaluateMemoryGate sampleFloors samplePromoteInput = .ok .decisive_promote := rfl
    obtain ⟨msg, hTrig, hKind, hValid, _⟩ :=
      decisive_emits_memory_trigger "steward:proj" sampleFloors samplePromoteInput .decisive_promote hEval rfl (by decide)
    exact ⟨msg, hTrig, hKind, hValid⟩
  · exact continue_emits_no_trigger "steward:proj" sampleFloors sampleContinueInput rfl

end LungSpec.MemoryShadowGate
