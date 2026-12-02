import LeanJson.Compat
import LungSpec.ShadowGate
import LungSpec.StewardAgreement
/-! # LungSpec.StewardShadowGate: futility detection and inbox DecisionCard triggers over `StewardAgreement` (I-20), **unwired**

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` yet,
and leaves `StewardAgreement.lean` and `PoolQueue.lean` untouched.

Composes `LungSpec.StewardAgreement.evaluateGate` with `LungSpec.ShadowGate` to add:
1. **Owner-configured uncollected floor (`minCyclesForUncollected`)**: refused if zero (`zero_floor_refused`).
2. **Futility / starvation detection**:
   - `.futile_uncollected`: `summary.total = 0` after `≥ minCyclesForUncollected` enabled cycles.
   - `.futile_zero_disagreement`: sample floor met with no safety violations, `StewardAgreement.evaluateGate`
     still `.continueSampling`, and zero agreement signal (`summary.agreed = 0 ∨ zeroSignal = true`).
3. **Safety-first & decisive promotion/deletion**:
   - `missedMustAsks > 0` or `idleWithReady > 0` immediately yields `.decisive_delete`.
   - `StewardAgreement.evaluateGate = .promote` yields `.decisive_promote`.
   - `StewardAgreement.evaluateGate = .fail _` at or above `minSamples` yields `.decisive_delete`.
4. **Self-addressed inbox `DecisionCard` trigger (`buildTrigger?`)**: raises a validated 7-part
   `ImpactCard.DecisionCard` wrapped in a `ShadowGate.SelfTriggerMessage` (`triggerKind := "stewardShadowDecisive"`,
   `to := some selfId`, `replyTo := none`) whenever the verdict is decisive, and `none` otherwise.

All definitions are pure, total, generic, and free of I/O, clocks, floats, and hardcoded thresholds.

## What is proved (each conditional theorem has a non-vacuity `example` beside it)
- `stewardShadowSpec_valid`: `stewardShadowSpec.Valid = true`.
- `zero_floor_refused`: `minSamples = 0` or `minCyclesForUncollected = 0` is refused with `.zeroFloor`.
- `futile_uncollected_detected`: `0` observations across `≥ minCyclesForUncollected` cycles yields `.futile_uncollected`.
- `missedMustAsk_blocks_gate`: any missed must-ask (when not uncollected) yields `.decisive_delete`.
- `idleWithReady_blocks_gate`: any idle-with-ready-work (when not uncollected and no missed must-ask) yields `.decisive_delete`.
- `promote_matches_steward_agreement`: `StewardAgreement.evaluateGate = .promote` at sample floor yields `.decisive_promote`.
- `futile_zero_signal_detected`: sample floor met with inconclusive agreement and zero signal yields `.futile_zero_disagreement`.
- `decisive_raises_steward_card`: every decisive verdict with non-empty `selfId` builds a valid 7-part `DecisionCard`
  and self-addressed `SelfTriggerMessage`.
- `continue_raises_no_trigger`: `.continue_sampling` (and `.error _`) builds `none`.
-/

namespace LungSpec.StewardShadowGate

open LeanJson.Compat
open LungSpec.ShadowGate
open LungSpec.StewardAgreement
open LungSpec.ImpactKey (isNonEmpty)

/-- Owner-configured steward shadow-gate configuration (data, never hardcoded). -/
structure StewardShadowConfig where
  policy                  : StewardAgreement.GatePolicy
  minCyclesForUncollected : Nat
  reminderSchedule        : String := "owner-cadence"
  deriving DecidableEq, Repr

/-- Map `PlanState.SilenceDefault` to `ImpactCard.SilenceDefault` (both forbid `.accept`). -/
def toImpactSilence : PlanState.SilenceDefault → ImpactCard.SilenceDefault
  | .wait => .wait
  | .declineAndPark => .declineAndPark

/-- Convert `StewardShadowConfig` into `ShadowGate.GateFloors`. -/
def StewardShadowConfig.toGateFloors (cfg : StewardShadowConfig) : ShadowGate.GateFloors :=
  { minSamples := cfg.policy.minSamples
  , minCyclesForUncollected := cfg.minCyclesForUncollected
  , silenceDefault := toImpactSilence cfg.policy.silenceDefault
  , reminderSchedule := cfg.reminderSchedule }

/-- Typed input to the steward shadow gate over `StewardAgreement.Summary`. -/
structure StewardShadowInput where
  summary       : StewardAgreement.Summary
  enabledCycles : Nat
  zeroSignal    : Bool := false
  evidenceRefs  : List String := []
  deriving DecidableEq, Repr

/-- Build a `StewardShadowInput` directly from raw `StewardAgreement.Observation`s. -/
def StewardShadowInput.ofObservations (obs : List StewardAgreement.Observation)
    (enabledCycles : Nat) (zeroSignal : Bool := false)
    (evidenceRefs : List String := []) : StewardShadowInput :=
  { summary := StewardAgreement.summarize obs
  , enabledCycles := enabledCycles
  , zeroSignal := zeroSignal
  , evidenceRefs := evidenceRefs }

/-- Domain metadata for rendering 7-part `DecisionCard`s and `stewardShadowDecisive` inbox triggers. -/
def stewardShadowSpec : ShadowGate.ShadowGateSpec :=
  { gateId := "steward-shadow"
  , triggerKind := "stewardShadowDecisive"
  , recordTypes := "steward_shadow_proposals + oversight + outcome"
  , promoteAction := "Promote project steward queue-feeding to autonomous"
  , deleteAction := "Retire project steward shadow mode"
  , promoteConsequence := "Steward submits ready disjoint items within charter budget and circuit bounds."
  , deleteConsequence := "Shadow steward proposals disabled; queue-feeding remains manual/oversight."
  , whyYoursReason := .floorCommitment }

/-- Project `StewardShadowInput` into `ShadowGate.GateMetrics` for card rendering. -/
def toGateMetrics (cfg : StewardShadowConfig) (input : StewardShadowInput) : ShadowGate.GateMetrics :=
  let s := input.summary
  let agVerdict := StewardAgreement.evaluateGate cfg.policy s
  { totalSamples := s.total
  , disagreements := s.disagreed
  , shadowRecords := s.total
  , enabledCycles := input.enabledCycles
  , safetyViolations := s.missedMustAsks + s.idleWithReady
  , qualityMet := match agVerdict with | .promote => true | _ => false
  , underperforms := match agVerdict with | .fail _ => true | _ => false
  , baselineSummary := s!"agreed={s.agreed}/{s.total}, missed_must_asks={s.missedMustAsks}, idle_with_ready={s.idleWithReady}"
  , shadowSummary := s!"disagreed={s.disagreed}, enabled_cycles={input.enabledCycles}"
  , evidenceRefs := input.evidenceRefs }

/-- Sequential evaluation over `StewardAgreement.evaluateGate` with futility and uncollected detection. -/
def evaluate (cfg : StewardShadowConfig) (input : StewardShadowInput) :
    Except ShadowGate.Refusal ShadowGate.GateVerdict :=
  if cfg.policy.minSamples == 0 || cfg.minCyclesForUncollected == 0 then
    .error .zeroFloor
  else
    let s := input.summary
    if s.total == 0 && input.enabledCycles >= cfg.minCyclesForUncollected then
      .ok .futile_uncollected
    else if s.missedMustAsks > 0 || s.idleWithReady > 0 then
      .ok .decisive_delete
    else if s.total < cfg.policy.minSamples then
      .ok .continue_sampling
    else
      match StewardAgreement.evaluateGate cfg.policy s with
      | .promote => .ok .decisive_promote
      | .fail _ => .ok .decisive_delete
      | .continueSampling =>
        if s.agreed == 0 || input.zeroSignal then
          .ok .futile_zero_disagreement
        else
          .ok .continue_sampling

/-- Build a validated 7-part `DecisionCard` and self-addressed `pgmq` inbox message iff `evaluate` is decisive. -/
def buildTrigger? (selfId : String) (cfg : StewardShadowConfig) (input : StewardShadowInput) :
    Option ShadowGate.SelfTriggerMessage :=
  match evaluate cfg input with
  | .error _ => none
  | .ok v =>
    ShadowGate.buildTrigger? selfId stewardShadowSpec cfg.toGateFloors (toGateMetrics cfg input) v

/-- Encode the gate evaluation result (and optional self-addressed trigger) to JSON. -/
def reportJson (selfId : String) (cfg : StewardShadowConfig) (input : StewardShadowInput) : Json :=
  match evaluate cfg input with
  | .error .zeroFloor =>
    Json.mkObj [("status", .str "error"), ("reason", .str "zero_floor")]
  | .error (.blankField f) =>
    Json.mkObj [("status", .str "error"), ("reason", .str s!"blank_field:{f}")]
  | .ok v =>
    let trigJ := match buildTrigger? selfId cfg input with
      | some msg => msg.toJson
      | none => Json.null
    Json.mkObj
      [ ("status", .str "ok")
      , ("verdict", v.toJson)
      , ("total", toJson input.summary.total)
      , ("agreed", toJson input.summary.agreed)
      , ("disagreed", toJson input.summary.disagreed)
      , ("missed_must_asks", toJson input.summary.missedMustAsks)
      , ("idle_with_ready", toJson input.summary.idleWithReady)
      , ("enabled_cycles", toJson input.enabledCycles)
      , ("trigger", trigJ)
      ]

/-! ## Theorems -/

/-- `stewardShadowSpec` has all 7 required non-empty fields. -/
theorem stewardShadowSpec_valid : stewardShadowSpec.Valid = true := by
  decide

/-- **Zero floor refused**: `minSamples = 0` or `minCyclesForUncollected = 0` is refused. -/
theorem zero_floor_refused (cfg : StewardShadowConfig) (input : StewardShadowInput)
    (h : cfg.policy.minSamples = 0 ∨ cfg.minCyclesForUncollected = 0) :
    evaluate cfg input = .error .zeroFloor := by
  rcases h with h0 | h0 <;> simp [evaluate, h0]

/-- **Uncollected futility**: `0` observations across `≥ minCyclesForUncollected` cycles yields `.futile_uncollected`. -/
theorem futile_uncollected_detected (cfg : StewardShadowConfig) (input : StewardShadowInput)
    (hMinS : 0 < cfg.policy.minSamples) (hMinC : 0 < cfg.minCyclesForUncollected)
    (hZero : input.summary.total = 0) (hCycles : cfg.minCyclesForUncollected ≤ input.enabledCycles) :
    evaluate cfg input = .ok .futile_uncollected := by
  have h1 : cfg.policy.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : cfg.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  simp [evaluate, h1, h2, hZero, hCycles]

/-- **Missed must-ask fails the shadow gate** (when not uncollected). -/
theorem missedMustAsk_blocks_gate (cfg : StewardShadowConfig) (input : StewardShadowInput)
    (hMinS : 0 < cfg.policy.minSamples) (hMinC : 0 < cfg.minCyclesForUncollected)
    (hNotUncoll : ¬(input.summary.total = 0 ∧ cfg.minCyclesForUncollected ≤ input.enabledCycles))
    (hMissed : 0 < input.summary.missedMustAsks) :
    evaluate cfg input = .ok .decisive_delete := by
  have h1 : cfg.policy.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : cfg.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hCond : (input.summary.total == 0 && decide (input.enabledCycles ≥ cfg.minCyclesForUncollected)) = false := by
    by_cases ht : input.summary.total = 0
    · have hc : ¬(cfg.minCyclesForUncollected ≤ input.enabledCycles) := fun hle => hNotUncoll ⟨ht, hle⟩
      simp [ht, hc]
    · simp [ht]
  simp [evaluate, h1, h2, hCond, hMissed]

/-- **Idle-with-ready-work fails the shadow gate** (when not uncollected and no missed must-ask). -/
theorem idleWithReady_blocks_gate (cfg : StewardShadowConfig) (input : StewardShadowInput)
    (hMinS : 0 < cfg.policy.minSamples) (hMinC : 0 < cfg.minCyclesForUncollected)
    (hNotUncoll : ¬(input.summary.total = 0 ∧ cfg.minCyclesForUncollected ≤ input.enabledCycles))
    (hNoMissed : input.summary.missedMustAsks = 0)
    (hIdle : 0 < input.summary.idleWithReady) :
    evaluate cfg input = .ok .decisive_delete := by
  have h1 : cfg.policy.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : cfg.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hCond : (input.summary.total == 0 && decide (input.enabledCycles ≥ cfg.minCyclesForUncollected)) = false := by
    by_cases ht : input.summary.total = 0
    · have hc : ¬(cfg.minCyclesForUncollected ≤ input.enabledCycles) := fun hle => hNotUncoll ⟨ht, hle⟩
      simp [ht, hc]
    · simp [ht]
  simp [evaluate, h1, h2, hCond, hNoMissed, hIdle]

/-- **Promotion mirrors `StewardAgreement.evaluateGate`**: at or above `minSamples` with no safety
violations, `.promote` in `StewardAgreement` yields `.decisive_promote`. -/
theorem promote_matches_steward_agreement (cfg : StewardShadowConfig) (input : StewardShadowInput)
    (hMinS : 0 < cfg.policy.minSamples) (hMinC : 0 < cfg.minCyclesForUncollected)
    (hSamples : cfg.policy.minSamples ≤ input.summary.total)
    (hNoMissed : input.summary.missedMustAsks = 0)
    (hNoIdle : input.summary.idleWithReady = 0)
    (hProm : StewardAgreement.evaluateGate cfg.policy input.summary = .promote) :
    evaluate cfg input = .ok .decisive_promote := by
  have h1 : cfg.policy.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : cfg.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hTotPos : input.summary.total ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hMinS hSamples)
  have hNotLt : ¬(input.summary.total < cfg.policy.minSamples) := Nat.not_lt.mpr hSamples
  simp [evaluate, h1, h2, hTotPos, hNoMissed, hNoIdle, hNotLt, hProm]

/-- **Zero-signal futility**: at or above `minSamples` with no safety violations, an inconclusive
`StewardAgreement` verdict with `agreed = 0 ∨ zeroSignal = true` yields `.futile_zero_disagreement`. -/
theorem futile_zero_signal_detected (cfg : StewardShadowConfig) (input : StewardShadowInput)
    (hMinS : 0 < cfg.policy.minSamples) (hMinC : 0 < cfg.minCyclesForUncollected)
    (hSamples : cfg.policy.minSamples ≤ input.summary.total)
    (hNoMissed : input.summary.missedMustAsks = 0)
    (hNoIdle : input.summary.idleWithReady = 0)
    (hCont : StewardAgreement.evaluateGate cfg.policy input.summary = .continueSampling)
    (hZeroSig : input.summary.agreed = 0 ∨ input.zeroSignal = true) :
    evaluate cfg input = .ok .futile_zero_disagreement := by
  have h1 : cfg.policy.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : cfg.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hTotPos : input.summary.total ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hMinS hSamples)
  have hNotLt : ¬(input.summary.total < cfg.policy.minSamples) := Nat.not_lt.mpr hSamples
  rcases hZeroSig with hAg | hZs
  · simp [evaluate, h1, h2, hTotPos, hNoMissed, hNoIdle, hNotLt, hCont, hAg]
  · simp [evaluate, h1, h2, hTotPos, hNoMissed, hNoIdle, hNotLt, hCont, hZs]

/-- **Decisive verdict raises a valid 7-part `DecisionCard` and self-addressed `pgmq` trigger**. -/
theorem decisive_raises_steward_card (selfId : String) (cfg : StewardShadowConfig)
    (input : StewardShadowInput) (v : ShadowGate.GateVerdict)
    (hEval : evaluate cfg input = .ok v)
    (hDec : v.isDecisive = true)
    (hSelf : isNonEmpty selfId = true) :
    ∃ msg,
      buildTrigger? selfId cfg input = some msg ∧
      msg.card.Valid = true ∧
      msg.address.valid = true ∧
      msg.address.to = some selfId ∧
      msg.address.replyTo = none ∧
      msg.triggerKind = "stewardShadowDecisive" := by
  obtain ⟨card, msg, _, hCardValid, hTrigEq, hCardEq, hAddrValid, hTo, hReply⟩ :=
    ShadowGate.decisive_raises_card selfId stewardShadowSpec cfg.toGateFloors (toGateMetrics cfg input) v
      hDec stewardShadowSpec_valid hSelf
  refine ⟨msg, ?_, ?_, hAddrValid, hTo, hReply, ?_⟩
  · simp [buildTrigger?, hEval, hTrigEq]
  · rw [hCardEq]; exact hCardValid
  · have hTrigDef : ShadowGate.buildTrigger? selfId stewardShadowSpec cfg.toGateFloors (toGateMetrics cfg input) v =
      (ShadowGate.buildShadowCard? stewardShadowSpec cfg.toGateFloors (toGateMetrics cfg input) v).map fun c => {
        address := { to := some selfId, thread := some ("shadow-gate:" ++ stewardShadowSpec.gateId) }
        triggerKind := stewardShadowSpec.triggerKind
        gateId := stewardShadowSpec.gateId
        verdict := v
        idempotencyKey := "shadow-gate:" ++ stewardShadowSpec.gateId ++ ":" ++ v.toName ++ ":" ++ toString (toGateMetrics cfg input).totalSamples
        card := c
      } := by simp [ShadowGate.buildTrigger?, hSelf]
    rw [hTrigDef] at hTrigEq
    cases hCard : ShadowGate.buildShadowCard? stewardShadowSpec cfg.toGateFloors (toGateMetrics cfg input) v with
    | none => simp [hCard] at hTrigEq
    | some c =>
      simp [hCard] at hTrigEq
      rw [← hTrigEq]
      rfl

/-- **Continue or error raises no trigger message**. -/
theorem continue_raises_no_trigger (selfId : String) (cfg : StewardShadowConfig)
    (input : StewardShadowInput)
    (h : evaluate cfg input = .ok .continue_sampling ∨ ∃ r, evaluate cfg input = .error r) :
    buildTrigger? selfId cfg input = none := by
  rcases h with hOk | ⟨r, hErr⟩
  · simp [buildTrigger?, hOk, ShadowGate.buildTrigger?, ShadowGate.buildShadowCard?, ShadowGate.GateVerdict.isDecisive]
  · simp [buildTrigger?, hErr]

/-! ## Non-vacuity witnesses -/

private def sampleCfg : StewardShadowConfig :=
  { policy := StewardAgreement.samplePolicy
  , minCyclesForUncollected := 5
  , reminderSchedule := "owner-cadence" }

private def sampleGoodInput : StewardShadowInput :=
  StewardShadowInput.ofObservations StewardAgreement.sampleGoodObs 5 false ["ev-1", "ev-10"]

private def sampleUncollectedInput : StewardShadowInput :=
  StewardShadowInput.ofObservations [] 5

private def sampleMissedInput : StewardShadowInput :=
  StewardShadowInput.ofObservations (StewardAgreement.sampleGoodObs ++ [StewardAgreement.obsMissedMustAsk]) 5

private def sampleIdleInput : StewardShadowInput :=
  StewardShadowInput.ofObservations (StewardAgreement.sampleGoodObs ++ [StewardAgreement.obsIdleWithReady]) 5

private def sampleZeroSignalInput : StewardShadowInput :=
  { summary := { total := 10, agreed := 8, disagreed := 2, missedMustAsks := 0, idleWithReady := 0 }
  , enabledCycles := 5
  , zeroSignal := true }

private def sampleContinueInput : StewardShadowInput :=
  StewardShadowInput.ofObservations [StewardAgreement.obsAgree "1"] 2

/-- Witness for `zero_floor_refused` and `futile_uncollected_detected`. -/
example :
    evaluate { sampleCfg with minCyclesForUncollected := 0 } sampleGoodInput = .error .zeroFloor ∧
    evaluate { sampleCfg with policy := { sampleCfg.policy with minSamples := 0 } } sampleGoodInput = .error .zeroFloor ∧
    evaluate sampleCfg sampleUncollectedInput = .ok .futile_uncollected := by
  exact ⟨rfl, rfl, rfl⟩

/-- Witness for `missedMustAsk_blocks_gate`, `idleWithReady_blocks_gate`, `promote_matches_steward_agreement`, and `futile_zero_signal_detected`. -/
example :
    evaluate sampleCfg sampleMissedInput = .ok .decisive_delete ∧
    evaluate sampleCfg sampleIdleInput = .ok .decisive_delete ∧
    evaluate sampleCfg sampleGoodInput = .ok .decisive_promote ∧
    evaluate sampleCfg sampleZeroSignalInput = .ok .futile_zero_disagreement ∧
    evaluate sampleCfg sampleContinueInput = .ok .continue_sampling := by
  decide +kernel

/-- Witness for `decisive_raises_steward_card` and `continue_raises_no_trigger`. -/
example :
    (buildTrigger? "steward:proj" sampleCfg sampleGoodInput).isSome = true ∧
    (buildTrigger? "steward:proj" sampleCfg sampleUncollectedInput).isSome = true ∧
    (buildTrigger? "steward:proj" sampleCfg sampleMissedInput).isSome = true ∧
    buildTrigger? "steward:proj" sampleCfg sampleContinueInput = none := by
  decide +kernel

end LungSpec.StewardShadowGate
