import LeanJson.Compat
import LungSpec.CallProgress
import LungSpec.CliPlan
import LungSpec.JudgeReport
import LungSpec.ShadowGate
/-! # LungSpec.CallProgressReport: sequential shadow-gate evaluation over `call_progress` and `end` records (I-20), **unwired**

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` yet.
Implements the **Call Progress Watch** gate (`docs/studies/shadow-gates.md` §2):
- Joins `{"call_progress": ...}` (`CallProgress.Record.toJson`) and `{"end": ...}` (`JudgeReport.End`)
  records from `judgments.jsonl`.
- Computes watched calls, stuck retries (`action == .resume`), false-stuck retries (a `.resume`
  whose task—or run when `task` is absent—ended `.landed`), false-stuck retry rate in permille,
  and `providerStall` blocks vs. owner-supplied baseline.
- Evaluates against owner-configured `CallProgressFloors` (zero floors refused):
  - `futile_uncollected`: `0` `call_progress` records across `≥ minCyclesForUncollected` cycles.
  - `continue_sampling`: `watchedCalls < minSamples` (when not uncollected).
  - `decisive_delete`: sample floor met and false-stuck rate exceeds `maxFalseStuckPermille` or
    `shadowProviderStalls > baselineProviderStalls`.
  - `futile_zero_disagreement`: sample floor met, false-stuck within budget, and
    `shadowProviderStalls == baselineProviderStalls` (`stallDrop = 0`).
  - `decisive_promote`: sample floor met, false-stuck within budget, and
    `shadowProviderStalls < baselineProviderStalls` (`stallDrop > 0`).
- Emits a validated 7-part `DecisionCard` wrapped in a self-addressed `SelfTriggerMessage` with
  `triggerKind = "callProgressDecisive"` whenever decisive (silence never approves).

All definitions are pure, total, generic, and free of I/O, clocks, floats, and hardcoded thresholds.

## What is proved (each conditional theorem has a non-vacuity `example` beside it)
- `callProgressGateSpec_valid`: `callProgressGateSpec.Valid = true`.
- `progressRowOf_record`: `progressRowOf (CallProgress.Record.toJson r)` decodes `r`'s action, answer, and asked count.
- `falseStuckRetries_le_watched`: `falseStuckRetries ≤ watchedCalls`.
- `falseStuckPermille_le_1000`: `falseStuckPermille ≤ 1000`.
- `zero_floor_refused`: zero `minSamples` or `minCyclesForUncollected` is refused with `.zeroFloor`.
- `futile_uncollected_when_no_records`: zero `call_progress` records across enough cycles yields `.futile_uncollected`.
- `falseStuck_or_stalls_deletes`: false-stuck over budget or worse `providerStall` count after sample floor yields `.decisive_delete`.
- `zero_stall_drop_futile`: no `providerStall` drop with false-stuck within budget after sample floor yields `.futile_zero_disagreement`.
- `promote_when_stalls_drop`: strict `providerStall` drop and false-stuck within budget after sample floor yields `.decisive_promote`.
- `decisive_emits_call_progress_trigger`: decisive verdicts raise a valid `callProgressDecisive` card and self-addressed trigger.
- `continue_emits_no_trigger`: `.continue_sampling` raises `none`.
-/

namespace LungSpec.CallProgressReport

open LeanJson.Compat
open LungSpec.Addressing
open LungSpec.CallProgress
open LungSpec.ImpactCard
open LungSpec.ImpactKey (isNonEmpty)
open LungSpec.JudgeReport
open LungSpec.ShadowGate

/-- Gate metadata for Call Progress Watch (`docs/studies/shadow-gates.md` §2). -/
def callProgressGateSpec : ShadowGateSpec :=
  { gateId := "call-progress-watch"
  , triggerKind := "callProgressDecisive"
  , recordTypes := "call_progress + end"
  , promoteAction := "Make CallProgress unconditional and delete LUNG_CALL_PROGRESS"
  , deleteAction := "Delete CallProgress"
  , promoteConsequence := "CallProgress becomes unconditional; LUNG_CALL_PROGRESS and fixed-timeout providerStall deleted."
  , deleteConsequence := "CallProgress watch removed; fixed-timeout providerStall unchanged." }

theorem callProgressGateSpec_valid : callProgressGateSpec.Valid = true := by decide

/-- Owner-configured floors and budgets for Call Progress Watch (data, never hardcoded). -/
structure CallProgressFloors where
  minSamples              : Nat
  minCyclesForUncollected : Nat
  maxFalseStuckPermille   : Nat
  baselineProviderStalls  : Nat
  silenceDefault          : SilenceDefault := .wait
  reminderSchedule        : String := "owner-cadence"
  deriving DecidableEq, Repr

/-- Convert `CallProgressFloors` into generic `ShadowGate.GateFloors`. -/
def CallProgressFloors.toGateFloors (f : CallProgressFloors) : GateFloors :=
  { minSamples := f.minSamples
  , minCyclesForUncollected := f.minCyclesForUncollected
  , silenceDefault := f.silenceDefault
  , reminderSchedule := f.reminderSchedule }

/-- One decoded `{"call_progress": {...}}` record from `judgments.jsonl`. -/
structure ProgressRow where
  task   : Option String := none
  asked  : Nat := 0
  answer : VbmOrchestrator.JudgeAnswer
  action : CallProgress.Action
  deriving DecidableEq, Repr

private def field? (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption
private def strField? (j : Json) (k : String) : Option String := (field? j k).bind fun x => x.getStr?.toOption
private def natField? (j : Json) (k : String) : Option Nat := (field? j k).bind fun x => x.getNat?.toOption

def answerOfName? : String → Option VbmOrchestrator.JudgeAnswer
  | "progressing" => some .progressing
  | "stuck"       => some .stuck
  | "unavailable" => some .unavailable
  | _             => none

def actionOfName? : String → Option CallProgress.Action
  | "wait"   => some .wait
  | "resume" => some .resume
  | _        => none

/-- Decode a `{"call_progress": {...}}` trail line; ignores `transport_resume` and non-progress lines. -/
def progressRowOf (j : Json) : Option ProgressRow :=
  (field? j CallProgress.key).bind fun b =>
    ((strField? b "answer").bind answerOfName?).bind fun answer =>
      ((strField? b "action").bind actionOfName?).map fun action =>
        { task := strField? b "task"
        , asked := (natField? b "asked").getD 0
        , answer := answer
        , action := action }

/-- Whether a `ProgressRow` is a false-stuck retry: `action = .resume` on a task (or run) that landed. -/
def isFalseStuck (ends : List JudgeReport.End) (r : ProgressRow) : Bool :=
  r.action == .resume &&
    match r.task with
    | some t => JudgeReport.fateOfTask ends t == .landed
    | none   => ends.any (·.landed)

/-- Typed input joining `{"call_progress": ...}` rows and `{"end": ...}` outcomes. -/
structure CallProgressInput where
  rows          : List ProgressRow
  ends          : List JudgeReport.End
  enabledCycles : Nat
  evidenceRefs  : List String := []
  deriving DecidableEq, Repr

/-- Parse `{"call_progress": ...}` and `{"end": ...}` JSON lines into `CallProgressInput`. -/
def ofLines (lines : List Json) (enabledCycles : Nat)
    (evidenceRefs : List String := []) : CallProgressInput :=
  { rows := lines.filterMap progressRowOf
  , ends := lines.filterMap JudgeReport.endOf
  , enabledCycles := enabledCycles
  , evidenceRefs := evidenceRefs }

/-- Typed comparison summary joining `call_progress` records and `end` outcomes. -/
structure CallProgressComparison where
  watchedCalls           : Nat
  stuckRetries           : Nat
  falseStuckRetries      : Nat
  falseStuckPermille     : Nat
  shadowProviderStalls   : Nat
  shadowLanded           : Nat
  baselineProviderStalls : Nat
  stallDrop              : Nat
  enabledCycles          : Nat
  deriving DecidableEq, Repr

/-- Compute `CallProgressComparison` purely from `CallProgressInput` and baseline `providerStall` count. -/
def compare (baselineProviderStalls : Nat) (inp : CallProgressInput) : CallProgressComparison :=
  let watched := inp.rows.length
  let stuck := (inp.rows.filter fun r => r.action == .resume).length
  let falseStuck := (inp.rows.filter (isFalseStuck inp.ends)).length
  let permille := if watched == 0 then 0 else (falseStuck * 1000) / watched
  let stalls := (inp.ends.filter fun e => decide (fateOf e == .blocked "providerStall")).length
  let landed := (inp.ends.filter fun e => decide (fateOf e == .landed)).length
  { watchedCalls := watched
  , stuckRetries := stuck
  , falseStuckRetries := falseStuck
  , falseStuckPermille := permille
  , shadowProviderStalls := stalls
  , shadowLanded := landed
  , baselineProviderStalls := baselineProviderStalls
  , stallDrop := baselineProviderStalls - stalls
  , enabledCycles := inp.enabledCycles }

/-- Project `CallProgressComparison` into generic `ShadowGate.GateMetrics`. -/
def toGateMetrics (f : CallProgressFloors) (c : CallProgressComparison)
    (evidenceRefs : List String := []) : GateMetrics :=
  let overBudget := decide (c.falseStuckPermille > f.maxFalseStuckPermille)
  let stallsWorse := decide (c.shadowProviderStalls > c.baselineProviderStalls)
  let stallsDropped := decide (c.shadowProviderStalls < c.baselineProviderStalls)
  { totalSamples := c.watchedCalls
  , disagreements := c.stallDrop
  , shadowRecords := c.watchedCalls
  , enabledCycles := c.enabledCycles
  , safetyViolations := if overBudget then 1 else 0
  , qualityMet := stallsDropped && !overBudget
  , underperforms := stallsWorse || overBudget
  , baselineSummary := "provider_stalls=" ++ toString c.baselineProviderStalls
  , shadowSummary :=
      "watched_calls=" ++ toString c.watchedCalls ++
      ", provider_stalls=" ++ toString c.shadowProviderStalls ++
      ", false_stuck=" ++ toString c.falseStuckRetries ++
      " (" ++ toString c.falseStuckPermille ++ " permille)"
  , evidenceRefs := evidenceRefs }

/-- Evaluate the Call Progress Watch shadow gate against owner-configured `CallProgressFloors`. -/
def evaluateCallProgressGate (f : CallProgressFloors) (inp : CallProgressInput) :
    Except ShadowGate.Refusal GateVerdict :=
  evaluateGate f.toGateFloors (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs)

/-- Evaluate the gate and build the self-addressed `callProgressDecisive` inbox trigger when decisive. -/
def evaluateAndTrigger (selfIdentity : String) (f : CallProgressFloors) (inp : CallProgressInput) :
    Except ShadowGate.Refusal (GateVerdict × Option SelfTriggerMessage) := do
  let m := toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs
  let v ← evaluateGate f.toGateFloors m
  pure (v, buildTrigger? selfIdentity callProgressGateSpec f.toGateFloors m v)

/-- Parse newline-delimited JSON lines from a trail's text; non-JSON lines are ignored. -/
def linesJson (text : String) : List Json :=
  (text.splitOn "\n").filterMap fun l => (Json.parse l).toOption

/-- Evaluate Call Progress Watch from raw trail text and `LUNG_CALL_PROGRESS_GATE_FLOORS` JSON. -/
def evalGateJson (text rawFloors : String) (hostOpt : Option String) : Except String Json := do
  let j ← Json.parse rawFloors
  let minSamples ← j.getObjValAs? Nat "min_samples"
  let minCycles ← j.getObjValAs? Nat "min_cycles_for_uncollected"
  let maxFalseStuck ← j.getObjValAs? Nat "max_false_stuck_permille"
  let baseStalls ← j.getObjValAs? Nat "baseline_provider_stalls"
  let enabledCycles := (j.getObjValAs? Nat "enabled_cycles").toOption.getD 0
  let sched := (j.getObjValAs? String "reminder_schedule").toOption.getD "owner-cadence"
  let silence :=
    ((j.getObjValAs? String "silence_default").toOption.bind SilenceDefault.ofName?).getD .wait
  let evRefs := (j.getObjValAs? (List String) "evidence_refs").toOption.getD []
  let selfId :=
    ((j.getObjValAs? String "self_identity").toOption).getD (hostOpt.getD "call-progress-gate")
  let baseFloors ←
    match mkGateFloors? minSamples minCycles silence sched with
    | .ok bf => .ok bf
    | .error _ => .error "zero floor or blank reminder_schedule"
  let floors : CallProgressFloors :=
    { minSamples := baseFloors.minSamples
    , minCyclesForUncollected := baseFloors.minCyclesForUncollected
    , maxFalseStuckPermille := maxFalseStuck
    , baselineProviderStalls := baseStalls
    , silenceDefault := baseFloors.silenceDefault
    , reminderSchedule := baseFloors.reminderSchedule }
  let inp := ofLines (linesJson text) enabledCycles evRefs
  let cmp := compare baseStalls inp
  let (verdict, trig?) ←
    match evaluateAndTrigger selfId floors inp with
    | .ok res => .ok res
    | .error _ => .error "gate evaluation refused"
  let trigJson :=
    match trig? with
    | some msg => msg.toJson
    | none => Json.null
  pure <| Json.mkObj
    [ ("verdict", verdict.toJson)
    , ("decisive", Json.bool verdict.isDecisive)
    , ("watched_calls", (cmp.watchedCalls : Json))
    , ("stuck_retries", (cmp.stuckRetries : Json))
    , ("false_stuck_retries", (cmp.falseStuckRetries : Json))
    , ("false_stuck_permille", (cmp.falseStuckPermille : Json))
    , ("baseline_provider_stalls", (cmp.baselineProviderStalls : Json))
    , ("shadow_provider_stalls", (cmp.shadowProviderStalls : Json))
    , ("shadow_landed", (cmp.shadowLanded : Json))
    , ("stall_drop", (cmp.stallDrop : Json))
    , ("enabled_cycles", (cmp.enabledCycles : Json))
    , ("trigger", trigJson) ]

/-- CLI output when `LUNG_CALL_PROGRESS_GATE_FLOORS` is configured: merges `call_progress_gate` into `JudgeReport`, or exits 2 on invalid floors. -/
def sayWithGate (text rawFloors : String) (hostOpt : Option String) : CliPlan.Output :=
  match evalGateJson text rawFloors hostOpt with
  | .error msg => { err := ["judge-report: invalid LUNG_CALL_PROGRESS_GATE_FLOORS: " ++ msg], exit := 2 }
  | .ok gateJ =>
    let rep := JudgeReport.reportOfText text
    { out := [(rep.mergeObj (Json.mkObj [("call_progress_gate", gateJ)])).compress] }

/-- Normalize an optional env var string by filtering out empty strings (`isNonEmpty`). -/
def nonEmptyEnv (v : Option String) : Option String :=
  v.filter isNonEmpty

/-- Pure CLI output dispatch for `lung-judge-report` with `LUNG_CALL_PROGRESS_GATE_FLOORS`. -/
def runOutput (path : String) (textOpt : Option String) (floorsEnv hostEnv : Option String) : CliPlan.Output :=
  match textOpt with
  | none => JudgeReport.say path none
  | some text =>
    match nonEmptyEnv floorsEnv with
    | none => JudgeReport.say path (some text)
    | some rawFloors => sayWithGate text rawFloors (nonEmptyEnv hostEnv)

/-! ## Theorems -/

/-- **`CallProgress.Record.toJson` roundtrips through `progressRowOf`**: every emitted record decodes cleanly. -/
private theorem getNat?_fromNat (n : Nat) :
    (Json.num (JsonNumber.fromNat n)).getNat? = .ok n := by
  rfl

theorem progressRowOf_record (r : CallProgress.Record) :
    progressRowOf (CallProgress.Record.toJson r) =
      some ({ task := none, asked := r.asked, answer := r.answer, action := r.action } : ProgressRow) := by
  cases ha : r.answer <;> cases hb : r.action <;>
    simp +decide [progressRowOf, CallProgress.Record.toJson, CallProgress.key, field?, strField?, natField?,
      answerOfName?, actionOfName?, CallProgress.answerName, CallProgress.Action.name,
      Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
      SMap.get?, SMap.lookup, Json.getStr?, getNat?_fromNat, pure, Except.pure, Except.toOption, ha, hb]

theorem falseStuckRetries_le_watched (base : Nat) (inp : CallProgressInput) :
    (compare base inp).falseStuckRetries ≤ (compare base inp).watchedCalls :=
  List.length_filter_le _ _

theorem falseStuckPermille_le_1000 (base : Nat) (inp : CallProgressInput) :
    (compare base inp).falseStuckPermille ≤ 1000 := by
  dsimp only [compare]
  split
  · decide
  · next h =>
    have hle : (inp.rows.filter (isFalseStuck inp.ends)).length ≤ inp.rows.length :=
      List.length_filter_le _ _
    exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right 1000 hle)

/-- **Zero floor refused**: `minSamples = 0` or `minCyclesForUncollected = 0` is refused. -/
theorem zero_floor_refused (f : CallProgressFloors) (inp : CallProgressInput)
    (h : f.minSamples = 0 ∨ f.minCyclesForUncollected = 0) :
    evaluateCallProgressGate f inp = .error .zeroFloor :=
  ShadowGate.zero_floor_refused f.toGateFloors _ h

/-- **Uncollected futility**: zero `call_progress` records across `≥ minCyclesForUncollected` cycles yields `.futile_uncollected`. -/
theorem futile_uncollected_when_no_records (f : CallProgressFloors) (inp : CallProgressInput)
    (hMinS : 0 < f.minSamples) (hMinC : 0 < f.minCyclesForUncollected)
    (hZero : inp.rows.length = 0)
    (hCycles : f.minCyclesForUncollected ≤ inp.enabledCycles) :
    evaluateCallProgressGate f inp = .ok .futile_uncollected :=
  ShadowGate.futile_uncollected_detected f.toGateFloors _ hMinS hMinC hZero hCycles

/-- **Budget overrun or worse stalls deletes**: once the sample floor is met (and not uncollected),
excess false-stuck retries or `shadowProviderStalls > baselineProviderStalls` yields `.decisive_delete`. -/
theorem falseStuck_or_stalls_deletes (f : CallProgressFloors) (inp : CallProgressInput)
    (hMinS : 0 < f.minSamples) (hMinC : 0 < f.minCyclesForUncollected)
    (hNotUncoll : ¬(inp.rows.length = 0 ∧ f.minCyclesForUncollected ≤ inp.enabledCycles))
    (hSamples : f.minSamples ≤ (compare f.baselineProviderStalls inp).watchedCalls)
    (hFail : f.maxFalseStuckPermille < (compare f.baselineProviderStalls inp).falseStuckPermille ∨
             f.baselineProviderStalls < (compare f.baselineProviderStalls inp).shadowProviderStalls) :
    evaluateCallProgressGate f inp = .ok .decisive_delete := by
  have h1 : f.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : f.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hLt : ¬((compare f.baselineProviderStalls inp).watchedCalls < f.minSamples) := Nat.not_lt.mpr hSamples
  have hCond : ((compare f.baselineProviderStalls inp).watchedCalls == 0 &&
      decide (inp.enabledCycles ≥ f.minCyclesForUncollected)) = false := by
    by_cases hs : inp.rows.length = 0
    · have hc : ¬(f.minCyclesForUncollected ≤ inp.enabledCycles) := fun hle => hNotUncoll ⟨hs, hle⟩
      simp [compare, hs, hc]
    · simp [compare, hs]
  have hWatchZero : ¬((compare f.baselineProviderStalls inp).watchedCalls = 0 ∧
      f.minCyclesForUncollected ≤ (compare f.baselineProviderStalls inp).enabledCycles) := by
    intro ⟨hw, hc⟩
    exact hNotUncoll ⟨hw, hc⟩
  have hFailOr : (decide ((compare f.baselineProviderStalls inp).falseStuckPermille > f.maxFalseStuckPermille) = true) ∨
      (decide ((compare f.baselineProviderStalls inp).shadowProviderStalls > f.baselineProviderStalls) = true) := by
    rcases hFail with hfs | hst
    · left; simp [hfs]
    · right; simp [hst]
  unfold evaluateCallProgressGate evaluateGate evaluateVerdict CallProgressFloors.toGateFloors
  rcases hFailOr with hfs | hst
  · simp [toGateMetrics, h1, h2, hLt, hfs]
    intro hw
    exact Nat.lt_of_not_le fun hle => hNotUncoll ⟨hw, hle⟩
  · have hBase : (compare f.baselineProviderStalls inp).baselineProviderStalls = f.baselineProviderStalls := rfl
    simp [toGateMetrics, h1, h2, hLt, hBase, hst]
    intro hw
    exact Nat.lt_of_not_le fun hle => hNotUncoll ⟨hw, hle⟩

/-- **Zero stall-drop futility**: sample floor met, false-stuck within budget, and
`shadowProviderStalls == baselineProviderStalls` yields `.futile_zero_disagreement`. -/
theorem zero_stall_drop_futile (f : CallProgressFloors) (inp : CallProgressInput)
    (hMinS : 0 < f.minSamples) (hMinC : 0 < f.minCyclesForUncollected)
    (hNotUncoll : ¬(inp.rows.length = 0 ∧ f.minCyclesForUncollected ≤ inp.enabledCycles))
    (hSamples : f.minSamples ≤ (compare f.baselineProviderStalls inp).watchedCalls)
    (hBudget : (compare f.baselineProviderStalls inp).falseStuckPermille ≤ f.maxFalseStuckPermille)
    (hEq : (compare f.baselineProviderStalls inp).shadowProviderStalls = f.baselineProviderStalls) :
    evaluateCallProgressGate f inp = .ok .futile_zero_disagreement := by
  have hBase : (compare f.baselineProviderStalls inp).baselineProviderStalls = f.baselineProviderStalls := rfl
  have hSafe : (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs).safetyViolations = 0 := by
    simp [toGateMetrics, Nat.not_lt.mpr hBudget]
  have hUnder : (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs).underperforms = false := by
    simp [toGateMetrics, Nat.not_lt.mpr hBudget, hEq, hBase]
  have hDis : (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs).disagreements = 0 := by
    simp only [toGateMetrics, compare] at hEq ⊢
    omega
  exact ShadowGate.futile_zero_disagreement_detected f.toGateFloors
    (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs)
    hMinS hMinC hNotUncoll hSamples hSafe hUnder hDis

/-- **Promotion when stalls drop**: sample floor met, `shadowProviderStalls < baselineProviderStalls`,
and false-stuck within budget yields `.decisive_promote`. -/
theorem promote_when_stalls_drop (f : CallProgressFloors) (inp : CallProgressInput)
    (hMinS : 0 < f.minSamples) (hMinC : 0 < f.minCyclesForUncollected)
    (hNotUncoll : ¬(inp.rows.length = 0 ∧ f.minCyclesForUncollected ≤ inp.enabledCycles))
    (hSamples : f.minSamples ≤ (compare f.baselineProviderStalls inp).watchedCalls)
    (hBudget : (compare f.baselineProviderStalls inp).falseStuckPermille ≤ f.maxFalseStuckPermille)
    (hDrop : (compare f.baselineProviderStalls inp).shadowProviderStalls < f.baselineProviderStalls) :
    evaluateCallProgressGate f inp = .ok .decisive_promote := by
  have h1 : f.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : f.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hLt : ¬((compare f.baselineProviderStalls inp).watchedCalls < f.minSamples) := Nat.not_lt.mpr hSamples
  have hNotOver : ¬(f.maxFalseStuckPermille < (compare f.baselineProviderStalls inp).falseStuckPermille) :=
    Nat.not_lt.mpr hBudget
  have hBase : (compare f.baselineProviderStalls inp).baselineProviderStalls = f.baselineProviderStalls := rfl
  have hNotWorse : ¬(f.baselineProviderStalls < (compare f.baselineProviderStalls inp).shadowProviderStalls) :=
    Nat.not_lt.mpr (Nat.le_of_lt hDrop)
  have hDropPos : (compare f.baselineProviderStalls inp).stallDrop ≠ 0 := by
    have hst : (compare f.baselineProviderStalls inp).shadowProviderStalls <
        (compare f.baselineProviderStalls inp).baselineProviderStalls := hDrop
    dsimp only [compare] at hst ⊢
    omega
  unfold evaluateCallProgressGate evaluateGate evaluateVerdict CallProgressFloors.toGateFloors
  simp [toGateMetrics, h1, h2, hLt, hNotOver, hBase, hNotWorse, hDropPos, hDrop]
  intro hw
  exact Nat.lt_of_not_le fun hle => hNotUncoll ⟨hw, hle⟩

/-- **Decisive verdicts raise a valid `callProgressDecisive` card and self-addressed trigger**. -/
theorem decisive_emits_call_progress_trigger (selfId : String) (f : CallProgressFloors) (inp : CallProgressInput)
    (v : GateVerdict)
    (hEval : evaluateCallProgressGate f inp = .ok v)
    (hDec : v.isDecisive = true)
    (hSelf : isNonEmpty selfId = true) :
    ∃ msg,
      evaluateAndTrigger selfId f inp = .ok (v, some msg) ∧
      msg.triggerKind = "callProgressDecisive" ∧
      msg.card.Valid = true ∧
      msg.address.valid = true ∧
      msg.address.to = some selfId ∧
      msg.address.replyTo = none := by
  have hEval' : evaluateGate f.toGateFloors
      (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs) = .ok v := hEval
  obtain ⟨card, msg, _, hCardValid, hTrig, hCardEq, hAddrValid, hTo, hReply⟩ :=
    ShadowGate.decisive_raises_card selfId callProgressGateSpec f.toGateFloors
      (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs)
      v hDec callProgressGateSpec_valid hSelf
  have hKind : msg.triggerKind = "callProgressDecisive" := by
    unfold buildTrigger? at hTrig
    simp [hSelf] at hTrig
    rcases hTrig with ⟨c, _, rfl⟩
    rfl
  refine ⟨msg, ?_, hKind, by simpa [hCardEq] using hCardValid, hAddrValid, hTo, hReply⟩
  show Except.bind (evaluateGate f.toGateFloors (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs))
      (fun v' => pure (v', buildTrigger? selfId callProgressGateSpec f.toGateFloors
        (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs) v')) = .ok (v, some msg)
  rw [hEval']
  change Except.ok (v, buildTrigger? selfId callProgressGateSpec f.toGateFloors
    (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs) v) = .ok (v, some msg)
  rw [hTrig]

/-- **Continue raises no trigger**: `.continue_sampling` produces `none` for the trigger message. -/
theorem continue_emits_no_trigger (selfId : String) (f : CallProgressFloors) (inp : CallProgressInput)
    (hEval : evaluateCallProgressGate f inp = .ok .continue_sampling) :
    evaluateAndTrigger selfId f inp = .ok (.continue_sampling, none) := by
  have hEval' : evaluateGate f.toGateFloors
      (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs) = .ok .continue_sampling := hEval
  have hNo := (ShadowGate.continue_raises_no_card selfId callProgressGateSpec f.toGateFloors
    (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs)).2
  show Except.bind (evaluateGate f.toGateFloors (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs))
      (fun v' => pure (v', buildTrigger? selfId callProgressGateSpec f.toGateFloors
        (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs) v')) = .ok (.continue_sampling, none)
  rw [hEval']
  change Except.ok (GateVerdict.continue_sampling, buildTrigger? selfId callProgressGateSpec f.toGateFloors
    (toGateMetrics f (compare f.baselineProviderStalls inp) inp.evidenceRefs) GateVerdict.continue_sampling) =
    .ok (GateVerdict.continue_sampling, none)
  rw [hNo]

/-! ## Non-vacuity witnesses -/

private def sampleFloors : CallProgressFloors :=
  { minSamples := 2
  , minCyclesForUncollected := 2
  , maxFalseStuckPermille := 50
  , baselineProviderStalls := 3 }

private def samplePromoteInput : CallProgressInput :=
  { rows :=
      [ ⟨some "t1", 0, .progressing, .wait⟩
      , ⟨some "t2", 0, .progressing, .wait⟩ ]
  , ends :=
      [ ⟨"t1", "done", none, true⟩
      , ⟨"t2", "done", none, true⟩ ]
  , enabledCycles := 3
  , evidenceRefs := ["cp-t1-0", "cp-t2-0"] }

private def sampleDeleteInput : CallProgressInput :=
  { rows :=
      [ ⟨some "t1", 0, .stuck, .resume⟩
      , ⟨some "t2", 0, .progressing, .wait⟩ ]
  , ends :=
      [ ⟨"t1", "done", none, true⟩
      , ⟨"t2", "done", none, true⟩ ]
  , enabledCycles := 3 }

private def sampleZeroDropInput : CallProgressInput :=
  { rows :=
      [ ⟨some "t1", 0, .progressing, .wait⟩
      , ⟨some "t2", 0, .progressing, .wait⟩ ]
  , ends :=
      [ ⟨"t1", "blocked", some "providerStall", false⟩
      , ⟨"t2", "blocked", some "providerStall", false⟩
      , ⟨"t3", "blocked", some "providerStall", false⟩ ]
  , enabledCycles := 3 }

private def sampleUncollectedInput : CallProgressInput :=
  { rows := [], ends := [], enabledCycles := 2 }

private def sampleContinueInput : CallProgressInput :=
  { rows := [⟨some "t1", 0, .progressing, .wait⟩], ends := [], enabledCycles := 1 }

/-- Witness for `callProgressGateSpec_valid`, `zero_floor_refused`, `futile_uncollected_when_no_records`,
`falseStuck_or_stalls_deletes`, `zero_stall_drop_futile`, `promote_when_stalls_drop`, and `continue_sampling`. -/
example :
    callProgressGateSpec.Valid = true ∧
    evaluateCallProgressGate { sampleFloors with minSamples := 0 } samplePromoteInput = .error .zeroFloor ∧
    evaluateCallProgressGate sampleFloors sampleUncollectedInput = .ok .futile_uncollected ∧
    evaluateCallProgressGate sampleFloors sampleDeleteInput = .ok .decisive_delete ∧
    evaluateCallProgressGate sampleFloors sampleZeroDropInput = .ok .futile_zero_disagreement ∧
    evaluateCallProgressGate sampleFloors samplePromoteInput = .ok .decisive_promote ∧
    evaluateCallProgressGate sampleFloors sampleContinueInput = .ok .continue_sampling := by
  exact ⟨callProgressGateSpec_valid, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness for `decisive_emits_call_progress_trigger` and `continue_emits_no_trigger`. -/
example :
    (∃ msg,
      evaluateAndTrigger "steward:proj" sampleFloors samplePromoteInput = .ok (.decisive_promote, some msg) ∧
      msg.triggerKind = "callProgressDecisive" ∧
      msg.card.Valid = true) ∧
    evaluateAndTrigger "steward:proj" sampleFloors sampleContinueInput = .ok (.continue_sampling, none) := by
  refine ⟨?_, ?_⟩
  · have hEval : evaluateCallProgressGate sampleFloors samplePromoteInput = .ok .decisive_promote := rfl
    obtain ⟨msg, hTrig, hKind, hValid, _⟩ :=
      decisive_emits_call_progress_trigger "steward:proj" sampleFloors samplePromoteInput .decisive_promote hEval rfl (by decide)
    exact ⟨msg, hTrig, hKind, hValid⟩
  · exact continue_emits_no_trigger "steward:proj" sampleFloors sampleContinueInput rfl

/-- Witness for `progressRowOf_record` and `falseStuckPermille_le_1000`. -/
example :
    let r : CallProgress.Record :=
      { obs := { sinceSendMs := 50000, bytes := some 0, connected := some true, status := none, reqBytes := 1024, kind := .turn }
      , asked := 1, answer := .progressing, probability := some 850000, action := .wait, stuck := 0 }
    progressRowOf (CallProgress.Record.toJson r) =
      some ({ task := none, asked := 1, answer := .progressing, action := .wait } : ProgressRow) ∧
    (compare 3 sampleDeleteInput).falseStuckPermille = 500 := by
  decide

end LungSpec.CallProgressReport
