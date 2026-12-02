import LeanJson.Compat
import LungSpec.JudgeReport
import LungSpec.ShadowGate
/-! # LungSpec.JudgeShadowGate: sequential shadow-gate evaluation over JudgeReport (I-20)

Wired into `Lung.JudgeReportMain` (`lung-judge-report`) for offline gate evaluation.
Implements the **Judge Progress Shadow** gate (`docs/studies/shadow-gates.md` §2):
- Joins `{"round": ...}` (`JudgeReport.Row`) and `{"end": ...}` (`JudgeReport.End`) via
  `LungSpec.JudgeReport.sourceReport` for both `judgeSource` and `modelSource`.
- Computes paired sample count, disagreements, shadow record count, `wrong_stops` (stopped tasks
  that landed), and `right_stops` (stopped tasks that blocked).
- Evaluates against owner-configured `ShadowGate.GateFloors` (zero floors refused):
  - `futile_uncollected`: `0` shadow records across `≥ minCyclesForUncollected` cycles.
  - `decisive_delete`: sample floor met and `shadow.wrong_stops > judge.wrong_stops` or
    `shadow.right_stops < judge.right_stops`.
  - `futile_zero_disagreement`: sample floor met, no underperformance, and `0` disagreements.
  - `decisive_promote`: sample floor met, non-zero disagreements, `bandResolved = true`,
    `shadow.wrong_stops ≤ judge.wrong_stops`, and `shadow.right_stops ≥ judge.right_stops`.
  - `continue_sampling`: otherwise (including when `bandResolved = false`).
- Emits a validated 7-part `DecisionCard` wrapped in a self-addressed `SelfTriggerMessage`
  with `triggerKind = "judgeShadowDecisive"` whenever decisive (silence never approves).

All definitions are pure, total, and free of I/O, clocks, floats, and hardcoded numeric caps.

## What is proved (each conditional theorem has a non-vacuity `example` beside it)
- `judgeGateSpec_valid`: the Judge Progress `ShadowGateSpec` is valid.
- `disagreements_le_paired`: `disagreements ≤ pairedSamples`.
- `zero_floor_refused`: zero `minSamples` or `minCyclesForUncollected` is refused.
- `futile_uncollected_when_no_shadow`: zero shadow records across enough cycles yields `.futile_uncollected`.
- `underperforms_deletes`: worse wrong or right stops after sample floor yields `.decisive_delete`.
- `promote_when_dominant`: non-worse stops, non-zero disagreements, and resolved band yields `.decisive_promote`.
- `unresolved_band_continues`: unresolved band holds at `.continue_sampling`.
- `decisive_emits_judge_trigger`: decisive verdicts raise a valid `judgeShadowDecisive` card and trigger.
- `continue_emits_no_trigger`: `.continue_sampling` raises no trigger.
-/

namespace LungSpec.JudgeShadowGate

open LeanJson.Compat
open LungSpec.Addressing
open LungSpec.ImpactCard
open LungSpec.ImpactKey (isNonEmpty)
open LungSpec.JudgeReport
open LungSpec.ShadowGate

/-- Gate metadata for Judge Progress Shadow (`docs/studies/shadow-gates.md` §2). -/
def judgeGateSpec : ShadowGateSpec :=
  { gateId := "judge-progress"
  , triggerKind := "judgeShadowDecisive"
  , recordTypes := "round + end"
  , promoteAction := "Promote shadow decisionOf"
  , deleteAction := "Delete JudgeShadow"
  , promoteConsequence := "Shadow becomes primary; off-path judge_shadow_model and judge_shadow_timeout_ms deleted."
  , deleteConsequence := "Shadow path removed; baseline judge unchanged." }

theorem judgeGateSpec_valid : judgeGateSpec.Valid = true := by decide

/-- A task the source would have stopped that nevertheless landed is a wrong stop. -/
def isWrongStop : Fate → Bool
  | .landed => true
  | _       => false

/-- A task the source would have stopped that blocked is a right stop. -/
def isRightStop : Fate → Bool
  | .blocked _ => true
  | _          => false

def countWrongStops (fs : List Fate) : Nat := (fs.filter isWrongStop).length
def countRightStops (fs : List Fate) : Nat := (fs.filter isRightStop).length

/-- Typed input for evaluating the Judge Progress shadow gate. -/
structure JudgeGateInput where
  rows          : List Row
  ends          : List End
  enabledCycles : Nat
  bandResolved  : Bool := true
  evidenceRefs  : List String := []
  deriving DecidableEq, Repr

/-- Parse `{"round": ...}` and `{"end": ...}` lines into `JudgeGateInput`. -/
def ofLines (lines : List Json) (enabledCycles : Nat)
    (bandResolved : Bool := true) (evidenceRefs : List String := []) : JudgeGateInput :=
  { rows := lines.filterMap rowOf
  , ends := lines.filterMap endOf
  , enabledCycles := enabledCycles
  , bandResolved := bandResolved
  , evidenceRefs := evidenceRefs }

/-- Typed comparison summary of baseline Judge vs. shadow decision model. -/
structure JudgeComparison where
  pairedSamples    : Nat
  disagreements    : Nat
  shadowRecords    : Nat
  enabledCycles    : Nat
  judgeWrongStops  : Nat
  judgeRightStops  : Nat
  shadowWrongStops : Nat
  shadowRightStops : Nat
  bandResolved     : Bool
  deriving DecidableEq, Repr

/-- Compute `JudgeComparison` purely from `JudgeReport.sourceReport`. -/
def compare (inp : JudgeGateInput) : JudgeComparison :=
  let paired := inp.rows.filter fun r => r.judge.isSome && r.model.isSome
  let disagreements := (paired.filter fun r => r.judge != r.model).length
  let shadowRecords := (inp.rows.filter fun r => r.model.isSome).length
  let judgeRep := sourceReport judgeSource inp.rows inp.ends
  let shadowRep := sourceReport modelSource inp.rows inp.ends
  { pairedSamples := paired.length
  , disagreements := disagreements
  , shadowRecords := shadowRecords
  , enabledCycles := inp.enabledCycles
  , judgeWrongStops := countWrongStops judgeRep.stopTasks
  , judgeRightStops := countRightStops judgeRep.stopTasks
  , shadowWrongStops := countWrongStops shadowRep.stopTasks
  , shadowRightStops := countRightStops shadowRep.stopTasks
  , bandResolved := inp.bandResolved }

theorem disagreements_le_paired (inp : JudgeGateInput) :
    (compare inp).disagreements ≤ (compare inp).pairedSamples :=
  List.length_filter_le _ _

/-- Convert a `JudgeComparison` into generic `ShadowGate.GateMetrics`. -/
def toGateMetrics (c : JudgeComparison) (evidenceRefs : List String := []) : GateMetrics :=
  let underperforms := decide (c.shadowWrongStops > c.judgeWrongStops) || decide (c.shadowRightStops < c.judgeRightStops)
  let qualityMet := c.bandResolved && decide (c.shadowWrongStops ≤ c.judgeWrongStops) && decide (c.shadowRightStops ≥ c.judgeRightStops)
  { totalSamples := c.pairedSamples
  , disagreements := c.disagreements
  , shadowRecords := c.shadowRecords
  , enabledCycles := c.enabledCycles
  , safetyViolations := 0
  , qualityMet := qualityMet
  , underperforms := underperforms
  , baselineSummary := "wrong_stops=" ++ toString c.judgeWrongStops ++ ", right_stops=" ++ toString c.judgeRightStops
  , shadowSummary := "wrong_stops=" ++ toString c.shadowWrongStops ++ ", right_stops=" ++ toString c.shadowRightStops ++ ", disagreements=" ++ toString c.disagreements
  , evidenceRefs := evidenceRefs }

/-- Evaluate the Judge Progress shadow gate against owner-configured `GateFloors`. -/
def evaluateJudgeGate (floors : GateFloors) (inp : JudgeGateInput) : Except ShadowGate.Refusal GateVerdict :=
  evaluateGate floors (toGateMetrics (compare inp) inp.evidenceRefs)

/-- Evaluate the gate and build the self-addressed `judgeShadowDecisive` inbox trigger when decisive. -/
def evaluateAndTrigger (selfIdentity : String) (floors : GateFloors) (inp : JudgeGateInput) :
    Except ShadowGate.Refusal (GateVerdict × Option SelfTriggerMessage) := do
  let m := toGateMetrics (compare inp) inp.evidenceRefs
  let v ← evaluateGate floors m
  pure (v, buildTrigger? selfIdentity judgeGateSpec floors m v)

/-- Parse newline-delimited JSON lines from a trail's text; non-JSON lines are ignored. -/
def linesJson (text : String) : List Json :=
  (text.splitOn "\n").filterMap fun l => (Json.parse l).toOption

/-- Evaluate the Judge Progress shadow gate from raw trail text and `LUNG_JUDGE_GATE_FLOORS` JSON. -/
def evalGateJson (text rawFloors : String) (hostOpt : Option String) : Except String Json := do
  let j ← Json.parse rawFloors
  let minSamples ← j.getObjValAs? Nat "min_samples"
  let minCycles ← j.getObjValAs? Nat "min_cycles_for_uncollected"
  let enabledCycles := (j.getObjValAs? Nat "enabled_cycles").toOption.getD 0
  let bandResolved := (j.getObjValAs? Bool "band_resolved").toOption.getD true
  let sched := (j.getObjValAs? String "reminder_schedule").toOption.getD "owner-cadence"
  let silence :=
    ((j.getObjValAs? String "silence_default").toOption.bind SilenceDefault.ofName?).getD .wait
  let evRefs := (j.getObjValAs? (List String) "evidence_refs").toOption.getD []
  let selfId :=
    ((j.getObjValAs? String "self_identity").toOption).getD (hostOpt.getD "judge-shadow-gate")
  let floors ←
    match mkGateFloors? minSamples minCycles silence sched with
    | .ok f => .ok f
    | .error _ => .error "zero floor or blank reminder_schedule"
  let inp := ofLines (linesJson text) enabledCycles bandResolved evRefs
  let cmp := compare inp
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
    , ("paired_samples", (cmp.pairedSamples : Json))
    , ("disagreements", (cmp.disagreements : Json))
    , ("shadow_records", (cmp.shadowRecords : Json))
    , ("enabled_cycles", (cmp.enabledCycles : Json))
    , ("judge_wrong_stops", (cmp.judgeWrongStops : Json))
    , ("judge_right_stops", (cmp.judgeRightStops : Json))
    , ("shadow_wrong_stops", (cmp.shadowWrongStops : Json))
    , ("shadow_right_stops", (cmp.shadowRightStops : Json))
    , ("band_resolved", Json.bool cmp.bandResolved)
    , ("trigger", trigJson) ]

/-- CLI output when `LUNG_JUDGE_GATE_FLOORS` is configured: merges `shadow_gate` into `JudgeReport`, or exits 2 on invalid floors. -/
def sayWithGate (text rawFloors : String) (hostOpt : Option String) : CliPlan.Output :=
  match evalGateJson text rawFloors hostOpt with
  | .error msg => { err := ["judge-report: invalid LUNG_JUDGE_GATE_FLOORS: " ++ msg], exit := 2 }
  | .ok gateJ =>
    let rep := JudgeReport.reportOfText text
    { out := [(rep.mergeObj (Json.mkObj [("shadow_gate", gateJ)])).compress] }

/-- Normalize an optional env var string by filtering out empty strings (`isNonEmpty`). -/
def nonEmptyEnv (v : Option String) : Option String :=
  v.filter isNonEmpty

/-- Pure CLI output dispatch for `lung-judge-report` after reading the trail text and env vars (`LUNG_JUDGE_GATE_FLOORS`, `LUNG_HOST`). -/
def runOutput (path : String) (textOpt : Option String) (floorsEnv hostEnv : Option String) : CliPlan.Output :=
  match textOpt with
  | none => JudgeReport.say path none
  | some text =>
    match nonEmptyEnv floorsEnv with
    | none => JudgeReport.say path (some text)
    | some rawFloors => sayWithGate text rawFloors (nonEmptyEnv hostEnv)

/-! ## Theorems -/

/-- **Zero floor refused**: `minSamples = 0` or `minCyclesForUncollected = 0` is refused. -/
theorem zero_floor_refused (floors : GateFloors) (inp : JudgeGateInput)
    (h : floors.minSamples = 0 ∨ floors.minCyclesForUncollected = 0) :
    evaluateJudgeGate floors inp = .error .zeroFloor :=
  ShadowGate.zero_floor_refused floors _ h

/-- **Uncollected futility**: zero shadow records across `≥ minCyclesForUncollected` cycles yields `.futile_uncollected`. -/
theorem futile_uncollected_when_no_shadow (floors : GateFloors) (inp : JudgeGateInput)
    (hMinS : 0 < floors.minSamples) (hMinC : 0 < floors.minCyclesForUncollected)
    (hZero : (compare inp).shadowRecords = 0)
    (hCycles : floors.minCyclesForUncollected ≤ inp.enabledCycles) :
    evaluateJudgeGate floors inp = .ok .futile_uncollected :=
  ShadowGate.futile_uncollected_detected floors _ hMinS hMinC hZero hCycles

/-- **Underperformance deletes**: once the sample floor is met (and not uncollected), worse
`wrong_stops` or `right_stops` yields `.decisive_delete`. -/
theorem underperforms_deletes (floors : GateFloors) (inp : JudgeGateInput)
    (hMinS : 0 < floors.minSamples) (hMinC : 0 < floors.minCyclesForUncollected)
    (hNotUncoll : ¬((compare inp).shadowRecords = 0 ∧ floors.minCyclesForUncollected ≤ inp.enabledCycles))
    (hSamples : floors.minSamples ≤ (compare inp).pairedSamples)
    (hWorse : (compare inp).shadowWrongStops > (compare inp).judgeWrongStops ∨
              (compare inp).shadowRightStops < (compare inp).judgeRightStops) :
    evaluateJudgeGate floors inp = .ok .decisive_delete := by
  have h1 : floors.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : floors.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hLt : ¬((compare inp).pairedSamples < floors.minSamples) := Nat.not_lt.mpr hSamples
  have hUnder : (decide ((compare inp).shadowWrongStops > (compare inp).judgeWrongStops) ||
      decide ((compare inp).shadowRightStops < (compare inp).judgeRightStops)) = true := by
    rcases hWorse with hw | hr
    · simp [hw]
    · simp [hr]
  simp [evaluateJudgeGate, evaluateGate, evaluateVerdict, toGateMetrics, h1, h2, hLt, hUnder]
  intro hs
  exact Nat.lt_of_not_le fun hle => hNotUncoll ⟨hs, hle⟩

/-- **Dominance promotes**: once the sample floor is met (and not uncollected), non-zero
disagreements, resolved band dominance, `shadowWrongStops ≤ judgeWrongStops`, and
`shadowRightStops ≥ judgeRightStops` yield `.decisive_promote`. -/
theorem promote_when_dominant (floors : GateFloors) (inp : JudgeGateInput)
    (hMinS : 0 < floors.minSamples) (hMinC : 0 < floors.minCyclesForUncollected)
    (hNotUncoll : ¬((compare inp).shadowRecords = 0 ∧ floors.minCyclesForUncollected ≤ inp.enabledCycles))
    (hSamples : floors.minSamples ≤ (compare inp).pairedSamples)
    (hDis : (compare inp).disagreements ≠ 0)
    (hBand : inp.bandResolved = true)
    (hWrong : (compare inp).shadowWrongStops ≤ (compare inp).judgeWrongStops)
    (hRight : (compare inp).judgeRightStops ≤ (compare inp).shadowRightStops) :
    evaluateJudgeGate floors inp = .ok .decisive_promote := by
  have h1 : floors.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : floors.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hLt : ¬((compare inp).pairedSamples < floors.minSamples) := Nat.not_lt.mpr hSamples
  have hNotUnder : (decide ((compare inp).shadowWrongStops > (compare inp).judgeWrongStops) ||
      decide ((compare inp).shadowRightStops < (compare inp).judgeRightStops)) = false := by
    have hw : ¬((compare inp).shadowWrongStops > (compare inp).judgeWrongStops) := Nat.not_lt.mpr hWrong
    have hr : ¬((compare inp).shadowRightStops < (compare inp).judgeRightStops) := Nat.not_lt.mpr hRight
    simp [hw, hr]
  have hBandC : (compare inp).bandResolved = true := hBand
  have hQual : ((compare inp).bandResolved && decide ((compare inp).shadowWrongStops ≤ (compare inp).judgeWrongStops) &&
      decide ((compare inp).shadowRightStops ≥ (compare inp).judgeRightStops)) = true := by
    simp [hBandC, hWrong, hRight]
  simp [evaluateJudgeGate, evaluateGate, evaluateVerdict, toGateMetrics, h1, h2, hLt, hNotUnder, hDis, hQual]
  intro hs
  exact Nat.lt_of_not_le fun hle => hNotUncoll ⟨hs, hle⟩

/-- **Unresolved band holds at `continue_sampling`**: even with sample floor met and non-worse
stops, if `bandResolved = false` and `disagreements ≠ 0`, the gate continues sampling. -/
theorem unresolved_band_continues (floors : GateFloors) (inp : JudgeGateInput)
    (hMinS : 0 < floors.minSamples) (hMinC : 0 < floors.minCyclesForUncollected)
    (hNotUncoll : ¬((compare inp).shadowRecords = 0 ∧ floors.minCyclesForUncollected ≤ inp.enabledCycles))
    (hSamples : floors.minSamples ≤ (compare inp).pairedSamples)
    (hDis : (compare inp).disagreements ≠ 0)
    (hBand : inp.bandResolved = false)
    (hWrong : (compare inp).shadowWrongStops ≤ (compare inp).judgeWrongStops)
    (hRight : (compare inp).judgeRightStops ≤ (compare inp).shadowRightStops) :
    evaluateJudgeGate floors inp = .ok .continue_sampling := by
  have h1 : floors.minSamples ≠ 0 := Nat.ne_of_gt hMinS
  have h2 : floors.minCyclesForUncollected ≠ 0 := Nat.ne_of_gt hMinC
  have hLt : ¬((compare inp).pairedSamples < floors.minSamples) := Nat.not_lt.mpr hSamples
  have hNotUnder : (decide ((compare inp).shadowWrongStops > (compare inp).judgeWrongStops) ||
      decide ((compare inp).shadowRightStops < (compare inp).judgeRightStops)) = false := by
    have hw : ¬((compare inp).shadowWrongStops > (compare inp).judgeWrongStops) := Nat.not_lt.mpr hWrong
    have hr : ¬((compare inp).shadowRightStops < (compare inp).judgeRightStops) := Nat.not_lt.mpr hRight
    simp [hw, hr]
  have hBandC : (compare inp).bandResolved = false := hBand
  have hQual : ((compare inp).bandResolved && decide ((compare inp).shadowWrongStops ≤ (compare inp).judgeWrongStops) &&
      decide ((compare inp).shadowRightStops ≥ (compare inp).judgeRightStops)) = false := by
    simp [hBandC]
  simp [evaluateJudgeGate, evaluateGate, evaluateVerdict, toGateMetrics, h1, h2, hLt, hNotUnder, hDis, hQual]
  intro hs
  exact Nat.lt_of_not_le fun hle => hNotUncoll ⟨hs, hle⟩

/-- **Decisive verdicts raise a valid `judgeShadowDecisive` card and self-addressed trigger**. -/
theorem decisive_emits_judge_trigger (selfId : String) (floors : GateFloors) (inp : JudgeGateInput)
    (v : GateVerdict)
    (hEval : evaluateJudgeGate floors inp = .ok v)
    (hDec : v.isDecisive = true)
    (hSelf : isNonEmpty selfId = true) :
    ∃ msg,
      evaluateAndTrigger selfId floors inp = .ok (v, some msg) ∧
      msg.triggerKind = "judgeShadowDecisive" ∧
      msg.card.Valid = true ∧
      msg.address.valid = true ∧
      msg.address.to = some selfId ∧
      msg.address.replyTo = none := by
  have hEval' : evaluateGate floors (toGateMetrics (compare inp) inp.evidenceRefs) = .ok v := hEval
  obtain ⟨card, msg, _, hCardValid, hTrig, hCardEq, hAddrValid, hTo, hReply⟩ :=
    ShadowGate.decisive_raises_card selfId judgeGateSpec floors
      (toGateMetrics (compare inp) inp.evidenceRefs) v hDec judgeGateSpec_valid hSelf
  have hKind : msg.triggerKind = "judgeShadowDecisive" := by
    unfold buildTrigger? at hTrig
    simp [hSelf] at hTrig
    rcases hTrig with ⟨c, _, rfl⟩
    rfl
  refine ⟨msg, ?_, hKind, by simpa [hCardEq] using hCardValid, hAddrValid, hTo, hReply⟩
  show Except.bind (evaluateGate floors (toGateMetrics (compare inp) inp.evidenceRefs))
      (fun v' => pure (v', buildTrigger? selfId judgeGateSpec floors (toGateMetrics (compare inp) inp.evidenceRefs) v')) = .ok (v, some msg)
  rw [hEval']
  change Except.ok (v, buildTrigger? selfId judgeGateSpec floors (toGateMetrics (compare inp) inp.evidenceRefs) v) = .ok (v, some msg)
  rw [hTrig]

/-- **Continue raises no trigger**: `.continue_sampling` produces `none` for the trigger message. -/
theorem continue_emits_no_trigger (selfId : String) (floors : GateFloors) (inp : JudgeGateInput)
    (hEval : evaluateJudgeGate floors inp = .ok .continue_sampling) :
    evaluateAndTrigger selfId floors inp = .ok (.continue_sampling, none) := by
  have hEval' : evaluateGate floors (toGateMetrics (compare inp) inp.evidenceRefs) = .ok .continue_sampling := hEval
  have hNo := (ShadowGate.continue_raises_no_card selfId judgeGateSpec floors
    (toGateMetrics (compare inp) inp.evidenceRefs)).2
  show Except.bind (evaluateGate floors (toGateMetrics (compare inp) inp.evidenceRefs))
      (fun v' => pure (v', buildTrigger? selfId judgeGateSpec floors (toGateMetrics (compare inp) inp.evidenceRefs) v')) = .ok (.continue_sampling, none)
  rw [hEval']
  change Except.ok (GateVerdict.continue_sampling, buildTrigger? selfId judgeGateSpec floors (toGateMetrics (compare inp) inp.evidenceRefs) GateVerdict.continue_sampling) = .ok (GateVerdict.continue_sampling, none)
  rw [hNo]

/-! ## Non-vacuity witnesses -/

private def sampleFloors : GateFloors :=
  { minSamples := 2, minCyclesForUncollected := 2, silenceDefault := .wait, reminderSchedule := "owner-cadence" }

private def samplePromoteInput : JudgeGateInput :=
  { rows :=
      [ ⟨"t1", 1, "checksFailed", some .stuck, some .progressing⟩
      , ⟨"t2", 1, "checksFailed", some .progressing, some .stuck⟩ ]
  , ends :=
      [ ⟨"t1", "done", none, true⟩
      , ⟨"t2", "blocked", some "checksFailed", false⟩ ]
  , enabledCycles := 3
  , bandResolved := true
  , evidenceRefs := ["round-t1-1", "round-t2-1"] }

private def sampleDeleteInput : JudgeGateInput :=
  { rows :=
      [ ⟨"t1", 1, "checksFailed", some .progressing, some .stuck⟩
      , ⟨"t2", 1, "checksFailed", some .stuck, some .progressing⟩ ]
  , ends :=
      [ ⟨"t1", "done", none, true⟩
      , ⟨"t2", "blocked", some "checksFailed", false⟩ ]
  , enabledCycles := 3
  , bandResolved := true
  , evidenceRefs := ["round-t1-1"] }

private def sampleUncollectedInput : JudgeGateInput :=
  { rows := [⟨"t1", 1, "checksFailed", some .stuck, none⟩]
  , ends := [⟨"t1", "done", none, true⟩]
  , enabledCycles := 2
  , bandResolved := true }

private def sampleUnresolvedBandInput : JudgeGateInput :=
  { samplePromoteInput with bandResolved := false }

private def sampleZeroDisInput : JudgeGateInput :=
  { rows :=
      [ ⟨"t1", 1, "checksFailed", some .stuck, some .stuck⟩
      , ⟨"t2", 1, "checksFailed", some .progressing, some .progressing⟩ ]
  , ends := samplePromoteInput.ends
  , enabledCycles := 3
  , bandResolved := true }

/-- Witness for `judgeGateSpec_valid`, `disagreements_le_paired`, and `zero_floor_refused`. -/
example :
    judgeGateSpec.Valid = true ∧
    (compare samplePromoteInput).disagreements ≤ (compare samplePromoteInput).pairedSamples ∧
    evaluateJudgeGate { sampleFloors with minSamples := 0 } samplePromoteInput = .error .zeroFloor := by
  refine ⟨judgeGateSpec_valid, disagreements_le_paired _, rfl⟩

/-- Witness for `futile_uncollected_when_no_shadow`, `underperforms_deletes`,
`promote_when_dominant`, `unresolved_band_continues`, and `futile_zero_disagreement`. -/
example :
    evaluateJudgeGate sampleFloors sampleUncollectedInput = .ok .futile_uncollected ∧
    evaluateJudgeGate sampleFloors sampleDeleteInput = .ok .decisive_delete ∧
    evaluateJudgeGate sampleFloors samplePromoteInput = .ok .decisive_promote ∧
    evaluateJudgeGate sampleFloors sampleUnresolvedBandInput = .ok .continue_sampling ∧
    evaluateJudgeGate sampleFloors sampleZeroDisInput = .ok .futile_zero_disagreement :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Witness for `decisive_emits_judge_trigger` and `continue_emits_no_trigger`. -/
example :
    (∃ msg,
      evaluateAndTrigger "steward:proj" sampleFloors samplePromoteInput = .ok (.decisive_promote, some msg) ∧
      msg.triggerKind = "judgeShadowDecisive" ∧
      msg.card.Valid = true) ∧
    evaluateAndTrigger "steward:proj" sampleFloors sampleUnresolvedBandInput = .ok (.continue_sampling, none) := by
  refine ⟨?_, ?_⟩
  · have hEval : evaluateJudgeGate sampleFloors samplePromoteInput = .ok .decisive_promote := rfl
    obtain ⟨msg, hTrig, hKind, hValid, _⟩ :=
      decisive_emits_judge_trigger "steward:proj" sampleFloors samplePromoteInput .decisive_promote hEval rfl (by decide)
    exact ⟨msg, hTrig, hKind, hValid⟩
  · exact continue_emits_no_trigger "steward:proj" sampleFloors sampleUnresolvedBandInput rfl

/-- **Malformed `LUNG_JUDGE_GATE_FLOORS` JSON is refused by `evalGateJson` and exits 2 in `sayWithGate`.** -/
theorem evalGateJson_bad_json (text rawFloors : String) (hostOpt : Option String) (e : String)
    (hParse : Json.parse rawFloors = .error e) :
    evalGateJson text rawFloors hostOpt = .error e ∧
    (sayWithGate text rawFloors hostOpt).exit = 2 ∧
    (sayWithGate text rawFloors hostOpt).out = [] := by
  simp [evalGateJson, sayWithGate, bind, Except.bind, hParse]

/-- **Valid `evalGateJson` output exits 0 and emits the merged `shadow_gate` line in `sayWithGate`.** -/
theorem sayWithGate_ok (text rawFloors : String) (hostOpt : Option String) (gateJ : Json)
    (hOk : evalGateJson text rawFloors hostOpt = .ok gateJ) :
    (sayWithGate text rawFloors hostOpt).exit = 0 ∧
    (sayWithGate text rawFloors hostOpt).err = [] ∧
    (sayWithGate text rawFloors hostOpt).out = [((JudgeReport.reportOfText text).mergeObj (Json.mkObj [("shadow_gate", gateJ)])).compress] := by
  simp [sayWithGate, hOk]

/-- **A zero floor or invalid `GateFloors` in `evalGateJson` is refused and exits 2 in `sayWithGate`.** -/
theorem evalGateJson_bad_floors (text rawFloors : String) (hostOpt : Option String)
    (j : Json) (minSamples minCycles : Nat)
    (hParse : Json.parse rawFloors = .ok j)
    (hMinS : j.getObjValAs? Nat "min_samples" = .ok minSamples)
    (hMinC : j.getObjValAs? Nat "min_cycles_for_uncollected" = .ok minCycles)
    (hZero : minSamples = 0 ∨ minCycles = 0) :
    ∃ err, evalGateJson text rawFloors hostOpt = .error err ∧
      (sayWithGate text rawFloors hostOpt).exit = 2 ∧
      (sayWithGate text rawFloors hostOpt).out = [] := by
  have hMk : mkGateFloors? minSamples minCycles
      (((j.getObjValAs? String "silence_default").toOption.bind SilenceDefault.ofName?).getD .wait)
      ((j.getObjValAs? String "reminder_schedule").toOption.getD "owner-cadence") = .error .zeroFloor := by
    rcases hZero with h0 | h0 <;> simp [mkGateFloors?, h0]
  refine ⟨"zero floor or blank reminder_schedule", ?_, ?_, ?_⟩ <;>
    simp [evalGateJson, sayWithGate, bind, Except.bind, hParse, hMinS, hMinC, hMk]

/-- Non-vacuity witness for `evalGateJson_bad_json`: a concrete `.error` from `Json.parse` exits 2 with empty stdout. -/
example (e : String) (hP : Json.parse "not-json" = .error e) :
    (sayWithGate "" "not-json" none).exit = 2 ∧
    (sayWithGate "" "not-json" none).out = [] :=
  ⟨(evalGateJson_bad_json "" "not-json" none e hP).2.1,
   (evalGateJson_bad_json "" "not-json" none e hP).2.2⟩

/-- Non-vacuity witness for `evalGateJson_bad_floors`: a zero floor exits 2 with empty stdout. -/
example (hP : Json.parse "{\"min_samples\":0,\"min_cycles_for_uncollected\":2}" =
      .ok (Json.mkObj [("min_samples", (0 : Json)), ("min_cycles_for_uncollected", (2 : Json))])) :
    ∃ err, evalGateJson "" "{\"min_samples\":0,\"min_cycles_for_uncollected\":2}" none = .error err ∧
      (sayWithGate "" "{\"min_samples\":0,\"min_cycles_for_uncollected\":2}" none).exit = 2 ∧
      (sayWithGate "" "{\"min_samples\":0,\"min_cycles_for_uncollected\":2}" none).out = [] :=
  evalGateJson_bad_floors "" "{\"min_samples\":0,\"min_cycles_for_uncollected\":2}" none
    (Json.mkObj [("min_samples", (0 : Json)), ("min_cycles_for_uncollected", (2 : Json))]) 0 2
    hP rfl rfl (Or.inl rfl)

example (text rawFloors : String) (hostOpt : Option String) (gateJ : Json)
    (h : evalGateJson text rawFloors hostOpt = .ok gateJ) :
    (sayWithGate text rawFloors hostOpt).exit = 0 :=
  (sayWithGate_ok text rawFloors hostOpt gateJ h).1

/-- **Unreadable trail in `runOutput` emits `JudgeReport.say path none` (exit 2, empty stdout).** -/
theorem runOutput_unreadable (path : String) (floorsEnv hostEnv : Option String) :
    runOutput path none floorsEnv hostEnv = JudgeReport.say path none := rfl

/-- **Absent or blank `LUNG_JUDGE_GATE_FLOORS` in `runOutput` emits baseline `JudgeReport.say path (some text)`.** -/
theorem runOutput_no_floors (path text : String) (floorsEnv hostEnv : Option String)
    (hEmpty : nonEmptyEnv floorsEnv = none) :
    runOutput path (some text) floorsEnv hostEnv = JudgeReport.say path (some text) := by
  simp [runOutput, hEmpty]

/-- **Configured `LUNG_JUDGE_GATE_FLOORS` in `runOutput` dispatches to `sayWithGate` with normalized `LUNG_HOST`.** -/
theorem runOutput_with_floors (path text rawFloors : String) (floorsEnv hostEnv : Option String)
    (hFloors : nonEmptyEnv floorsEnv = some rawFloors) :
    runOutput path (some text) floorsEnv hostEnv = sayWithGate text rawFloors (nonEmptyEnv hostEnv) := by
  simp [runOutput, hFloors]

/-- Non-vacuity witnesses for `runOutput_unreadable`, `runOutput_no_floors`, and `runOutput_with_floors`. -/
example :
    runOutput "/missing" none (some "{}") (some "h1") = JudgeReport.say "/missing" none ∧
    runOutput "/trail" (some "") none (some "h1") = JudgeReport.say "/trail" (some "") ∧
    runOutput "/trail" (some "") (some "") (some "h1") = JudgeReport.say "/trail" (some "") ∧
    runOutput "/trail" (some "") (some "not-json") (some "") = sayWithGate "" "not-json" none :=
  ⟨rfl, rfl, rfl, rfl⟩

end LungSpec.JudgeShadowGate
