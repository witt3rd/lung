import Lean.Data.Json
import VbmOrchestrator
import LungSpec.OrchJudge
import LungSpec.JudgeSteps
import LungSpec.JudgeShadow
import LungSpec.JudgeRead
import LungSpec.JudgeRound
import LungSpec.RouteRead
import Lung.Spend
/-! # The orchestrator's judge port: is the repair loop converging?

After a round fails validation the machine asks one question: are the rounds so far converging on what the task asks? This port asks it of the decision model (the one HTTP path the money step already uses) and
returns what the spec says. The state is the four keys `LungSpec.OrchJudge.stateKeys` names: the task as it was given, the WHOLE failure the last round was given (text for the model to read; no code parses it),
the round, and what the task has spent as dollars. The reply is read by `LungSpec.JudgeRun.judgmentsOf` (a reply that does not decode is `failed`) and decided by `LungSpec.OrchJudge.answerOf`: `progressing` only
on a confident high answer, `stuck` only on a confident low one, `unavailable` otherwise, which the machine reads as `stuck`, so a judge that cannot be reached CLOSES the task (fail closed). Every call is
audited in the same trail the money step writes.

**The shadow** (`LungSpec.JudgeShadow`, behind the host profile's `judge_shadow_model`, absent = OFF = no extra call and no extra byte written): after the Judge's call, the same facts go to a decisions model and its decoded answer is APPENDED to the trail as a `{"shadow": ...}` line beside the Judge's own record. The event this port returns is `LungSpec.JudgeShadow.decisionOf`: the Judge's answer alone, whatever the shadow said, was refused, or timed out. The shadow's cost is in its record (`cost_pico`) and is not added to the task's spend. Its bound is the profile's `judge_shadow_timeout_ms` (`docs/limits.md`). Any error (network, refusal, timeout) is a record with `refused` set.

**Every judged round writes one `{"round": ...}` record** (`LungSpec.JudgeRound`), shadow or not: the feedback's kind, the spend, the Judge's probability and what it would decide (the band kept: `unsettled` is an answer in the band, `unreached` a call that did not answer; both reach the machine as `unavailable`),
the decision model's whole answer and its would-be decision, and the event. The entry point writes `{"end": ...}` once; `lung-orchestrate judge-report` joins them.

This module decides nothing: it builds the request and performs it; what it would decide (whether a call is made, what a missing reply stands for, the answer) is `LungSpec.JudgeSteps`. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateJudge
open Lean VbmOrchestrator

/-- Where the decision model is and how to reach it. -/
structure Config where
  model : String
  url : String
  /-- Empty: no key, so no call is made and the answer is `unavailable`. -/
  key : String
  /-- The call's deadline in ms (`LungSpec.JudgeRead.Config.deadline`); 0: the substrate cannot take the bound, no call is made. -/
  bound : UInt32
  /-- Where each call is audited (the same trail the money step writes); none: not recorded. -/
  trail : Option String := none
  /-- The host profile's `judge_shadow_model`; none: the shadow is OFF and no call is made. -/
  shadowModel : Option String := none
  /-- The shadow call's bound in ms (`judge_shadow_timeout_ms`); 0: no call. -/
  shadowBound : UInt32 := 0
  /-- The task's id, written in each round record so a round can be joined to the task's end (`LungSpec.JudgeReport`). -/
  taskId : String := ""
  /-- The host profile's `judge_thresholds` (`LungSpec.JudgeRound.thresholdsOfProfile`): used only to READ the answers into the round record; the machine's event still comes from `LungSpec.JudgeSteps.answerOfJudgments`. -/
  thresholds : Option LungSpec.Judge.Thresholds := some LungSpec.Judge.Thresholds.default

/-- The orchestrator's question set as the wire carries it. -/
def wireQuestions : List (String × LungSpec.JudgeWire.Question) :=
  [(LungSpec.OrchJudge.progress.key, LungSpec.OrchJudge.progressWire)]

/-- The state the question is asked about: `LungSpec.OrchJudge.stateKeys`, each with what it says it carries. -/
def stateOf (task failure : String) (round spent : Nat) : Json :=
  Json.mkObj
    [ (LungSpec.OrchJudge.taskKey.name, Json.str task)
    , (LungSpec.OrchJudge.failureKey.name, Json.str failure)
    , (LungSpec.OrchJudge.roundKey.name, Json.str (toString round))
    , (LungSpec.OrchJudge.spentKey.name, Json.str (LungSpec.Money.toDecimal spent)) ]

/-- **The shadow step**: what the plan says to call (`LungSpec.JudgeShadow.callPlan`: no model, no key, no trail or a zero bound is no call), the call, the typed decode of its reply, and the record appended to the trail. Any failure is a refusal in
the record; this never throws and returns the decoded answer only so that the caller can hand it to `decisionOf`, which ignores it. -/
def shadowStep (c : Config) (facts : LungSpec.JudgeShadow.Facts) (judge : JudgeAnswer) (stateHash : String) : IO (Option (String × LungSpec.JudgeShadow.Decoded)) := do
  match LungSpec.JudgeShadow.callPlan c.shadowModel c.key c.trail.isSome c.shadowBound facts with
  | none => pure none
  | some call =>
    let d ← (do
      let reply ← Lung.Judge.send c.url c.key call.bound (some call.body)
      pure (LungSpec.JudgeShadow.decodeReply reply)) <|> pure LungSpec.JudgeShadow.noReply
    if let some t := c.trail then
      Lung.Judge.appendRecord t (LungSpec.JudgeShadow.recordOf call.model facts.round judge (some stateHash) LungSpec.JudgeShadow.Thresholds.default d)
    pure (some (call.model, d))

/-- **Ask the decision model**, with `combine` as the one place the Judge's judgments and the shadow's answer meet. `ask` is this with `LungSpec.JudgeShadow.decisionOf`; the suite runs it with a `combine` that lets the shadow decide, to see its cases fail. -/
def askWith (combine : List (String × LungSpec.Judge.Judgment) → LungSpec.JudgeShadow.Decoded → JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : Feedback) (spent : Nat) : IO Event := do
  let st := stateOf task fb.text round spent
  let reply ← match LungSpec.JudgeSteps.callBound c.bound with
    | none => pure none
    | some b => Lung.Judge.send c.url c.key b (LungSpec.JudgeRead.requestFor c.model c.key (some st) wireQuestions)
  let js := LungSpec.JudgeSteps.judgmentsOfReply reply wireQuestions
  let u := LungSpec.JudgeSteps.usageOfReply reply
  let h := Lung.sha256Hex st.compress
  if let some t := c.trail then
    Lung.Judge.appendRecord t (LungSpec.JudgeRun.record "orchestrator" (some h) js u)
  let shadow ← shadowStep c ⟨task, fb.text, round, spent⟩ (LungSpec.JudgeSteps.answerOfJudgments js) h
  let event := combine js ((shadow.map (·.2)).getD LungSpec.JudgeShadow.noReply)
  -- ONE typed record per judged round (`LungSpec.JudgeRound.roundJson`): the round's feedback kind and spend, the Judge's and the decision model's answers, what each WOULD decide, and the event the machine was given
  if let some t := c.trail then
    Lung.Judge.appendRecord t (LungSpec.JudgeRound.roundJson ⟨c.taskId, round, fb.kind, spent, h⟩ c.thresholds
      (LungSpec.OrchJudge.judgmentOf js LungSpec.OrchJudge.progress.key) shadow event)
  pure (.judged event)

/-- **Ask the decision model**, and decide with the spec's table. `task` is the item's intent; `fb` the failure the last round was given (carried whole); `spent` the task's picodollars so far. The shadow, when the profile turns it on, is recorded and
never decides (`LungSpec.JudgeShadow.decisionOf_ignores_shadow`). -/
def ask (c : Config) (task : String) (round : Nat) (fb : Feedback) (spent : Nat) : IO Event :=
  askWith LungSpec.JudgeShadow.decisionOf c task round fb spent

/-- The host profile's JSON, or none when it cannot be read or is not JSON (then the shadow is OFF). -/
def readProfile : IO (Option Lean.Json) := do
  let path := LungSpec.RouteRead.profilePath (← IO.getEnv "LUNG_HOST_PROFILE") (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  let text ← (do pure (some (← IO.FS.readFile path))) <|> pure none
  pure (text.bind LungSpec.JudgeRead.parseJson)

/-- The configuration from the environment, as the money step reads it (`LUNG_JUDGE_MODEL`, `LUNG_JUDGE_URL`, the provider key) and the judge's own deadline. -/
def configFromEnv : IO Config := do
  let cfg ← Lung.Judge.config
  let prof ← readProfile
  pure { model := cfg.model, url := cfg.url, key := cfg.key, bound := LungSpec.SpendRead.bound cfg.deadline, trail := some (← Lung.Spend.trail),
         shadowModel := LungSpec.JudgeShadow.modelOfProfile prof, shadowBound := LungSpec.JudgeShadow.boundOfProfile prof,
         thresholds := LungSpec.JudgeRound.thresholdsOfProfile prof }

end Lung.OrchestrateJudge
