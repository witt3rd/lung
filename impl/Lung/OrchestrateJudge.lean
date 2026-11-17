import Lean.Data.Json
import VbmOrchestrator
import LungSpec.OrchJudge
import LungSpec.JudgeSteps
import Lung.Spend
/-! # The orchestrator's judge port: is the repair loop converging?

After a round fails validation the machine asks one question: are the rounds so far converging on what the task asks? This port asks it of the decision model (the one HTTP path the money step already uses) and
returns what the spec says. The state is the four keys `LungSpec.OrchJudge.stateKeys` names: the task as it was given, the WHOLE failure the last round was given (text for the model to read; no code parses it),
the round, and what the task has spent as dollars. The reply is read by `LungSpec.JudgeRun.judgmentsOf` (a reply that does not decode is `failed`) and decided by `LungSpec.OrchJudge.answerOf`: `progressing` only
on a confident high answer, `stuck` only on a confident low one, `unavailable` otherwise, which the machine reads as `stuck`, so a judge that cannot be reached CLOSES the task (fail closed). Every call is
audited in the same trail the money step writes. This module decides nothing: it builds the request and performs it; what it would decide (whether a call is made, what a missing reply stands for, the answer) is `LungSpec.JudgeSteps`. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateJudge
open Lean VbmOrchestrator

/-- Where the decision model is and how to reach it. -/
structure Config where
  model : String
  url : String
  /-- Empty: no key, so no call is made and the answer is `unavailable`. -/
  key : String
  /-- The call's deadline in ms (`Lung.Judge.deadline`); 0: the substrate cannot take the bound, no call is made. -/
  bound : UInt32
  /-- Where each call is audited (the same trail the money step writes); none: not recorded. -/
  trail : Option String := none

/-- The orchestrator's question set as the wire carries it. -/
def wireQuestions : List (String × LungSpec.JudgeWire.Question) :=
  [(LungSpec.OrchJudge.progress.key, LungSpec.JudgeWire.Question.noul LungSpec.OrchJudge.progress.asks "" "")]

/-- The state the question is asked about: `LungSpec.OrchJudge.stateKeys`, each with what it says it carries. -/
def stateOf (task failure : String) (round spent : Nat) : Json :=
  Json.mkObj
    [ (LungSpec.OrchJudge.taskKey.name, Json.str task)
    , (LungSpec.OrchJudge.failureKey.name, Json.str failure)
    , (LungSpec.OrchJudge.roundKey.name, Json.str (toString round))
    , (LungSpec.OrchJudge.spentKey.name, Json.str (LungSpec.Money.toDecimal spent)) ]

/-- **Ask the decision model**, and decide with the spec's table. `task` is the item's intent; `fb` the failure the last round was given (carried whole); `spent` the task's picodollars so far. -/
def ask (c : Config) (task : String) (round : Nat) (fb : Feedback) (spent : Nat) : IO Event := do
  let st := stateOf task fb.text round spent
  let reply ← match LungSpec.JudgeSteps.callBound c.bound with
    | none => pure none
    | some b => Lung.Spend.call c.model c.url c.key st b wireQuestions
  let js := LungSpec.JudgeSteps.judgmentsOfReply reply wireQuestions
  let u := LungSpec.JudgeSteps.usageOfReply reply
  if let some t := c.trail then
    Lung.Judge.appendRecord t (LungSpec.JudgeRun.record "orchestrator" (some (Lung.sha256Hex st.compress)) js u)
  pure (.judged (LungSpec.JudgeSteps.answerOfJudgments js))

/-- The configuration from the environment, as the money step reads it (`LUNG_JUDGE_MODEL`, `LUNG_JUDGE_URL`, the provider key) and the judge's own deadline. -/
def configFromEnv : IO Config := do
  let bound := match Lung.Judge.deadline (← Lung.Judge.timeoutMs) with
    | some b => b
    | none => 0
  pure { model := (← IO.getEnv "LUNG_JUDGE_MODEL").getD Lung.Judge.defaultModel, url := (← IO.getEnv "LUNG_JUDGE_URL").getD Lung.Judge.defaultUrl,
         key := (← IO.getEnv "OPENROUTER_API_KEY").getD "", bound, trail := some (← Lung.Spend.trail) }

end Lung.OrchestrateJudge
