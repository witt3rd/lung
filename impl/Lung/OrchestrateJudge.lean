import LeanJson.Compat
import VbmOrchestrator
import LungSpec.OrchJudge
import LungSpec.JudgeSteps
import LungSpec.JudgeShadow
import LungSpec.JudgeRead
import LungSpec.JudgeRound
import Lung.Spend
/-! # The orchestrator's judge port: is the repair loop converging?

After a round fails validation the machine asks one question: are the rounds so far converging on what the task asks? This port asks it of the decision model (the one HTTP path the money step already uses) and
returns what the spec says. The state is the four keys `LungSpec.OrchJudge.stateKeys` names: the task as it was given, the WHOLE failure the last round was given (text for the model to read; no code parses it),
the round, and what the task has spent as dollars. The reply is read by `LungSpec.JudgeRun.judgmentsOf` (a reply that does not decode is `failed`) and decided by `LungSpec.OrchJudge.answerOf`: `progressing` only
on a confident high answer, `stuck` only on a confident low one, `unavailable` otherwise, which the machine reads as `stuck`, so a judge that cannot be reached CLOSES the task (fail closed). Every call is
audited in the same trail the money step writes.

**The shadow** (`LungSpec.JudgeShadow`, behind the host profile's `judge_shadow_model`, absent = OFF = no extra call and no extra byte written): after the Judge's call, the same facts go to a decisions model and its decoded answer is APPENDED to the trail (`LungSpec.JudgeRound.trailOf`) as a `{"shadow": ...}` line beside the Judge's own record. The event this port returns is `LungSpec.JudgeShadow.decisionOf`: the Judge's answer alone, whatever the shadow said, was refused, or timed out. The shadow's cost is in its record (`cost_pico`) and is not added to the task's spend. It shares the Judge's own deadline (`bound`). Any error (network, refusal, timeout) is a record with `refused` set.

**Every judged round writes one `{"round": ...}` record** (`LungSpec.JudgeRound`), shadow or not: the feedback's kind, the spend, the Judge's probability and what it would decide (the band kept: `unsettled` is an answer in the band, `unreached` a call that did not answer; both reach the machine as `unavailable`),
the decision model's whole answer and its would-be decision, and the event. The entry point writes `{"end": ...}` once; `lung-judge-report` joins them.

This module decides nothing: it builds the request and performs it; what it would decide (whether a call is made, what a missing reply stands for, the answer) is `LungSpec.JudgeSteps`. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateJudge
open LeanJson.Compat VbmOrchestrator

/-- Where the decision model is and how to reach it (`LungSpec.JudgeSteps.Config`). -/
abbrev Config := LungSpec.JudgeSteps.Config

/-- The orchestrator's question set as the wire carries it (`LungSpec.JudgeSteps.wireQuestions`). -/
abbrev wireQuestions : List (String × LungSpec.JudgeWire.Question) :=
  LungSpec.JudgeSteps.wireQuestions

/-- **The shadow step**: what the plan says to call (`LungSpec.JudgeShadow.callPlan`: no model, no key, no trail or a zero bound is no call), the call, the typed decode of its reply, and the record appended to the trail. Any failure is a refusal in
the record; this never throws and returns the decoded answer only so that the caller can hand it to `decisionOf`, which ignores it. -/
def shadowStep (c : Config) (facts : LungSpec.JudgeShadow.Facts) : IO (Option (String × LungSpec.JudgeShadow.Decoded)) := do
  (LungSpec.JudgeShadow.callPlan c.shadowModel c.key c.trail.isSome c.bound facts).mapM fun call => do
    let d ← ((LungSpec.JudgeShadow.decodeReply ∘ LungSpec.JudgeRead.replyOf) <$>
      Lung.Judge.post c.url c.key call.body call.bound) <|> pure LungSpec.JudgeShadow.noReply
    pure (call.model, d)

/-- **Ask the decision model**, with `combine` as the one place the Judge's judgments and the shadow's answer meet. `ask` is this with `LungSpec.JudgeShadow.decisionOf`; the suite runs it with a `combine` that lets the shadow decide, to see its cases fail. -/
def askWith (combine : List (String × LungSpec.Judge.Judgment) → LungSpec.JudgeShadow.Decoded → JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : Feedback) (spent : Nat) : IO Event := do
  let (body?, stJson) := LungSpec.JudgeSteps.orchCallInput c.bound c.model c.key task fb.text round spent
  let replyC ← body?.bindM fun body => LungSpec.JudgeRead.replyOf <$> Lung.Judge.post c.url c.key body c.bound
  let js := LungSpec.JudgeSteps.orchJudgmentsOfReply replyC
  let shadow ← shadowStep c ⟨task, fb.text, round, spent⟩
  let event := combine js (LungSpec.JudgeRound.decodedOf shadow)
  let records := LungSpec.JudgeRound.trailOf ⟨c.taskId, round, fb.kind, spent, Lung.sha256Hex stJson⟩
    c.thresholds js (LungSpec.JudgeSteps.usageOfReply replyC) shadow event
  (LungSpec.JudgeSteps.trailWrites c.trail records).forM fun (t, parent, lines) =>
    lines.forM fun line =>
      try
        IO.FS.createDirAll parent
        Lung.appendDurable t line
      catch _ => pure ()
  pure (.judged event)

/-- **Ask the decision model**, and decide with the spec's table. `task` is the item's intent; `fb` the failure the last round was given (carried whole); `spent` the task's picodollars so far. The shadow, when the profile turns it on, is recorded and
never decides (`LungSpec.JudgeShadow.decisionOf_ignores_shadow`). -/
def ask (c : Config) (task : String) (round : Nat) (fb : Feedback) (spent : Nat) : IO Event :=
  askWith LungSpec.JudgeShadow.decisionOf c task round fb spent

/-- The host profile's JSON, or none when it cannot be read or is not JSON (then the shadow is OFF). -/
def readProfile : IO (Option LeanJson.Compat.Json) := do
  let envVals ← LungSpec.JudgeSteps.profileEnvNames.mapM fun n => (IO.getEnv n : IO (Option String))
  pure (LungSpec.JudgeSteps.profileOfText (← Lung.Judge.readText? (LungSpec.JudgeSteps.hostProfilePathOfEnv envVals)))

/-- The configuration from the environment, as the money step reads it (`LUNG_JUDGE_MODEL`, `LUNG_JUDGE_URL`, the provider key) and the judge's own deadline. -/
def configFromEnv (taskId : String) : IO Config := do
  let cfg ← Lung.Judge.config
  let prof ← readProfile
  pure (LungSpec.JudgeSteps.configOf cfg (← Lung.Spend.trail)
    (LungSpec.JudgeShadow.modelOfProfile prof) (LungSpec.JudgeRound.thresholdsOfProfile prof) taskId)

end Lung.OrchestrateJudge
