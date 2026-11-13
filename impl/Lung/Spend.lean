import Lean.Data.Json
import LungSpec
import Lung.Judge
import Lung.Durable
import Lung.Breaker
/-! # The run's money, enforced (decision 0032, part 3)

`LungSpec.Spend` is the arithmetic (the account, the allowance, the fuse, `plan`, the truth table `resolve`),
`LungSpec.Money` the exact reading of a provider's reported cost, and `LungSpec.SpendRun` the settings, the step after a
reply, the checkpoint's two questions and the typed stop. This module is the handler for that step. It decides nothing:
every decision is one of those spec functions, and this file only reads the world and performs what they say.

* **It keeps the account** (`Ctx`): the exact picodollars spent, the call count, the last call's cost, whether a cost
  became unknowable, and the number of extensions taken so far (`k`, which the checkpoint is computed from). The account is
  the run's, in memory (`Lung.Interp.Env.money`), and it ends with the process: what a run's end records is the typed stop
  (below), and what a *calibration* reads is the judge's own trail (`judgments.jsonl`, one record per checkpoint, appended
  here exactly as `lung-agent judge` appends). The journal's per-call records now carry each call's exact picodollars (`pc`, `LungSpec.CallNumbers.Call.pico`, read back by `spentOf`); carrying them into the
  pool's outcome events is the next stage of decision 0032 (the fleet ledger), not this one.
* **It asks the decision model at a checkpoint** (`afterReply`, in its `ask` branch): the request is `LungSpec.JudgeRun.requestOf` over
  `LungSpec.SpendRun.questions` (the two questions of `LungSpec.SpendQuestions`) with the state `state` (`task`, `spent`,
  `allowance`, `recent`). The call is the one HTTP path this repository has (`Lung.httpPost`, `substrate/http.c`: no new
  C); the reply is read by `LungSpec.JudgeRun.judgmentsOf` (fail-closed: a call that could not be made, or a reply that
  does not decode, is `failed` for both questions); and the record of the call is appended to `$LUNG_HOME/judgments.jsonl`
  exactly as `lung-agent judge` appends it (`LungSpec.JudgeRun.record`), so a calibration reads the checkpoint's questions
  beside the others.
* **It reports the decision** (`afterReply`): `Spend.Step.continue` (go on), `ask` (the judge's two answers decide, then
  `extend` or a stop), or a stop. The stop is one of the harness's own kinds (`LungSpec.SpendRun.stopOutcome`), recorded as
  the run's end like any other (`LungSpec.System.endOutcome`).

**It never throws.** No key, no network, a non-200, a timeout, a reply that does not decode: the judgement is `failed`,
and a failed judgement **extends** (`Spend.resolve_failed_left`: the fuse is the backstop, and killing productive work is
the failure this design exists to end). A money setting that cannot be read never reaches here: the handler refuses it
before the run starts (`Lung.Limits.moneyRefusal`, exit 2).

The environment this file reads, and nothing else: `LUNG_JUDGE_URL`, `LUNG_JUDGE_MODEL`, `OPENROUTER_API_KEY` and
`LUNG_JUDGE_TIMEOUT_MS` (all four `impl/Lung/Judge.lean`'s, reused: one judge, one endpoint, one deadline) and `LUNG_HOME`
(where the audit trail lives). -/
open Lean LungSpec

namespace Lung.Spend

/-- **The run's money, as the handler keeps it**: the spec's `Account` (exact picodollars, the last call's cost, whether a
cost became unknowable) and the number of extensions the judge has granted so far (`k`, from which the checkpoint is
computed: `Spend.Limits.checkpoint`). -/
structure Ctx where
  /-- The exact account: what the run has spent, in picodollars. -/
  account : LungSpec.Spend.Account := ⟨0, 0, 0, false⟩
  /-- The extensions taken so far: `Spend.plan` reads the checkpoint from it. -/
  k : Nat := 0
  deriving DecidableEq, Repr

/-- **The money a run starts with**: nothing spent, no call yet, no extension. -/
def Ctx.initial : Ctx := ⟨⟨0, 0, 0, false⟩, 0⟩

/-- **One call's usage as the spec reads it**: the prompt and cached tokens and the completion tokens the provider
reported. The reported cost is handed to `LungSpec.SpendRun.callCost` separately (it is the provider's own number); the
counts are what the route's prices are applied to when it reported none. `none` — no usage report at all — stays `none`:
a provider that reported neither a cost nor a token count has priced nothing, and `callCost` makes that `unpriced`
(`LungSpec.SpendRun.callCost_no_usage`) rather than a zero. A count the provider left out of a report it did make is `0`
for that arithmetic (it reported the call and not the count). -/
def usageOf (u : Option VbmLlm.OpenAI.Usage) : Option LungSpec.Spend.Usage :=
  match u with
  | none => none
  | some x =>
    some { prompt := x.promptTokens.getD 0
           cached := x.cachedTokens.getD 0
           completion := x.completionTokens.getD 0
           reported := none }

/-- **The state a checkpoint's questions are asked about** (`LungSpec.SpendQuestions.stateKeys`): the item's intent (the
first message of the run, verbatim), what the run has spent and the allowance, as dollars the model reads, and `recent` —
the last events of the run as text. No code parses `recent`; it is what the judge reads (AGENTS.md: a decision never comes
from reading prose, and here the prose is the model's to read). -/
def state (intent : String) (spent allowance : Nat) (recent : String) : Json :=
  Json.mkObj
    [ (LungSpec.SpendQuestions.taskKey.name, Json.str intent)
    , (LungSpec.SpendQuestions.spentKey.name, Json.str (LungSpec.Money.toDecimal spent))
    , (LungSpec.SpendQuestions.allowanceKey.name, Json.str (LungSpec.Money.toDecimal allowance))
    , (LungSpec.SpendQuestions.recentKey.name, Json.str recent) ]

/-- **The state carries exactly the four keys** `LungSpec.SpendQuestions.stateKeys` names, each with what it says it
carries: the intent as it was given, and the two amounts as dollars. -/
theorem state_keys (intent : String) (spent allowance : Nat) (recent : String) :
    (state intent spent allowance recent).getObjVal? LungSpec.SpendQuestions.taskKey.name = .ok (Json.str intent) ∧
    (state intent spent allowance recent).getObjVal? LungSpec.SpendQuestions.spentKey.name
        = .ok (Json.str (LungSpec.Money.toDecimal spent)) ∧
    (state intent spent allowance recent).getObjVal? LungSpec.SpendQuestions.allowanceKey.name
        = .ok (Json.str (LungSpec.Money.toDecimal allowance)) ∧
    (state intent spent allowance recent).getObjVal? LungSpec.SpendQuestions.recentKey.name
        = .ok (Json.str recent) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The two questions a checkpoint asks**: `LungSpec.SpendRun.questions` — `progress` and `success`, each the wording of
`LungSpec.SpendQuestions`. -/
def questions : List (String × JudgeWire.Question) := LungSpec.SpendRun.questions

/-- The audit trail of the judge's calls: the same file `lung-agent judge` appends to (`Lung.Judge.trailPath`). -/
def trail : IO String := Lung.Judge.trailPath

/-- **One judge call**: the two questions and the state, posted through the one HTTP path with the substrate's deadline
(`Lung.Judge.deadline`: a bound that does not fit is refused, never wrapped). `none` when no key is set, when the call
failed, or when the reply is not JSON — each of them the fail-closed `failed` judgement below, never an answer. -/
def call (model url key : String) (st : Json) (bound : UInt32) (qs : List (String × JudgeWire.Question) := questions) : IO (Option Json) := do
  if key.isEmpty then return none
  try
    let body := LungSpec.JudgeRun.requestBody (LungSpec.JudgeRun.requestOf model st qs)
    let reply ← Lung.httpPost url key body bound
    return (Json.parse reply).toOption
  catch _ => return none

/-- **The judgements of a checkpoint**: the two answers of the reply, `failed` for each the reply did not give
(`LungSpec.JudgeRun.judgmentsOf`, the fail-closed reading of a whole set); and with no reply at all, the same reading of a
reply that carries nothing, which is `failed` for both (`LungSpec.JudgeRun.set_judgments_failed`). Nothing here reads a
reply's text: the answers are `JudgeWire.decode`'s. -/
def judgments (reply : Option Json) : List (String × Judge.Judgment) :=
  match reply with
  | none => LungSpec.JudgeRun.judgmentsOf "" (Json.mkObj []) questions
  | some r => LungSpec.JudgeRun.judgmentsOf "" r questions

/-- **What the run does after one reply** (the spec's decision, performed): the reply's cost is recorded in the account,
`Spend.plan` is consulted, and when it says `ask` the two questions go to the decision model and `Spend.resolve` turns
its answers into the decision. A judge call that could not be made, or a reply that does not decode, is `failed` for both
questions and therefore **extends** the run (the fuse is the backstop). -/
def afterReply (settings : Option LungSpec.SpendRun.Settings) (c : Ctx) (intent : String) (recent : String)
    (usage : Option LungSpec.Spend.Usage) (reported : Option VbmLlm.Amount) : IO (Ctx × LungSpec.Spend.Step) := do
  let some st := settings | return (c, .continue)   -- off: nothing is recorded, nothing is asked, nothing stops
  let step := LungSpec.SpendRun.afterReply st c.k c.account usage reported
  match step.plan with
  | .ask =>
    let bound ← match Lung.Judge.deadline (← Lung.Judge.timeoutMs) with
      | some b => pure b
      | none => pure 0   -- a bound the substrate cannot take: the call is not made, and `failed` extends the run
    let model := (← IO.getEnv "LUNG_JUDGE_MODEL").getD Lung.Judge.defaultModel
    let url := (← IO.getEnv "LUNG_JUDGE_URL").getD Lung.Judge.defaultUrl
    let key := (← IO.getEnv "OPENROUTER_API_KEY").getD ""
    let js ← if bound == 0 then pure (judgments none)
      else do
        let reply ← call model url key (state intent step.account.spent st.allowance recent) bound
        -- the audit record of this call, as `lung-agent judge` writes it: the set's name, the answers, the usage and the
        -- hash of the state (never the state itself). A failed append is ignored (a read-only home must not turn a good
        -- judgement into a failed one), and the record is written whether the reply decoded or not
        let u := reply.map LungSpec.JudgeRun.usageOf |>.getD {}
        Lung.Judge.appendRecord (← trail) (LungSpec.JudgeRun.record "spend" (some (Lung.sha256Hex (state intent step.account.spent st.allowance recent).compress)) (judgments reply) u)
        pure (judgments reply)
    let progress := LungSpec.SpendRun.judgmentOf js "progress"
    let success := LungSpec.SpendRun.judgmentOf js "success"
    let decided := LungSpec.SpendRun.resolve Judge.Thresholds.default st c.k step.account progress success
    let k := match decided with | .extend => c.k + 1 | _ => c.k
    return ({ account := step.account, k }, decided)
  | _ => return ({ account := step.account, k := c.k }, step.plan)

/-- **Off, nothing happens**: with `LUNG_SPEND` unset there are no money settings, so no cost is recorded, no question is
asked and no stop is produced — the run is the run it always was. -/
theorem afterReply_off (settings : Option LungSpec.SpendRun.Settings) (c : Ctx) (intent recent : String)
    (usage : Option LungSpec.Spend.Usage) (reported : Option VbmLlm.Amount) (h : settings = none) :
    afterReply settings c intent recent usage reported = pure (c, .continue) := by
  unfold afterReply
  rw [h]

/-- **The last events of the run, as TEXT for the model to read**: the messages the request carried, one after another,
each with its role — the model's own words, the tools it called and what came back. No code parses this string: it is what
a checkpoint's judge reads (`LungSpec.SpendQuestions.recentKey`), and nothing in the harness branches on it. It is whole:
the run's own window is the only ceiling (AGENTS.md, `docs/limits.md`), and what a checkpoint should be shown is decision
0032's open question, calibrated on our history and not cut here by a number nobody chose. -/
def recentText (msgs : Array LungSpec.Stored.Msg) : String :=
  String.intercalate "\n\n" (msgs.toList.map fun m =>
    match m with
    | .text role s => role ++ ": " ++ s
    | .asst content calls => "assistant: " ++ content ++
        (if calls.isEmpty then "" else " " ++ String.intercalate " " (calls.toList.map fun c => s!"[called {c.name} {c.args}]"))
    | .tool id content => "tool result (" ++ id ++ "): " ++ content)

/-- **The line a stop prints**, once: the harness's own words for the end it is recording, on stderr with the other
diagnostics (the run's end itself is the journal's typed outcome, `LungSpec.SpendRun.stopOutcome`). -/
def stopSay (r : LungSpec.Spend.StopReason) : String :=
  s!"[spend] the run stops: {LungSpec.SpendRun.stopReason r}"

/-- **The item's intent, as a run's own journal holds it**: the text of the first delivery (the commission), whole, or `""`
when the run's journal holds none (a run with no commission is not a run). A recovered run hands the checkpoint the same
intent the first one had, and never the agent's account of itself (`LungSpec.SpendQuestions.taskKey`). -/
def intentOf (texts : Array String) (evs : List LungSpec.System.SEvent) : String :=
  match evs.findSome? (fun e => match e with | .deliver _ env => some env.payload | _ => none) with
  | some p =>
    match p with
    | .ref h _ => texts[h]?.getD ""
    | .failure _ => ""
  | none => ""

/-- **The stop, as the run's end**: the spec's typed outcome (`LungSpec.SpendRun.stopOutcome`), which is one well-formed
`blocked` outcome of the harness's own kinds (`LungSpec.SpendRun.stopOutcome_ok`). -/
def stopOutcome (r : LungSpec.Spend.StopReason) : VbmWork.Outcome := LungSpec.SpendRun.stopOutcome r

/-- **A stop ends the run**: `blocked(fuse)`, `blocked(noProgress)` or `blocked(unpriced)`, and the outcome is the one the
harness records and reports like any other. -/
theorem stopOutcome_ok (r : LungSpec.Spend.StopReason) :
    (stopOutcome r).tag = VbmWork.Tag.blocked ∧ (stopOutcome r).ok = true :=
  let h := LungSpec.SpendRun.stopOutcome_ok r
  ⟨h.1, h.2.1⟩

end Lung.Spend
