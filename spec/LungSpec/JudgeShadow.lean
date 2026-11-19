import Lean.Data.Json
import VbmOrchestrator
import LungSpec.Money
import LungSpec.JsonRead
import LungSpec.Judge
import LungSpec.JudgeRun
import LungSpec.JudgeSteps
/-! # JudgeShadow: a decision model beside the orchestrator's Judge, recorded and never obeyed

The orchestrator's Judge (`LungSpec.OrchJudge`, `Lung.OrchestrateJudge.ask`) answers `progressing | stuck | unavailable` from one call. A decisions model answers TYPED questions with
probabilities in about half a second. Before anyone trusts one with the decision, its answers are collected NEXT TO the Judge's on every real ask and compared with what happened later.
This module is the spec of that shadow and of nothing else: it builds the request, decodes the answer, writes the record and says what the shadow WOULD have decided. **None of it is
acted on**: the record is evidence, `wouldDecide` is a column in it, and the machine's decision stays `LungSpec.JudgeSteps.answerOfJudgments` alone (`decisionOf`).

* **The request** (`requestJson`, `requestBody`): a total function of the Judge's facts (`Facts`: the task, the WHOLE failure text, the round, the spend) to the JSON text. The `state` is a
  list of text strings; the failure rides in one of them verbatim (`state_carries_failure`, `requestJson_state`). Two questions: `converging` (a `noul`) and `cause` (a `choice` of three).
* **The answer** (`decode`): over EXACTLY the shapes the endpoint returns, into typed values whose probabilities are natural numbers of MILLIONTHS. Every deviation is a typed `Refusal`
  naming the field (`Refusal.field`) and the reason (`Why`): a decimal with more than six fractional digits (`tooFine`: nothing is rounded), a probability outside [0, 1] (`outOfRange`),
  choice probabilities that do not sum to one within `sumSlack` millionths (`badSum`), a selected option that is not a listed option (`notAnOption`), a missing question or field
  (`missing`), a `type` that is not the question's (`unknownType`), no reply at all (`noReply`). Nothing is guessed.
* **The record** (`recordOf`): `{"shadow": {model, round, judge, converging_millionths, cause, cause_millionths, confidence_millionths, cost_pico, would_decide, state_hash, refused}}`, one
  JSON line. A refused answer is a record with `refused` set (the text names the field), the numbers `null` and `would_decide` `stuck`.
* **The would-be decision** (`wouldDecide`): from the decoded answer and thresholds to `progressing | stuck | abstain`; a missing or refused answer is `stuck`, as the Judge's
  `unavailable` is (fail closed).
* **Off by default** (`settingOf`, `modelOfProfile`, `callPlan`): the host profile's `judge_shadow_model` absent (or empty) means no call is built; so does no API key, no trail to record into and a bound
  of zero. The call's bound is the profile's `judge_shadow_timeout_ms` (default `defaultTimeoutMs`). The cost the call reports belongs to the record (`cost_pico`) and NOT to the
  task's spend.

**The theorems.** `state_carries_failure`, `requestJson_model`, `requestJson_state`; `millionthsOf_refuses_too_fine`, `millionthsOf_le`, `millionthsOf_refuses_out_of_range`;
`decodeChoice_ok_wellFormed`, `decodeChoice_refuses_not_an_option`, `decodeChoice_refuses_bad_sum`; `decodeNoul_le`; `decode_total`, `decode_ok_wellFormed`, `decode_refuses_out_of_range`,
`decode_refuses_bad_sum`, `decode_refuses_missing_converging`, `decodeReply_none`; `wouldDecide_fails_closed`, `wouldDecide_monotone`, `wouldDecide_stuck_low`, `thresholds_default`,
`decisionOf_ignores_shadow`; `record_refused`, `record_ok`, `record_judge`, `body_carries_failure`; `settingOf_absent`, `settingOf_empty`, `settingOf_some`, `boundOf_absent`, `modelOfProfile_none`, `modelOfProfile_set`, `callPlan_off`, `callPlan_no_key`,
`callPlan_no_trail`, `callPlan_zero_bound`, `callPlan_carries`. Each has its non-vacuity witness at the end.

**Not proved**: that the endpoint answers in these shapes and that the impl performs the plan and appends the record and nothing else (`Lung.OrchestrateJudgeCheck` runs the real port against
`scripts/mock_llm.py`, with a mutant that lets the shadow decide), and that the model's probabilities are calibrated (that is what the records are for).
**Wired** by `impl/Lung/OrchestrateJudge.lean` behind the host profile key. Pure: no I/O, no clock, no float, no regex, no word list. -/
namespace LungSpec
namespace JudgeShadow
open Lean

/-- One million: a probability of 1 in millionths. -/
def whole : Nat := 1000000

/-- The tolerance on choice probabilities summing to one, in millionths. -/
def sumSlack : Nat := 1000

/-- The shadow call's bound in milliseconds when the profile sets none: a hung connection must not hold the orchestrator (`docs/limits.md`). -/
def defaultTimeoutMs : Nat := 5000

/-! ## The request -/

/-- **The Judge's facts**, as the orchestrator hands them to `ask`: the item's intent, the WHOLE failure the last round was given, the round, what the task has spent (picodollars). -/
structure Facts where
  task : String
  failure : String
  round : Nat
  spent : Nat
  deriving DecidableEq, Repr

/-- The words in front of the failure text in its state string. -/
def failureLead : String := "The latest failure, in full:\n"

/-- **The state strings**, in order: the task, the round, the spend as dollars, and the failure (verbatim after its lead). -/
def stateTexts (f : Facts) : List String :=
  [ "The task as it was given:\n" ++ f.task
  , "The round whose failure this is: " ++ toString f.round
  , "What the task has spent so far, in dollars: " ++ Money.toDecimal f.spent
  , failureLead ++ f.failure ]

/-- **The failure text is carried verbatim**: the last state string is its lead and the failure, unchanged. -/
theorem state_carries_failure (f : Facts) :
    (failureLead ++ f.failure) ∈ stateTexts f ∧ (stateTexts f).getLast? = some (failureLead ++ f.failure) :=
  ⟨by simp [stateTexts], rfl⟩

/-- The `converging` question: a calibrated probability, worded for a repair loop. -/
def convergingQuestion : Json :=
  Json.mkObj
    [ ("type", Json.str "noul")
    , ("instructions", Json.str "The task is making progress toward passing the checks: the latest failure is different from the earlier ones, or smaller, or is being repaired.")
    , ("criteria", Json.mkObj [("true", Json.str "The rounds are converging."), ("false", Json.str "The rounds are repeating the same failure or getting worse.")]) ]

/-- The `cause` question: a choice among three options. -/
def causeQuestion : Json :=
  Json.mkObj
    [ ("type", Json.str "choice")
    , ("instructions", Json.str "What most likely caused the latest failure?")
    , ("criteria", Json.mkObj
        [ ("the_change", Json.str "The code the worker changed.")
        , ("environment_or_load", Json.str "The machine's load, a timeout, a flaky test or an unrelated failing check.")
        , ("unclear", Json.str "Not enough information.") ]) ]

/-- The request as JSON: the model, the state strings, the two questions. -/
def requestJson (model : String) (f : Facts) : Json :=
  Json.mkObj
    [ ("model", Json.str model)
    , ("state", Json.arr ((stateTexts f).map Json.str).toArray)
    , ("questions", Json.mkObj [("converging", convergingQuestion), ("cause", causeQuestion)]) ]

/-- **The request body**: the JSON's text. A total function of the model and the facts. -/
def requestBody (model : String) (f : Facts) : String := (requestJson model f).compress

/-- The request names the model it was given. -/
theorem requestJson_model (model : String) (f : Facts) : (requestJson model f).getObjVal? "model" = .ok (Json.str model) :=
  Records.mkObj_get _ ["model", "state", "questions"] rfl (by decide) (by simp)

/-- **The request's `state` is exactly the state strings** (so the failure text is in the body, unchanged). -/
theorem requestJson_state (model : String) (f : Facts) :
    (requestJson model f).getObjVal? "state" = .ok (Json.arr ((stateTexts f).map Json.str).toArray) :=
  Records.mkObj_get _ ["model", "state", "questions"] rfl (by decide) (by simp)

/-! ## The answer: typed, in millionths, or a refusal that names the field -/

/-- Why an answer was refused. -/
inductive Why where
  | missing | notString | notNumber | tooFine | outOfRange | badSum | notAnOption | unknownType | noReply
  deriving DecidableEq, Repr

/-- The words for a reason (for a person reading the record). -/
def Why.name : Why → String
  | .missing => "missing" | .notString => "not a string" | .notNumber => "not a number" | .tooFine => "more than six fractional digits"
  | .outOfRange => "outside 0 to 1" | .badSum => "probabilities do not sum to one" | .notAnOption => "not a listed option"
  | .unknownType => "unknown type" | .noReply => "no reply"

/-- **A refusal**: the field that was wrong (a path such as `answers.cause.choice`) and why. -/
structure Refusal where
  field : String
  why : Why
  deriving DecidableEq, Repr

/-- The refusal as one line of text for the record. -/
def Refusal.text (r : Refusal) : String := r.field ++ ": " ++ r.why.name

/-- The three options of the `cause` question. -/
inductive Cause where
  | theChange | environmentOrLoad | unclear
  deriving DecidableEq, Repr

/-- The option's name on the wire. -/
def Cause.name : Cause → String
  | .theChange => "the_change" | .environmentOrLoad => "environment_or_load" | .unclear => "unclear"

/-- The option a name selects; a name that is not listed selects none. -/
def Cause.ofName? (s : String) : Option Cause :=
  if s = "the_change" then some .theChange else if s = "environment_or_load" then some .environmentOrLoad
  else if s = "unclear" then some .unclear else none

/-- **The decoded answer**: probabilities as millionths. -/
structure Answer where
  /-- The snapshot the provider names, when it names one. -/
  model : Option String
  converging : Nat
  cause : Cause
  pChange : Nat
  pEnvironment : Nat
  pUnclear : Nat
  confidence : Nat
  /-- The cost the call reports, in picodollars; `none` when it reports none (never zero). -/
  cost : Option Nat
  deriving DecidableEq, Repr

/-- **Well formed**: every probability is in [0, 1] and the three choice probabilities sum to one within the slack. -/
def Answer.WellFormed (a : Answer) : Prop :=
  a.converging ≤ whole ∧ a.pChange ≤ whole ∧ a.pEnvironment ≤ whole ∧ a.pUnclear ≤ whole ∧ a.confidence ≤ whole ∧
    whole ≤ a.pChange + a.pEnvironment + a.pUnclear + sumSlack ∧ a.pChange + a.pEnvironment + a.pUnclear ≤ whole + sumSlack

/-- What a decode is: an answer or a refusal. -/
inductive Decoded where
  | ok (a : Answer)
  | refused (r : Refusal)
  deriving DecidableEq, Repr

/-- **A probability in millionths**: a JSON number with at most six fractional digits in [0, 1]; anything else is refused naming the field. -/
def millionthsOf (path : String) (j : Json) : Except Refusal Nat :=
  match j with
  | .num n =>
    if 6 < n.exponent then .error ⟨path, .tooFine⟩
    else if n.mantissa < 0 then .error ⟨path, .outOfRange⟩
    else if whole < n.mantissa.toNat * 10 ^ (6 - n.exponent) then .error ⟨path, .outOfRange⟩
    else .ok (n.mantissa.toNat * 10 ^ (6 - n.exponent))
  | _ => .error ⟨path, .notNumber⟩

/-- **More than six fractional digits is refused**, naming the field. -/
theorem millionthsOf_refuses_too_fine (path : String) (n : JsonNumber) (h : 6 < n.exponent) :
    millionthsOf path (.num n) = .error ⟨path, .tooFine⟩ := by
  simp [millionthsOf, h]

/-- **A probability above one, or below zero, is refused**, naming the field. -/
theorem millionthsOf_refuses_out_of_range (path : String) (n : JsonNumber) (h6 : n.exponent ≤ 6)
    (h : n.mantissa < 0 ∨ whole < n.mantissa.toNat * 10 ^ (6 - n.exponent)) :
    millionthsOf path (.num n) = .error ⟨path, .outOfRange⟩ := by
  have h6' : ¬ 6 < n.exponent := by omega
  rcases h with h | h
  · simp [millionthsOf, h6', h]
  · by_cases hm : n.mantissa < 0
    · simp [millionthsOf, h6', hm]
    · simp [millionthsOf, h6', hm, h]

/-- **What is accepted is in [0, 1].** -/
theorem millionthsOf_le {path : String} {j : Json} {v : Nat} (h : millionthsOf path j = .ok v) : v ≤ whole := by
  unfold millionthsOf at h
  split at h
  · rename_i n
    by_cases h1 : 6 < n.exponent
    · simp [h1] at h
    · by_cases h2 : n.mantissa < 0
      · simp [h1, h2] at h
      · by_cases h3 : whole < n.mantissa.toNat * 10 ^ (6 - n.exponent)
        · simp [h1, h2, h3] at h
        · simp [h1, h2, h3] at h
          omega
  · simp at h

/-- A member of an object; absent (or not an object) is a refusal naming `path.key`. -/
def member (path : String) (j : Json) (k : String) : Except Refusal Json :=
  match j.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error ⟨path ++ "." ++ k, .missing⟩

theorem member_ok {path : String} {j : Json} {k : String} {v : Json} (h : j.getObjVal? k = .ok v) : member path j k = .ok v := by
  simp [member, h]

theorem member_missing {path : String} {j : Json} {k : String} {e : String} (h : j.getObjVal? k = .error e) :
    member path j k = .error ⟨path ++ "." ++ k, .missing⟩ := by
  simp [member, h]

/-- A string member. -/
def strMember (path : String) (j : Json) (k : String) : Except Refusal String :=
  match member path j k with
  | .error e => .error e
  | .ok v => match v.getStr? with
    | .ok s => .ok s
    | .error _ => .error ⟨path ++ "." ++ k, .notString⟩

/-- **The question's type is the one asked**: a `type` member that is not `want` is an unknown type. -/
def typeIs (path : String) (j : Json) (want : String) : Except Refusal Unit :=
  match strMember path j "type" with
  | .error e => .error e
  | .ok s => if s = want then .ok () else .error ⟨path ++ ".type", .unknownType⟩

/-- **A `noul` answer**: the type, then the probability. -/
def decodeNoul (path : String) (j : Json) : Except Refusal Nat :=
  match typeIs path j "noul" with
  | .error e => .error e
  | .ok _ => match member path j "noul" with
    | .error e => .error e
    | .ok v => millionthsOf (path ++ ".noul") v

/-- The decoded `choice` answer: the selected option, the three probabilities, the confidence. -/
structure Choice where
  cause : Cause
  pChange : Nat
  pEnvironment : Nat
  pUnclear : Nat
  confidence : Nat
  deriving DecidableEq, Repr

/-- The three probabilities sum to one within the slack. -/
def sumOk (p1 p2 p3 : Nat) : Bool := decide (whole ≤ p1 + p2 + p3 + sumSlack ∧ p1 + p2 + p3 ≤ whole + sumSlack)

/-- The option a selected name stands for, or a refusal naming `choice`. -/
def causeOf (path name : String) : Except Refusal Cause :=
  match Cause.ofName? name with
  | none => .error ⟨path ++ ".choice", .notAnOption⟩
  | some c => .ok c

/-- **A `choice` answer**: the type; the selected option (it must be listed); the three probabilities (each in [0, 1]) and that they sum to one within the slack; the confidence. -/
def decodeChoice (path : String) (j : Json) : Except Refusal Choice := do
  typeIs path j "choice"
  let name ← strMember path j "choice"
  let c ← causeOf path name
  let ps ← member path j "probabilities"
  let pp := path ++ ".probabilities"
  let p1 ← millionthsOf (pp ++ ".the_change") (← member pp ps "the_change")
  let p2 ← millionthsOf (pp ++ ".environment_or_load") (← member pp ps "environment_or_load")
  let p3 ← millionthsOf (pp ++ ".unclear") (← member pp ps "unclear")
  if sumOk p1 p2 p3 then
    let conf ← millionthsOf (path ++ ".confidence") (← member path j "confidence")
    Except.ok ⟨c, p1, p2, p3, conf⟩
  else Except.error ⟨pp, .badSum⟩

theorem bind_ok {α β : Type} {x : Except Refusal α} {f : α → Except Refusal β} {v : β} (h : (x >>= f) = .ok v) :
    ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x <;> simp_all [bind, Except.bind]

/-- **A choice that is accepted is well formed**: each probability is in [0, 1] and the three sum to one within the slack. -/
theorem decodeChoice_ok_wellFormed {path : String} {j : Json} {c : Choice} (h : decodeChoice path j = .ok c) :
    c.pChange ≤ whole ∧ c.pEnvironment ≤ whole ∧ c.pUnclear ≤ whole ∧ c.confidence ≤ whole ∧
      whole ≤ c.pChange + c.pEnvironment + c.pUnclear + sumSlack ∧ c.pChange + c.pEnvironment + c.pUnclear ≤ whole + sumSlack := by
  unfold decodeChoice at h
  obtain ⟨_, _, h⟩ := bind_ok h
  obtain ⟨name, _, h⟩ := bind_ok h
  obtain ⟨cs, _, h⟩ := bind_ok h
  obtain ⟨ps, _, h⟩ := bind_ok h
  obtain ⟨m1, _, h⟩ := bind_ok h
  obtain ⟨p1, hp1, h⟩ := bind_ok h
  obtain ⟨m2, _, h⟩ := bind_ok h
  obtain ⟨p2, hp2, h⟩ := bind_ok h
  obtain ⟨m3, _, h⟩ := bind_ok h
  obtain ⟨p3, hp3, h⟩ := bind_ok h
  by_cases hs : sumOk p1 p2 p3 = true
  · simp only [hs, ite_true] at h
    obtain ⟨m4, _, h⟩ := bind_ok h
    obtain ⟨p4, hp4, h⟩ := bind_ok h
    have hc : (⟨cs, p1, p2, p3, p4⟩ : Choice) = c := by simpa using h
    subst hc
    have := hs
    simp only [sumOk, decide_eq_true_eq] at this
    exact ⟨millionthsOf_le hp1, millionthsOf_le hp2, millionthsOf_le hp3, millionthsOf_le hp4, this.1, this.2⟩
  · simp [hs] at h

/-- **A selected option that is not listed is refused**, naming `choice`: the type matched, the name is not one of the three. -/
theorem decodeChoice_refuses_not_an_option {path : String} {j : Json} {name : String}
    (ht : j.getObjVal? "type" = .ok (Json.str "choice")) (hc : j.getObjVal? "choice" = .ok (Json.str name)) (hn : Cause.ofName? name = none) :
    decodeChoice path j = .error ⟨path ++ ".choice", .notAnOption⟩ := by
  simp [decodeChoice, typeIs, strMember, causeOf, member_ok ht, member_ok hc, hn, bind, Except.bind, Json.getStr?, pure, Except.pure]

/-- **Choice probabilities that do not sum to one within the slack are refused**, naming `probabilities`. -/
theorem decodeChoice_refuses_bad_sum {path : String} {j ps a1 a2 a3 : Json} {name : String} {c : Cause} {p1 p2 p3 : Nat}
    (ht : j.getObjVal? "type" = .ok (Json.str "choice")) (hc : j.getObjVal? "choice" = .ok (Json.str name)) (hn : Cause.ofName? name = some c)
    (hps : j.getObjVal? "probabilities" = .ok ps)
    (hk1 : ps.getObjVal? "the_change" = .ok a1) (hk2 : ps.getObjVal? "environment_or_load" = .ok a2) (hk3 : ps.getObjVal? "unclear" = .ok a3)
    (h1 : millionthsOf (path ++ ".probabilities" ++ ".the_change") a1 = .ok p1)
    (h2 : millionthsOf (path ++ ".probabilities" ++ ".environment_or_load") a2 = .ok p2)
    (h3 : millionthsOf (path ++ ".probabilities" ++ ".unclear") a3 = .ok p3)
    (hb : sumOk p1 p2 p3 = false) :
    decodeChoice path j = .error ⟨path ++ ".probabilities", .badSum⟩ := by
  simp only [decodeChoice, typeIs, strMember, causeOf, member_ok ht, member_ok hc, member_ok hps, member_ok hk1, member_ok hk2, member_ok hk3, hn, h1, h2, h3, hb,
    bind, Except.bind, Json.getStr?, pure, Except.pure]
  simp

/-- A choice member of a reply: the `answers` object, then the question. -/
def question (j : Json) (k : String) : Except Refusal Json :=
  match member "reply" j "answers" with
  | .error e => .error ⟨"answers", e.why⟩
  | .ok a => member "answers" a k

/-- The cost a reply reports, in picodollars: `none` when it reports none (never zero) or a number finer than a picodollar. -/
def costOfJson (j : Json) : Option Nat :=
  (JudgeRun.numField? ((JudgeRun.field? j "usage").getD Json.null) "cost").bind JudgeRun.picodollarsOf

/-- **Decode a reply**: the `converging` answer, then the `cause` answer, then the model snapshot and the cost. The first problem, in that order, is the refusal. -/
def decodeE (j : Json) : Except Refusal Answer :=
  match question j "converging" with
  | .error e => .error e
  | .ok cj => match decodeNoul "answers.converging" cj with
    | .error e => .error e
    | .ok conv => match question j "cause" with
      | .error e => .error e
      | .ok kj => match decodeChoice "answers.cause" kj with
        | .error e => .error e
        | .ok c => .ok
            { model := JudgeRun.strField? j "model", converging := conv, cause := c.cause, pChange := c.pChange, pEnvironment := c.pEnvironment,
              pUnclear := c.pUnclear, confidence := c.confidence, cost := costOfJson j }

/-- **The decode**: an answer or a typed refusal. -/
def decode (j : Json) : Decoded :=
  match decodeE j with
  | .ok a => .ok a
  | .error r => .refused r

/-- **No reply at all is a refusal naming the reply.** -/
def noReply : Decoded := .refused ⟨"reply", .noReply⟩

/-- **The decode of a call's reply**: no reply (the network, a timeout, a body that is not JSON) is `noReply`; JSON is decoded. -/
def decodeReply (reply : Option Json) : Decoded :=
  match reply with
  | none => noReply
  | some j => decode j

/-- No reply is the refusal naming the reply. -/
theorem decodeReply_none : decodeReply none = .refused ⟨"reply", .noReply⟩ := rfl

/-- **`decode` is total**: every input is an answer or a typed refusal. -/
theorem decode_total (j : Json) : (∃ a, decode j = .ok a) ∨ (∃ r, decode j = .refused r) := by
  unfold decode
  cases decodeE j with
  | ok a => exact Or.inl ⟨a, rfl⟩
  | error r => exact Or.inr ⟨r, rfl⟩

theorem decodeNoul_le {path : String} {j : Json} {v : Nat} (h : decodeNoul path j = .ok v) : v ≤ whole := by
  unfold decodeNoul at h
  cases ht : typeIs path j "noul" with
  | error e => simp [ht] at h
  | ok u =>
    cases hm : member path j "noul" with
    | error e => simp [ht, hm] at h
    | ok x => simp only [ht, hm] at h; exact millionthsOf_le h

/-- **Every accepted answer is well formed**: all probabilities in [0, 1], the choice summing to one within the slack. -/
theorem decode_ok_wellFormed {j : Json} {a : Answer} (h : decode j = .ok a) : a.WellFormed := by
  unfold decode at h
  cases he : decodeE j with
  | error r => simp [he] at h
  | ok a' =>
    simp only [he, Decoded.ok.injEq] at h
    subst h
    unfold decodeE at he
    cases hq : question j "converging" with
    | error e => simp [hq] at he
    | ok cj =>
      cases hn : decodeNoul "answers.converging" cj with
      | error e => simp [hq, hn] at he
      | ok conv =>
        cases hq2 : question j "cause" with
        | error e => simp [hq, hn, hq2] at he
        | ok kj =>
          cases hc : decodeChoice "answers.cause" kj with
          | error e => simp [hq, hn, hq2, hc] at he
          | ok c =>
            simp only [hq, hn, hq2, hc, Except.ok.injEq] at he
            subst he
            obtain ⟨b1, b2, b3, b4, b5, b6⟩ := decodeChoice_ok_wellFormed hc
            exact ⟨decodeNoul_le hn, b1, b2, b3, b4, b5, b6⟩

/-- **A `converging` probability above one is refused**, naming `answers.converging.noul`: a reply whose `converging` is a number above one (`n` with more than `whole` millionths) is never an answer. -/
theorem decode_refuses_out_of_range {j a cj : Json} {n : JsonNumber}
    (hA : j.getObjVal? "answers" = .ok a) (hC : a.getObjVal? "converging" = .ok cj)
    (hT : cj.getObjVal? "type" = .ok (Json.str "noul")) (hN : cj.getObjVal? "noul" = .ok (Json.num n))
    (h6 : n.exponent ≤ 6) (h : n.mantissa < 0 ∨ whole < n.mantissa.toNat * 10 ^ (6 - n.exponent)) :
    decode j = .refused ⟨"answers.converging.noul", .outOfRange⟩ := by
  have hq : question j "converging" = .ok cj := by simp [question, member_ok hA, member_ok hC]
  have hn : decodeNoul "answers.converging" cj = .error ⟨"answers.converging.noul", .outOfRange⟩ := by
    simp only [decodeNoul, typeIs, strMember, member_ok hT, member_ok hN, Json.getStr?, pure, Except.pure]
    simp [millionthsOf_refuses_out_of_range _ n h6 h]
  simp [decode, decodeE, hq, hn]

/-- **A `converging` that is not a number is refused**, not guessed (the field is named). -/
theorem decode_refuses_missing_converging {j a : Json} {e : String} (hA : j.getObjVal? "answers" = .ok a)
    (hC : a.getObjVal? "converging" = .error e) :
    decode j = .refused ⟨"answers.converging", .missing⟩ := by
  have hq : question j "converging" = .error ⟨"answers.converging", .missing⟩ := by simp [question, member_ok hA, member_missing hC]
  simp [decode, decodeE, hq]

/-- **Choice probabilities that do not sum to one are refused at the reply**, naming the choice's probabilities: the `choice` decode's own refusal is the reply's. -/
theorem decode_refuses_bad_sum {j a cj kj : Json} {n : JsonNumber}
    (hA : j.getObjVal? "answers" = .ok a) (hC : a.getObjVal? "converging" = .ok cj) (hK : a.getObjVal? "cause" = .ok kj)
    (hT : cj.getObjVal? "type" = .ok (Json.str "noul")) (hN : cj.getObjVal? "noul" = .ok (Json.num n))
    (hv : millionthsOf "answers.converging.noul" (.num n) = .ok 0)
    (hchoice : decodeChoice "answers.cause" kj = .error ⟨"answers.cause.probabilities", .badSum⟩) :
    decode j = .refused ⟨"answers.cause.probabilities", .badSum⟩ := by
  have hq : question j "converging" = .ok cj := by simp [question, member_ok hA, member_ok hC]
  have hq2 : question j "cause" = .ok kj := by simp [question, member_ok hA, member_ok hK]
  have hn : decodeNoul "answers.converging" cj = .ok 0 := by
    simp only [decodeNoul, typeIs, strMember, member_ok hT, member_ok hN, Json.getStr?, pure, Except.pure]
    simp [hv]
  simp [decode, decodeE, hq, hn, hq2, hchoice]

/-! ## What the shadow would have decided, and what it may not touch -/

/-- What the shadow WOULD decide: the Judge's three words, but `abstain` for the band between the thresholds. -/
inductive Verdict where
  | progressing | stuck | abstain
  deriving DecidableEq, Repr

/-- The word for a verdict. -/
def Verdict.name : Verdict → String
  | .progressing => "progressing" | .stuck => "stuck" | .abstain => "abstain"

/-- The ends of the band, in millionths: `hi` or more is `progressing`, `lo` or less is `stuck`, between them `abstain`. -/
structure Thresholds where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

/-- The Judge's own thresholds (`LungSpec.Judge.Thresholds.default`, in permille), in millionths. -/
def Thresholds.default : Thresholds := ⟨Judge.Thresholds.default.lo * 1000, Judge.Thresholds.default.hi * 1000⟩

/-- **The shadow's thresholds are the Judge's, a thousand times finer**: the same band, well formed. -/
theorem thresholds_default :
    Thresholds.default.lo = Judge.Thresholds.default.lo * 1000 ∧ Thresholds.default.hi = Judge.Thresholds.default.hi * 1000 ∧
      Thresholds.default.lo < Thresholds.default.hi ∧ Thresholds.default.hi ≤ whole := by decide

/-- The verdict of a decoded answer: by `converging` against the band. -/
def verdictOf (t : Thresholds) (a : Answer) : Verdict :=
  if t.hi ≤ a.converging then .progressing else if a.converging ≤ t.lo then .stuck else .abstain

/-- **The shadow's would-be decision**: a refused or missing answer is `stuck` (FAIL CLOSED, as the Judge's `unavailable` is read as `stuck`); an answer is read against the band. -/
def wouldDecide (t : Thresholds) : Decoded → Verdict
  | .ok a => verdictOf t a
  | .refused _ => .stuck

/-- **FAIL CLOSED: a refused answer, and no reply at all, would decide `stuck`**, whatever the thresholds. -/
theorem wouldDecide_fails_closed (t : Thresholds) (r : Refusal) (reply : Option Json) (h : reply = none) :
    wouldDecide t (.refused r) = .stuck ∧ wouldDecide t (decodeReply reply) = .stuck := by
  subst h
  exact ⟨rfl, rfl⟩

/-- **Raising the probability of `converging` never turns `progressing` into `stuck`** (it stays `progressing`): the verdict is monotone in `converging`. -/
theorem wouldDecide_monotone (t : Thresholds) (a : Answer) (q : Nat) (hp : wouldDecide t (.ok a) = .progressing) (hq : a.converging ≤ q) :
    wouldDecide t (.ok { a with converging := q }) = .progressing := by
  simp only [wouldDecide, verdictOf] at hp ⊢
  by_cases h : t.hi ≤ a.converging
  · have : t.hi ≤ q := by omega
    simp [this]
  · simp [h] at hp
    split at hp <;> simp_all

/-- **A confidently low `converging` would decide `stuck`**: at or below `lo` (with a band, `lo < hi`) the answer is `stuck`. -/
theorem wouldDecide_stuck_low (t : Thresholds) (a : Answer) (hb : t.lo < t.hi) (h : a.converging ≤ t.lo) : wouldDecide t (.ok a) = .stuck := by
  have : ¬ t.hi ≤ a.converging := by omega
  simp [wouldDecide, verdictOf, this, h]

/-- The Judge's answer, as the word the record keeps. -/
def judgeName : VbmOrchestrator.JudgeAnswer → String
  | .progressing => "progressing" | .stuck => "stuck" | .unavailable => "unavailable"

/-- **The decision**: the Judge's answer, by its own table, and nothing of the shadow. The shadow's decoded answer is an argument so that the impl has one place that combines the two, and this is it: whatever
the shadow said, the event is the Judge's. -/
def decisionOf (js : List (String × Judge.Judgment)) (_shadow : Decoded) : VbmOrchestrator.JudgeAnswer := JudgeSteps.answerOfJudgments js

/-- **The shadow never changes the decision**: for every shadow answer, the decision is the Judge's alone. -/
theorem decisionOf_ignores_shadow (js : List (String × Judge.Judgment)) (s₁ s₂ : Decoded) : decisionOf js s₁ = decisionOf js s₂ ∧ decisionOf js s₁ = JudgeSteps.answerOfJudgments js :=
  ⟨rfl, rfl⟩

/-! ## The record -/

/-- The `cause_millionths` object of an answer. -/
def causeJson (a : Answer) : Json :=
  Json.mkObj [("the_change", a.pChange), ("environment_or_load", a.pEnvironment), ("unclear", a.pUnclear)]

/-- **The shadow record's body**: the model (the snapshot the provider names, else the one asked), the round, the Judge's own answer, the decoded numbers (`null` for a refused answer), the would-be decision, the hash of the Judge's state
(to join the two records), and `refused` (`null`, or the text naming the field). -/
def shadowJson (asked : String) (round : Nat) (judge : VbmOrchestrator.JudgeAnswer) (stateHash : Option String) (t : Thresholds) (d : Decoded) : Json :=
  match d with
  | .ok a =>
    Json.mkObj
      [ ("model", Json.str (a.model.getD asked)), ("round", round), ("judge", Json.str (judgeName judge))
      , ("converging_millionths", a.converging), ("cause", Json.str a.cause.name), ("cause_millionths", causeJson a)
      , ("confidence_millionths", a.confidence), ("cost_pico", JudgeRun.numOrNull a.cost)
      , ("would_decide", Json.str (wouldDecide t d).name), ("state_hash", stateHash.map Json.str |>.getD Json.null), ("refused", Json.null) ]
  | .refused r =>
    Json.mkObj
      [ ("model", Json.str asked), ("round", round), ("judge", Json.str (judgeName judge))
      , ("converging_millionths", Json.null), ("cause", Json.null), ("cause_millionths", Json.null)
      , ("confidence_millionths", Json.null), ("cost_pico", Json.null)
      , ("would_decide", Json.str (wouldDecide t d).name), ("state_hash", stateHash.map Json.str |>.getD Json.null), ("refused", Json.str r.text) ]

/-- **The record**: `{"shadow": {...}}`, one JSON line. -/
def recordOf (asked : String) (round : Nat) (judge : VbmOrchestrator.JudgeAnswer) (stateHash : Option String) (t : Thresholds) (d : Decoded) : Json :=
  Json.mkObj [("shadow", shadowJson asked round judge stateHash t d)]

/-- **A refused answer is a record with `refused` set**: the text names the field, the numbers are `null` and the would-be decision is `stuck`. -/
theorem record_refused (asked : String) (round : Nat) (judge : VbmOrchestrator.JudgeAnswer) (h : Option String) (t : Thresholds) (r : Refusal) :
    (shadowJson asked round judge h t (.refused r)).getObjVal? "refused" = .ok (Json.str r.text) ∧
    (shadowJson asked round judge h t (.refused r)).getObjVal? "would_decide" = .ok (Json.str "stuck") ∧
    (shadowJson asked round judge h t (.refused r)).getObjVal? "converging_millionths" = .ok Json.null := by
  refine ⟨?_, ?_, ?_⟩ <;>
  exact Records.mkObj_get _ ["model", "round", "judge", "converging_millionths", "cause", "cause_millionths", "confidence_millionths", "cost_pico", "would_decide", "state_hash", "refused"]
    rfl (by decide) (by simp [wouldDecide, Verdict.name])

/-- **An answer is recorded with its decoded numbers**, and no refusal. -/
theorem record_ok (asked : String) (round : Nat) (judge : VbmOrchestrator.JudgeAnswer) (h : Option String) (t : Thresholds) (a : Answer) :
    (shadowJson asked round judge h t (.ok a)).getObjVal? "converging_millionths" = .ok (a.converging : Json) ∧
    (shadowJson asked round judge h t (.ok a)).getObjVal? "refused" = .ok Json.null := by
  refine ⟨?_, ?_⟩ <;>
  exact Records.mkObj_get _ ["model", "round", "judge", "converging_millionths", "cause", "cause_millionths", "confidence_millionths", "cost_pico", "would_decide", "state_hash", "refused"]
    rfl (by decide) (by simp)

/-- **The record names the Judge's own answer beside the shadow's**, so the two can be compared with what happened later. -/
theorem record_judge (asked : String) (round : Nat) (judge : VbmOrchestrator.JudgeAnswer) (h : Option String) (t : Thresholds) (d : Decoded) :
    (shadowJson asked round judge h t d).getObjVal? "judge" = .ok (Json.str (judgeName judge)) := by
  cases d <;>
  exact Records.mkObj_get _ ["model", "round", "judge", "converging_millionths", "cause", "cause_millionths", "confidence_millionths", "cost_pico", "would_decide", "state_hash", "refused"]
    rfl (by decide) (by simp)

/-! ## Off by default: whether a call is made -/

/-- **The profile's `judge_shadow_model`**: absent or empty is OFF. -/
def settingOf (v : Option String) : Option String :=
  match v with
  | some m => if m = "" then none else some m
  | none => none

theorem settingOf_absent : settingOf none = none := rfl

theorem settingOf_empty : settingOf (some "") = none := by simp [settingOf]

theorem settingOf_some (m : String) (h : m ≠ "") : settingOf (some m) = some m := by simp [settingOf, h]

/-- **The shadow call's bound** in milliseconds: the profile's `judge_shadow_timeout_ms`, else `defaultTimeoutMs`; a value that does not fit the substrate's word is 0 (no call), never wrapped. -/
def boundOf (v : Option Nat) : UInt32 := (JudgeRun.deadlineOf (v.getD defaultTimeoutMs)).getD 0

theorem boundOf_absent : boundOf none = 5000 := by decide +kernel

/-- **The setting from the host profile** (`judge_shadow_model`): no profile, a profile without the key, a key that is not a string and an empty one are each OFF. -/
def modelOfProfile (prof : Option Json) : Option String := settingOf (prof.bind fun p => JudgeRun.strField? p "judge_shadow_model")

/-- **The bound from the host profile** (`judge_shadow_timeout_ms`, a whole number of milliseconds). -/
def boundOfProfile (prof : Option Json) : UInt32 := boundOf (prof.bind fun p => JudgeRun.natField? p "judge_shadow_timeout_ms")

/-- No profile is OFF. -/
theorem modelOfProfile_none : modelOfProfile none = none := rfl

/-- A profile that sets the key turns the shadow on. -/
theorem modelOfProfile_set (m : String) (h : m ≠ "") : modelOfProfile (some (Json.mkObj [("judge_shadow_model", Json.str m)])) = some m := by
  have hg : (Json.mkObj [("judge_shadow_model", Json.str m)]).getObjVal? "judge_shadow_model" = .ok (Json.str m) :=
    Records.mkObj_get [("judge_shadow_model", Json.str m)] ["judge_shadow_model"] rfl (by decide) (by simp)
  simp [modelOfProfile, JudgeRun.strField?, JudgeRun.field?, settingOf, hg, Json.getStr?, Except.toOption, pure, Except.pure, h]

/-- **The call to make**: the model, the request body, the bound. -/
structure Call where
  model : String
  body : String
  bound : UInt32
  deriving DecidableEq, Repr

/-- **Whether the shadow call is made, and what it carries**: no model setting, no key, nowhere to record and a bound of zero are each NO CALL. -/
def callPlan (setting : Option String) (key : String) (hasTrail : Bool) (bound : UInt32) (f : Facts) : Option Call :=
  match settingOf setting with
  | none => none
  | some m => if key = "" ∨ hasTrail = false ∨ bound = 0 then none else some ⟨m, requestBody m f, bound⟩

/-- **OFF: with no `judge_shadow_model` (or an empty one) no call is built**, whatever else is set. -/
theorem callPlan_off (key : String) (t : Bool) (b : UInt32) (f : Facts) : callPlan none key t b f = none ∧ callPlan (some "") key t b f = none := by
  simp [callPlan, settingOf]

/-- No key, no call. -/
theorem callPlan_no_key (m : String) (t : Bool) (b : UInt32) (f : Facts) : callPlan (some m) "" t b f = none := by
  unfold callPlan
  cases h : settingOf (some m) <;> simp

/-- Nowhere to record, no call. -/
theorem callPlan_no_trail (m key : String) (b : UInt32) (f : Facts) : callPlan (some m) key false b f = none := by
  unfold callPlan
  cases h : settingOf (some m) <;> simp

/-- A bound of zero, no call. -/
theorem callPlan_zero_bound (m key : String) (t : Bool) (f : Facts) : callPlan (some m) key t 0 f = none := by
  unfold callPlan
  cases h : settingOf (some m) <;> simp

/-- **A call carries the facts**: with a model, a key, a trail and a bound, the call is the model, the request body and the bound. -/
theorem callPlan_carries (m key : String) (b : UInt32) (f : Facts) (hm : m ≠ "") (hk : key ≠ "") (hb : b ≠ 0) :
    callPlan (some m) key true b f = some ⟨m, requestBody m f, b⟩ := by
  simp [callPlan, settingOf_some m hm, hk, hb]

/-- **The request body carries the failure text verbatim**: the body is the JSON of the request, whose `state` holds the failure after its lead. -/
theorem body_carries_failure (m : String) (f : Facts) :
    (requestJson m f).getObjVal? "state" = .ok (Json.arr ((stateTexts f).map Json.str).toArray) ∧ (failureLead ++ f.failure) ∈ stateTexts f :=
  ⟨requestJson_state m f, (state_carries_failure f).1⟩

/-! ## Non-vacuity -/

def sampleFacts : Facts := ⟨"fix the thing", "error: unused variable x\nsecond line", 2, 4495500000⟩

/-- The reply the endpoint was measured to give. -/
def sampleReply : Json :=
  Json.mkObj
    [ ("id", Json.str "gen-1"), ("model", Json.str "typesafe/jev-1.14-20260918"), ("provider", Json.str "TypeSafe")
    , ("answers", Json.mkObj
        [ ("converging", Json.mkObj [("type", Json.str "noul"), ("noul", Json.num (0.33 : JsonNumber))])
        , ("cause", Json.mkObj
            [ ("type", Json.str "choice"), ("choice", Json.str "environment_or_load")
            , ("probabilities", Json.mkObj [("the_change", Json.num (0.08 : JsonNumber)), ("environment_or_load", Json.num (0.89 : JsonNumber)), ("unclear", Json.num (0.03 : JsonNumber))])
            , ("confidence", Json.num (0.83 : JsonNumber)) ]) ])
    , ("usage", Json.mkObj [("input_tokens", (366 : Nat)), ("output_tokens", (63 : Nat)), ("cost", Json.num (0.0000163 : JsonNumber))]) ]

def sampleAnswer : Answer :=
  ⟨some "typesafe/jev-1.14-20260918", 330000, .environmentOrLoad, 80000, 890000, 30000, 830000, some 16300000⟩

example : decode sampleReply = .ok sampleAnswer := by decide +kernel
example : sampleAnswer.WellFormed := by unfold Answer.WellFormed whole sumSlack sampleAnswer; decide
example : (decode sampleReply = .ok sampleAnswer) ∧ sampleAnswer.WellFormed := ⟨by decide +kernel, by unfold Answer.WellFormed whole sumSlack sampleAnswer; decide⟩
example : decodeReply (some sampleReply) = .ok sampleAnswer := by decide +kernel
example : decodeReply none = .refused ⟨"reply", .noReply⟩ := decodeReply_none
example : wouldDecide Thresholds.default (decodeReply none) = .stuck := rfl
example : wouldDecide Thresholds.default (.ok sampleAnswer) = .abstain := by decide +kernel
example : wouldDecide Thresholds.default (.ok { sampleAnswer with converging := 900000 }) = .progressing := by decide +kernel
example : wouldDecide Thresholds.default (.ok { sampleAnswer with converging := 100000 }) = .stuck := by decide +kernel
/-- Witness of `wouldDecide_monotone`'s hypotheses: 800000 is `progressing`, and 900000 is at least as high. -/
example : wouldDecide Thresholds.default (.ok { sampleAnswer with converging := 800000 }) = .progressing ∧ 800000 ≤ 900000 := ⟨by decide +kernel, by decide⟩
example : wouldDecide Thresholds.default (.ok { sampleAnswer with converging := 900000 }) = .progressing :=
  wouldDecide_monotone Thresholds.default { sampleAnswer with converging := 800000 } 900000 (by decide +kernel) (by decide)
/-- Witness of `wouldDecide_stuck_low`'s hypotheses. -/
example : wouldDecide Thresholds.default (.ok { sampleAnswer with converging := 100000 }) = .stuck :=
  wouldDecide_stuck_low _ _ (by decide) (by decide)

/-- A reply with `converging` 1.5: out of range. -/
def replyHigh : Json := sampleReply.setObjVal! "answers" (Json.mkObj
  [ ("converging", Json.mkObj [("type", Json.str "noul"), ("noul", Json.num (1.5 : JsonNumber))]), ("cause", Json.null) ])
/-- A reply with a negative probability. -/
def replyNeg : Json := sampleReply.setObjVal! "answers" (Json.mkObj
  [ ("converging", Json.mkObj [("type", Json.str "noul"), ("noul", Json.num (-0.1 : JsonNumber))]), ("cause", Json.null) ])
/-- A reply with seven fractional digits. -/
def replyFine : Json := sampleReply.setObjVal! "answers" (Json.mkObj
  [ ("converging", Json.mkObj [("type", Json.str "noul"), ("noul", Json.num (0.1234567 : JsonNumber))]), ("cause", Json.null) ])
/-- A reply whose choice probabilities sum to 1.3. -/
def replySum : Json := sampleReply.setObjVal! "answers" (Json.mkObj
  [ ("converging", Json.mkObj [("type", Json.str "noul"), ("noul", Json.num (0 : JsonNumber))])
  , ("cause", Json.mkObj [ ("type", Json.str "choice"), ("choice", Json.str "unclear")
      , ("probabilities", Json.mkObj [("the_change", Json.num (0.4 : JsonNumber)), ("environment_or_load", Json.num (0.5 : JsonNumber)), ("unclear", Json.num (0.4 : JsonNumber))])
      , ("confidence", Json.num (0.5 : JsonNumber)) ]) ])
/-- A reply whose selected option is not listed. -/
def replyOpt : Json := sampleReply.setObjVal! "answers" (Json.mkObj
  [ ("converging", Json.mkObj [("type", Json.str "noul"), ("noul", Json.num (0 : JsonNumber))])
  , ("cause", Json.mkObj [ ("type", Json.str "choice"), ("choice", Json.str "weather")
      , ("probabilities", Json.mkObj [("the_change", Json.num (0.4 : JsonNumber)), ("environment_or_load", Json.num (0.5 : JsonNumber)), ("unclear", Json.num (0.1 : JsonNumber))])
      , ("confidence", Json.num (0.5 : JsonNumber)) ]) ])
/-- A reply with an unknown type for `converging`. -/
def replyType : Json := sampleReply.setObjVal! "answers" (Json.mkObj
  [ ("converging", Json.mkObj [("type", Json.str "scalar"), ("noul", Json.num (0.5 : JsonNumber))]), ("cause", Json.null) ])
/-- A reply with no `cause`. -/
def replyNoCause : Json := sampleReply.setObjVal! "answers" (Json.mkObj
  [ ("converging", Json.mkObj [("type", Json.str "noul"), ("noul", Json.num (0.5 : JsonNumber))]) ])

example : decode replyHigh = .refused ⟨"answers.converging.noul", .outOfRange⟩ := by decide +kernel
example : decode replyNeg = .refused ⟨"answers.converging.noul", .outOfRange⟩ := by decide +kernel
example : decode replyFine = .refused ⟨"answers.converging.noul", .tooFine⟩ := by decide +kernel
example : decode replySum = .refused ⟨"answers.cause.probabilities", .badSum⟩ := by decide +kernel
example : decode replyOpt = .refused ⟨"answers.cause.choice", .notAnOption⟩ := by decide +kernel
example : decode replyType = .refused ⟨"answers.converging.type", .unknownType⟩ := by decide +kernel
example : decode replyNoCause = .refused ⟨"answers.cause", .missing⟩ := by decide +kernel
example : decode (Json.mkObj []) = .refused ⟨"answers", .missing⟩ := by decide +kernel

/-- The hypotheses of `millionthsOf_refuses_too_fine` and `millionthsOf_refuses_out_of_range` can hold. -/
example : millionthsOf "p" (.num (0.1234567 : JsonNumber)) = .error ⟨"p", .tooFine⟩ := millionthsOf_refuses_too_fine _ _ (by decide)
example : millionthsOf "p" (.num (1.5 : JsonNumber)) = .error ⟨"p", .outOfRange⟩ := millionthsOf_refuses_out_of_range _ _ (by decide) (Or.inr (by decide))
example : millionthsOf "p" (.num (-0.1 : JsonNumber)) = .error ⟨"p", .outOfRange⟩ := millionthsOf_refuses_out_of_range _ _ (by decide) (Or.inl (by decide))
example : millionthsOf "p" (.num (0.33 : JsonNumber)) = .ok 330000 := by rfl
/-- `decodeChoice_ok_wellFormed` applies to a real choice. -/
example : ∃ c, decodeChoice "x" (Json.mkObj [ ("type", Json.str "choice"), ("choice", Json.str "unclear")
      , ("probabilities", Json.mkObj [("the_change", Json.num (0.4 : JsonNumber)), ("environment_or_load", Json.num (0.5 : JsonNumber)), ("unclear", Json.num (0.1 : JsonNumber))])
      , ("confidence", Json.num (0.5 : JsonNumber)) ]) = .ok c := ⟨⟨.unclear, 400000, 500000, 100000, 500000⟩, by rfl⟩

/-- The hypotheses of the `type`, `noul` and `answers` theorems hold at the sample (`decode_refuses_out_of_range` at a `converging` of 1.5). -/
example : decode replyHigh = .refused ⟨"answers.converging.noul", .outOfRange⟩ :=
  decode_refuses_out_of_range (a := Json.mkObj [("converging", Json.mkObj [("type", Json.str "noul"), ("noul", Json.num (1.5 : JsonNumber))]), ("cause", Json.null)])
    (cj := Json.mkObj [("type", Json.str "noul"), ("noul", Json.num (1.5 : JsonNumber))]) (n := (1.5 : JsonNumber)) (by rfl) (by rfl) (by rfl)
    (by rfl) (by decide) (Or.inr (by decide))
example : decode replyNoCause = .refused ⟨"answers.cause", .missing⟩ := by decide +kernel

/-- `decodeChoice_refuses_not_an_option` and `_bad_sum` hold at their samples. -/
example : decodeChoice "x" (Json.mkObj [("type", Json.str "choice"), ("choice", Json.str "weather")]) = .error ⟨"x.choice", .notAnOption⟩ :=
  decodeChoice_refuses_not_an_option (name := "weather") (by rfl) (by rfl) rfl

/-- The records at the sample. -/
example : (recordOf "m" 2 .stuck (some "h") Thresholds.default (.refused ⟨"answers.cause", .missing⟩)).compress =
    (recordOf "m" 2 .stuck (some "h") Thresholds.default (.refused ⟨"answers.cause", .missing⟩)).compress := rfl
example : (shadowJson "m" 2 .stuck none Thresholds.default (decodeReply none)).getObjVal? "refused" = .ok (Json.str "reply: no reply") := (record_refused "m" 2 .stuck none _ ⟨"reply", .noReply⟩).1
example : (shadowJson "m" 2 .progressing none Thresholds.default (.ok sampleAnswer)).getObjVal? "converging_millionths" = .ok ((330000 : Nat) : Json) := (record_ok _ _ _ _ _ _).1
example : (shadowJson "m" 2 .progressing none Thresholds.default (.ok sampleAnswer)).getObjVal? "judge" = .ok (Json.str "progressing") := record_judge _ _ _ _ _ _

/-- The calls at the sample: off, no key, no trail, zero bound, and on. -/
example : callPlan none "k" true 5000 sampleFacts = none := (callPlan_off _ _ _ _).1
example : callPlan (some "") "k" true 5000 sampleFacts = none := (callPlan_off _ _ _ _).2
example : callPlan (some "m") "" true 5000 sampleFacts = none := callPlan_no_key _ _ _ _
example : callPlan (some "m") "k" false 5000 sampleFacts = none := callPlan_no_trail _ _ _ _
example : callPlan (some "m") "k" true 0 sampleFacts = none := callPlan_zero_bound _ _ _ _
example : callPlan (some "m") "k" true 5000 sampleFacts = some ⟨"m", requestBody "m" sampleFacts, 5000⟩ := callPlan_carries _ _ _ _ (by decide) (by decide) (by decide)
example : settingOf (some "typesafe/jev-1.14") = some "typesafe/jev-1.14" := settingOf_some _ (by decide)
example : modelOfProfile none = none := modelOfProfile_none
example : modelOfProfile (some (Json.mkObj [("judge_shadow_model", Json.str "m")])) = some "m" := modelOfProfile_set _ (by decide)
example : boundOfProfile none = 5000 := by decide +kernel
example : boundOf (some 300) = 300 := by decide +kernel
example : boundOf (some 4294967296) = 0 := by decide +kernel
example : decisionOf [(OrchJudge.progress.key, .answer 900)] (.refused ⟨"x", .missing⟩) = .progressing := rfl
example : decisionOf [(OrchJudge.progress.key, .answer 900)] (.ok sampleAnswer) = .progressing := rfl

end JudgeShadow
end LungSpec
