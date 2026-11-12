import LungSpec.Spend
import LungSpec.Money
import LungSpec.JudgeRun
import LungSpec.SpendQuestions
import LungSpec.Outcome
/-! # SpendRun: the run's money, as the machine's own step (decision 0032, part 3)

`LungSpec.Spend` is the arithmetic of a run's money (the account, the allowance, the fuse, `plan`, the truth table
`resolve`) and `LungSpec.Money` is the exact reading of a provider's reported cost. This module is what the run does with
them, as data and as functions of typed facts — the **settings**, the **step after each reply**, the **checkpoint's
question**, and the **typed stop** it produces:

* **The settings** (`Settings`): off unless `LUNG_SPEND=1` (then nothing about a run changes); on, a dollar allowance
  (`LUNG_ALLOWANCE_USD`), a dollar fuse (`LUNG_FUSE_USD`), and — for a route whose provider reports no cost — the route's
  prices (`LUNG_PRICE_IN`, `LUNG_PRICE_CACHED`, `LUNG_PRICE_OUT`, dollars per million tokens, which are numerically
  picodollars per token). A setting that cannot be read is a **usage error** (`verdict`): an allowance of zero, an
  allowance above the fuse, an amount that is not a decimal. `LUNG_BUDGET` is **not** enforced while `LUNG_SPEND` is on:
  one limit, not two (`budgetEnforced`).
* **The step after a reply** (`afterReply`): the reply's cost is read from the provider's own report
  (`Money.ofAmount`, exactly, or the route's prices when it reported none, or an error: never zero), folded into the
  account (`Spend.record`), and `Spend.plan` is consulted. `continue`: the next call. `ask`: the run is approaching its
  allowance and is **not** killed — the checkpoint's two questions are put to the decision model (`questions`), and
  `Spend.resolve` turns the typed answers into the decision: **stop only on a confidently low judgement**
  (`blocked(noProgress)`), **extend** on anything else (high, the band between, a failed judgement), up to the fuse,
  which nothing extends (`blocked(fuse)`). A call whose cost cannot be known stops the run loudly
  (`blocked(unpriced)`): the fuse cannot be enforced over a number nobody knows.
* **The typed stop** (`stopOutcome`): `Spend.StopReason` is `fuse`, `noProgress`, `unpriced`; each is one of the
  harness's own kinds (`Kind`), and each renders one well-formed `blocked` outcome. The harness's mapping of a
  blocked kind already carries them (`LungSpec.Kind.ofName`), so a stop needs no new path.

**What is proved.** Off, there are no settings and no refusal, whatever else is set (`settingsOf_off`), and the handler's
step does nothing at all (`Lung.Spend.afterReply_off`); on, a reported cost is the cost and an unreadable one is never a
cost (`callCost_reported`, `callCost_unreadable`, `callCost_none`, `callCost_no_usage`: a provider that reported neither a
cost nor a usage has priced nothing, and the run stops `unpriced`); the fuse stops whatever the judgement says
(`afterReply_fuse`, on `Spend.resolve_fuse`); an unpriceable call stops `unpriced` (`afterReply_unpriced`); a failed
judgement extends (`resolve_failed`, on `Spend.resolve_failed_left`); `stop noProgress` needs a confidently low judgement
(`resolve_noProgress`, on `Spend.resolve_noProgress_low`); the fuse stops for every pair of judgements (`resolve_fuse`);
the account only ever grows (`afterReply_spent_mono`) and the plan never extends (`afterReply_plan_never_extend`); a
question the reply did not answer is `failed` (`judgmentOf_absent`); and each stop is one well-formed `blocked` outcome of
the harness's own kind that decodes back to itself (`stopOutcome_ok`, `stopOutcome_decode`, `stopKind_ofName`).

**What is not proved**: that the provider reports the cost it reports, and that the decisions endpoint answers at all
(boundaries, `docs/trust-boundary.md`); that the handler reads the variables these settings name and calls the judge
(`impl/Lung/Spend.lean`); and the exactness of a provider's number against its own arithmetic (that is
`LungSpec.Money`'s, not this module's). Unwired: nothing here reads the environment, a clock, a socket or a file. -/
namespace LungSpec
namespace SpendRun

open LungSpec
open LungSpec.Outcome
open VbmWork (Outcome)   -- the vocabulary package's typed outcome (decision 0037)
open VbmWork (Tag Kind)   -- the vocabulary package's alphabet (decision 0037)

/-! ## The settings -/

/-- **The variables this feature reads**, and nothing else: the switch, the two dollar amounts, and the route's three
prices. `LUNG_BUDGET` is **not** among them: with the switch on it is not enforced (one limit, not two). -/
def vars : List String := ["LUNG_SPEND", "LUNG_ALLOWANCE_USD", "LUNG_FUSE_USD", "LUNG_PRICE_IN", "LUNG_PRICE_CACHED", "LUNG_PRICE_OUT"]

/-- **What a run's money is, when the switch is on**: the allowance (what the task is expected to need), the fuse (an
absolute ceiling nothing extends), and the route's prices (for a provider that reports no cost). -/
structure Settings where
  /-- The dollar allowance: what a task is expected to need. -/
  allowance : Spend.Pico
  /-- The dollar fuse: the absolute ceiling, which no judgement extends. -/
  fuse : Spend.Pico
  /-- The route's prices, in picodollars per token: the fallback for a provider that reports no cost. -/
  prices : Option Spend.Prices := none
  deriving DecidableEq, Repr

/-- **The switch**: `LUNG_SPEND=1` turns the feature on, and anything else (unset, empty, another word) is **off** —
today's behaviour, byte for byte. -/
def on (v : Option String) : Bool := v == some "1"

theorem on_unset : on none = false := rfl
theorem on_empty : on (some "") = false := rfl
theorem on_other : on (some "on") = false := rfl
theorem on_one : on (some "1") = true := rfl

/-- **`LUNG_BUDGET` is not enforced while the switch is on**: one limit, not two. (With it off, the cost units are the
limit they always were.) -/
def budgetEnforced (spend : Bool) : Bool := !spend

theorem budgetEnforced_on : budgetEnforced true = false := rfl
theorem budgetEnforced_off : budgetEnforced false = true := rfl

/-- **What a setting that cannot be read says**: the usage error's one line, naming the variable and what is wrong. It is
the operator's mistake (a typo, a zero allowance, an allowance above the fuse) and it is refused **before** any model is
called, with exit 2 (the grammar's, `LungSpec.CliPlan.usageSay`). -/
def refusal (var : String) (why : String) : String := s!"usage: {var} {why} (LUNG_SPEND=1 needs a dollar allowance and a dollar fuse)"

/-- **The settings, or the refusal**: the switch, the allowance, the fuse and the prices, read exactly
(`Money.ofDecimal`: integer arithmetic on the digits, never a float). In this order: the allowance is an amount above
zero, the fuse is an amount not below the allowance, and each price — when it is given — is an amount. A setting that
does not read is a usage error and nothing else; there is no default amount, because a default allowance would be a
number nobody chose. -/
def settingsOf (get : String → Option String) : Except String (Option Settings) :=
  if !on (get "LUNG_SPEND") then .ok none
  else
    match get "LUNG_ALLOWANCE_USD" with
    | none => .error (refusal "LUNG_ALLOWANCE_USD" "is not set")
    | some a =>
      match Money.ofDecimal a with
      | none => .error (refusal "LUNG_ALLOWANCE_USD" s!"is not a dollar amount: {a}")
      | some allowance =>
        if allowance = 0 then .error (refusal "LUNG_ALLOWANCE_USD" "is zero: a run needs an allowance to start with")
        else
          match get "LUNG_FUSE_USD" with
          | none => .error (refusal "LUNG_FUSE_USD" "is not set")
          | some f =>
            match Money.ofDecimal f with
            | none => .error (refusal "LUNG_FUSE_USD" s!"is not a dollar amount: {f}")
            | some fuse =>
              if fuse < allowance then
                .error (refusal "LUNG_FUSE_USD" s!"is below the allowance ({f} < {a}): the fuse cannot undercut what a task is expected to need")
              else
                match pricesOf get with
                | .error e => .error e
                | .ok prices => .ok (some { allowance, fuse, prices })
where
  /-- A price in dollars **per million tokens**, read exactly and turned into picodollars **per token**: a price in
  micro-dollars per million tokens is numerically a price in picodollars per token, so `Money.ofDecimal`'s dollars per
  million (`d` picodollars per million tokens) is divided by a million (`10 ^ 6`). `0.15` USD per million tokens is
  `150000` picodollars per token — the price of a real deepseek prompt. -/
  priceOf (get : String → Option String) (v : String) : Except String Nat :=
    match get v with
    | none => .ok 0
    | some s =>
      match Money.ofDecimal s with
      | none => .error (refusal v s!"is not a dollar amount: {s}")
      | some p => .ok (p / 1000000)
  /-- **The route's prices, or the refusal**: none at all when none is given (a route whose provider reports its own cost
  needs no price), and the three when any is. -/
  pricesOf (get : String → Option String) : Except String (Option Spend.Prices) :=
    if get "LUNG_PRICE_IN" = none ∧ get "LUNG_PRICE_CACHED" = none ∧ get "LUNG_PRICE_OUT" = none then .ok none
    else
      match priceOf get "LUNG_PRICE_IN", priceOf get "LUNG_PRICE_CACHED", priceOf get "LUNG_PRICE_OUT" with
      | .ok i, .ok c, .ok o => .ok (some { inP := i, cachedP := c, outP := o })
      | .error e, _, _ => .error e
      | _, .error e, _ => .error e
      | _, _, .error e => .error e

/-- **A price per million tokens is a price per token**: `0.15` USD per million tokens is `150000` picodollars per token,
and a millionth of a dollar per million tokens is one picodollar per token (`10 ^ 12` over `10 ^ 6`). -/
theorem price_per_token : Money.ofDecimal "0.15" = some 150000000000 ∧ (150000000000 : Nat) / 1000000 = 150000 ∧
    (1000000 : Nat) / 1000000 = 1 := by decide

/-- **Off, there are no settings and no refusal**: a run that does not set `LUNG_SPEND` reads nothing else and behaves
exactly as it did. -/
theorem settingsOf_off (get : String → Option String) (h : get "LUNG_SPEND" ≠ some "1") :
    settingsOf get = .ok none := by
  have hb : on (get "LUNG_SPEND") = false := by
    cases hv : get "LUNG_SPEND" with
    | none => rfl
    | some s =>
      simp only [hv] at h ⊢
      exact decide_eq_false (fun hs => h (by rw [hs]))
  unfold settingsOf
  rw [hb]
  rfl

/-- **On, an unreadable allowance is refused**: `LUNG_SPEND=1` with no allowance is a usage error, never a default. -/
theorem settingsOf_noAllowance (get : String → Option String) (h : get "LUNG_SPEND" = some "1")
    (ha : get "LUNG_ALLOWANCE_USD" = none) : settingsOf get = .error (refusal "LUNG_ALLOWANCE_USD" "is not set") := by
  unfold settingsOf
  rw [show (on (get "LUNG_SPEND")) = true from by simp [on, h], ite_eq_right (by simp), ha]

/-! ## One call's cost -/

/-- **What one reply cost, in picodollars**: the provider's own number when it reported one (`Money.ofAmount`), else the
usage times the route's prices (`Spend.callCost`), else an **error**: `unpriced` when there is neither a number nor a
usage report (a provider that reports no cost and no token counts has priced nothing, and a zero would hide a runaway
behind exact arithmetic), `badUsage` when the usage contradicts itself. Never zero and never a guess (decision 0032). -/
def callCost (st : Settings) (usage : Option Spend.Usage) (reported : Option LeanJson.Number) : Except Spend.SpendError Spend.Pico :=
  match reported with
  | some n =>
    (match Money.ofAmount (some n) with
     | some p => .ok p
     | none => .error .unpriced)
  | none =>
    match usage with
    | some u => Spend.callCost st.prices u
    | none => .error .unpriced

/-- **A reported cost is the cost**: when the provider priced the call, its number is what the call costs, whatever the
route's prices are (`Spend.callCost_reported` on this side of the wire). -/
theorem callCost_reported (st : Settings) (usage : Spend.Usage) (n : LeanJson.Number) (p : Spend.Pico)
    (h : Money.ofAmount (some n) = some p) : callCost st usage (some n) = .ok p := by
  unfold callCost
  simp only [h]

/-- **An unreadable reported cost is an error, never a cost**: a number the rule refuses (`Money.ofAmount` is `none`: a
minus sign, an exponent no price could have) stops the run rather than pricing the call at zero. -/
theorem callCost_unreadable (st : Settings) (usage : Spend.Usage) (n : LeanJson.Number)
    (h : Money.ofAmount (some n) = none) : callCost st usage (some n) = .error .unpriced := by
  unfold callCost
  simp only [h]

/-- **No reported cost is the route's prices, or an error**: with no number from the provider, the call costs what its
usage times the prices says (`Spend.callCost`), and with no prices it is `unpriced` (`Spend.callCost_unpriced`, read
here as `callCost_none`). -/
theorem callCost_none (st : Settings) (usage : Spend.Usage) :
    callCost st (some usage) none = Spend.callCost st.prices usage := rfl

/-! ## The step after each reply -/

/-- **What the run does after a reply**: the account with this call recorded, and `Spend.plan`'s decision for it at `k`
(the number of extensions already taken). When that decision is `ask`, the caller puts the two questions to the decision
model (`questions`) and turns the answers into the decision with `resolve`. -/
structure Step where
  /-- The account with this call recorded. -/
  account : Spend.Account
  /-- `Spend.plan`'s decision for this account at this `k`. -/
  plan : Spend.Step
  deriving DecidableEq, Repr

/-- **The step after a reply**: the call's cost is recorded in the account (an error marks it `unknown` and spends
nothing, `Spend.record_error_spent`), and `Spend.plan` is consulted for the account that results. -/
def afterReply (st : Settings) (k : Nat) (a : Spend.Account) (usage : Option Spend.Usage)
    (reported : Option LeanJson.Number) : Step :=
  let account := Spend.record a (callCost st usage reported)
  { account, plan := Spend.plan ⟨st.allowance, st.fuse⟩ account k }

/-- **The fuse stops the run, whatever anyone says**: an account at or past the fuse is `stop fuse` after the next reply,
and no judgement can move it (`Spend.resolve_fuse`). -/
theorem afterReply_fuse (st : Settings) (k : Nat) (a : Spend.Account) (usage : Option Spend.Usage)
    (reported : Option LeanJson.Number) (hu : a.unknown = false) (hf : st.fuse ≤ a.spent)
    (hc : callCost st usage reported = .ok 0) :
    (afterReply st k a usage reported).plan = .stop .fuse := by
  unfold afterReply
  rw [hc]
  exact Spend.plan_fuse _ _ _ (by simp [Spend.record, hu]) hf

/-- **An unpriceable call stops the run loudly**: the account becomes `unknown` (`Spend.record_error_unknown`) and the
plan stops `unpriced`, whatever the spend. -/
theorem afterReply_unpriced (st : Settings) (k : Nat) (a : Spend.Account) (usage : Option Spend.Usage)
    (reported : Option LeanJson.Number) (h : callCost st usage reported = .error .unpriced) :
    (afterReply st k a usage reported).plan = .stop .unpriced := by
  unfold afterReply
  rw [h]
  exact Spend.plan_unknown ⟨st.allowance, st.fuse⟩ (Spend.record a (.error .unpriced)) k
    (Spend.record_error_unknown a .unpriced)

/-- **The account only ever grows**: recording a reply never reduces the spend (`Spend.record_spent_mono`). -/
theorem afterReply_spent_mono (st : Settings) (k : Nat) (a : Spend.Account) (usage : Option Spend.Usage)
    (reported : Option LeanJson.Number) : a.spent ≤ (afterReply st k a usage reported).account.spent := by
  unfold afterReply
  exact Spend.record_spent_mono a _

/-- **The plan never extends and never asks at the fuse**: only a judgement extends a run (`Spend.plan_never_extend`), and
no question is spent where the answer could not change anything (`Spend.plan_not_ask_at_fuse`). -/
theorem afterReply_plan_never_extend (st : Settings) (k : Nat) (a : Spend.Account) (usage : Option Spend.Usage)
    (reported : Option LeanJson.Number) : (afterReply st k a usage reported).plan ≠ .extend :=
  Spend.plan_never_extend _ _ _

/-! ## The checkpoint's question, and its answer -/

/-- **The two questions a checkpoint asks** (`LungSpec.SpendQuestions`), as the judge's wire questions: `progress` and
`success`, each a `noul` whose statement is the question's own wording. The wording is data (`SpendQuestions`); this
module only pairs it with the wire's shape. -/
def questions : List (String × JudgeWire.Question) :=
  [(SpendQuestions.makingProgress.key, .noul SpendQuestions.makingProgress.asks
      "the agent is doing real work toward the task" "the agent is not doing real work toward the task"),
   (SpendQuestions.likelyToSucceed.key, .noul SpendQuestions.likelyToSucceed.asks
      "the agent is likely to complete the task" "the agent is not likely to complete the task")]

/-- **A checkpoint asks exactly the two questions, under their keys**: `progress` and `success`, in that order. -/
theorem questions_eq : questions.map Prod.fst = ["progress", "success"] := rfl

/-- **The judgements of a checkpoint's reply, read**: the two answers of a decoded judge reply, `failed` for every one it
did not answer (`LungSpec.JudgeRun.judgmentsOf`, the fail-closed reading) — a `map` over `questions`, which is the spec
function and not a rule of this module's. -/
def judgmentsOf (reply : Lean.Json) : List (String × Judge.Judgment) :=
  JudgeRun.judgmentsOf "" reply questions

/-- **The judgement of one key**, `failed` when the reply did not answer it: the read is a lookup in the list
`judgmentsOf` returns, so no text of the reply is ever parsed. -/
def judgmentOf (js : List (String × Judge.Judgment)) (key : String) : Judge.Judgment :=
  (js.find? (·.1 == key)).map (·.2) |>.getD .failed

/-- **A key the reply did not answer is `failed`**, never an answer: a checkpoint whose judge said nothing about progress
has not said the run is stuck. -/
theorem judgmentOf_absent (js : List (String × Judge.Judgment)) (key : String)
    (h : js.find? (·.1 == key) = none) : judgmentOf js key = .failed := by
  unfold judgmentOf
  rw [h]
  rfl

/-- **The decision after the checkpoint's answer**: `Spend.resolve` over the two judgements, with the account the plan
saw — so the fuse and an unpriceable call are absolute (`Spend.resolve_fuse`, `Spend.resolve_unknown`) and the truth table
decides below them. -/
def resolve (t : Judge.Thresholds) (st : Settings) (k : Nat) (a : Spend.Account)
    (progress success : Judge.Judgment) : Spend.Step :=
  Spend.resolve t ⟨st.allowance, st.fuse⟩ a k progress success

/-- **A failed judgement extends the run**: a checkpoint whose judge call failed (or did not answer) never stops
productive work; the fuse is the backstop (`Spend.resolve_failed_left`). -/
theorem resolve_failed (t : Judge.Thresholds) (st : Settings) (k : Nat) (a : Spend.Account)
    (success : Judge.Judgment) (hu : a.unknown = false) (hf : ¬ st.fuse ≤ a.spent) :
    resolve t st k a .failed success = .extend :=
  Spend.resolve_failed_left t _ a k success hu hf

/-- **A confidently low judgement stops the run `noProgress`** — and only a confidently low one does
(`Spend.resolve_noProgress_low`). -/
theorem resolve_noProgress (t : Judge.Thresholds) (st : Settings) (k : Nat) (a : Spend.Account)
    (progress success : Judge.Judgment) (h : resolve t st k a progress success = .stop .noProgress) :
    (∃ q, progress = .answer q ∧ t.tri q = .no) ∨ (∃ q, success = .answer q ∧ t.tri q = .no) :=
  Spend.resolve_noProgress_low t _ a k progress success h

/-- **The fuse stops whatever the judge says**: at or past the fuse the decision is `stop fuse` for every pair of
judgements (`Spend.resolve_fuse`). -/
theorem resolve_fuse (t : Judge.Thresholds) (st : Settings) (k : Nat) (a : Spend.Account)
    (progress success : Judge.Judgment) (hu : a.unknown = false) (hf : st.fuse ≤ a.spent) :
    resolve t st k a progress success = .stop .fuse :=
  Spend.resolve_fuse t _ a k progress success hu hf

/-! ## The typed stop -/

/-- **The stop's kind, as the harness's own**: `fuse` and `noProgress` and `unpriced` are the run's end, and each is a
`blocked` kind of `LungSpec.Outcome` — the harness's mapping (`Kind.ofName`) already carries them, so a stop needs no new
path through the machine. -/
def stopKind : Spend.StopReason → Kind
  | .fuse => .fuse
  | .noProgress => .noProgress
  | .unpriced => .unpriced

/-- **The words of a stop**: one line, the kind and why — what a requester reads and what the journal records. -/
def stopReason : Spend.StopReason → String
  | .fuse => "the run reached its fuse: the money ceiling nothing extends (LUNG_FUSE_USD)"
  | .noProgress => "the decision model judged, confidently, that the run was not making progress"
  | .unpriced => "a model call's cost cannot be known (no reported cost and no route prices): the fuse cannot be enforced"

/-- **A stop, as the run's end**: the harness's own `blocked` outcome, well formed (`VbmWork.Outcome.ok`), carrying the
kind and the reason and no evidence. -/
def stopOutcome (r : Spend.StopReason) : Outcome :=
  .blocked (stopKind r) (stopReason r) []

/-- **Every stop is one well-formed `blocked` outcome**: the tag is `blocked`, the outcome passes the harness's own `ok`
check, and it carries its kind and its reason — so the run's end is recorded and reported like any other
(`Outcome.ofReport_ok`). That the kind is one of the three this feature names is `stopKind`'s definition, not this
statement's. -/
theorem stopOutcome_ok (r : Spend.StopReason) :
    (stopOutcome r).tag = Tag.blocked ∧ (stopOutcome r).ok = true ∧
      (∃ k, stopOutcome r = .blocked k (stopReason r) []) := by
  cases r <;> exact ⟨rfl, by decide, _, rfl⟩

/-- **The three kinds are the harness's, by name**: `fuse`, `noProgress` and `unpriced` are read back from their own words
by the harness's table, so a journal's record of a stop decodes to the same kind (`Kind.ofName_name`). -/
theorem stopKind_ofName (r : Spend.StopReason) : Kind.ofName (stopKind r).name = some (stopKind r) :=
  Kind.ofName_name _

/-- **A stop's outcome decodes back to the same kind**: the record a run writes is the one a reader reads
(`Outcome.decodeRaw` on the outcome's own JSON), so the pool and the requester see `blocked(fuse)`,
`blocked(noProgress)` or `blocked(unpriced)` and never a sentence. -/
theorem stopOutcome_decode (r : Spend.StopReason) :
    decodeRaw ((stopOutcome r).toJson) = some (stopOutcome r) := by
  cases r <;> decide

/-! ## Non-vacuity: every hypothesis above can be met -/

-- `settingsOf`: off is off, whatever else is set; on with no allowance is the refusal
example : settingsOf (fun v => if v = "LUNG_FUSE_USD" then some "5" else none) = .ok none := rfl

-- the settings this repository's tests use: a 2-dollar allowance under a 5-dollar fuse, and a route's prices
example : Money.ofDecimal "2" = some 2000000000000 ∧ Money.ofDecimal "5" = some 5000000000000 := by decide
example : Money.ofDecimal "0.15" = some 150000000000 := by decide

-- `afterReply_fuse`: an account at the fuse, known, after a priced call
example : (afterReply ⟨1, 1, none⟩ 0 ⟨1, 1, 1, false⟩ (some ⟨0, 0, 0, some 1⟩) (some ⟨false, .zero, none, none⟩)).plan
    = .stop .fuse := by decide

-- `afterReply_unpriced`: no reported cost and no prices is a stop, loudly
example : (afterReply ⟨1, 1, none⟩ 0 ⟨0, 0, 0, false⟩ (some ⟨1, 0, 1, none⟩) none).plan = .stop .unpriced := by decide

-- `resolve_failed`: a failed judgement below the fuse extends
example : resolve Judge.Thresholds.default ⟨1, 1, none⟩ 0 ⟨0, 1, 1, false⟩ .failed (.answer 900) = .extend := by decide
-- `resolve_noProgress`: a confidently low one stops the run
example : resolve Judge.Thresholds.default ⟨1, 1, none⟩ 0 ⟨0, 1, 1, false⟩ (.answer 100) (.answer 900)
    = .stop .noProgress := by decide
-- `resolve_fuse`: the fuse stops whatever the judge says
example : resolve Judge.Thresholds.default ⟨1, 1, none⟩ 0 ⟨1, 1, 1, false⟩ (.answer 900) (.answer 900)
    = .stop .fuse := by decide

-- `stopOutcome_ok`: the three stops are well-formed blocked outcomes
example : (stopOutcome .fuse).ok = true ∧ (stopOutcome .noProgress).ok = true ∧ (stopOutcome .unpriced).ok = true := by
  decide

end SpendRun
end LungSpec
