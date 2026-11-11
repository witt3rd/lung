import LungSpec.Judge
import LungSpec.JudgeWire
import LungSpec.Questions
import LungSpec.Permille
import Lean
/-! # JudgeRun: one call to the decision model, as the wire carries it

`LungSpec.JudgeWire` is the wire contract (a `Request` out, a reply decoded); `LungSpec.Questions` is the wording and the
named sets of questions. This module is the **call**, as data and as a reading of the reply: what is put in the request
(`requestOf`), what the reply means for every question of a set (`judgmentsOf`), what the audit record of one call says
(`record`), the line the command prints (`judgeLine`), and the usage the provider reports (`usageOf`).

* **Fail closed, for the whole set.** A reply that does not decode gives `failed` for **every** question of the set and an
  `answer` for none (`set_judgments_failed`, `set_failed_is_not_answer`). A decode error, an absent name and an answer of
  another type are the same rule at `JudgeWire.judgmentOf`; here it is applied to a whole set, once.
* **One entry per question, always all of them, in the set's order** (`judgmentsOf_names`: it is a `map` over the set).
* **The cost the provider reports is exact, or absent**: `picodollarsOf` is the number of picodollars in the reported
  cost, and `picodollars_eq_scale` is the arithmetic identity behind it (there is no float in it); a cost it cannot name
  exactly is `none`, never rounded, and a missing cost is never zero (`usageOf_no_cost`).

**What is not proved, and why.** That the endpoint answers at all, that its probabilities are calibrated, and that a host
serves this codec over `substrate/http.c` (the provider's contract, `docs/trust-boundary.md`); that the environment variable
a name stands for holds what that name says (`LUNG_JUDGE_URL`, `OPENROUTER_API_KEY`, ...: the handler reads it); that
`Json.compress` keeps the numbers this record is built from (the toolchain's text functions). No I/O, no heuristic, no
regex, no numeric limit is in this module: the transport bound is the handler's and is named in `docs/limits.md`.
**Unwired**: nothing here starts an agent, a pool run or a router. -/
namespace LungSpec
namespace JudgeRun

open Lean (Json JsonNumber)

/-! ## What is put in the request -/

/-- **One request**: the model, the state (a `Json` object: the state file, as it was read) and the named questions of a
set, in the set's order. -/
def requestOf (model : String) (state : Json) (qs : List (String × JudgeWire.Question)) : JudgeWire.Request :=
  ⟨model, state, qs⟩

/-- The request as the bytes the endpoint takes: `JudgeWire.Request.toJson`, the one encoder (`toJson_carries_question`). -/
def requestBody (r : JudgeWire.Request) : String := r.toJson.compress

/-- **The request carries the state object unchanged** (`JudgeWire.Request.toJson_state`), so what the state file said is
what the questions are asked about. -/
theorem requestOf_state {model : String} {qs : List (String × JudgeWire.Question)} {state : Json} :
    ((requestOf model state qs).toJson).getObjVal? "state" = .ok state := by
  unfold requestOf
  rw [JudgeWire.Request.toJson_state]

/-- **The request's names are the set's, in its order** (`JudgeWire.Request.names`) — the list `JudgeWire.decode` compares
a reply's answer names against. -/
theorem requestOf_names (model : String) (state : Json) (qs : List (String × JudgeWire.Question)) :
    JudgeWire.Request.names (requestOf model state qs) = qs.map Prod.fst := by
  unfold requestOf JudgeWire.Request.names
  rfl

/-! ## The judgment of a whole set -/

/-- **Every question of a set, judged**: one entry per question, in the set's order, always all of them. Each name is read
out of `JudgeWire.judgmentOf` applied to `JudgeWire.decode` of **the set's own request** and the reply — a decoded `noul`
answer is `.answer p` in permille, and a decode error, an absent name or an answer of another type is `.failed` (decision
0026). Nothing but that spec function decides here: this is a `map`, not a rule of its own. -/
def judgmentsOf (model : String) (reply : Json) (qs : List (String × JudgeWire.Question)) :
    List (String × Judge.Judgment) :=
  qs.map fun p => (p.1, JudgeWire.judgmentOf (JudgeWire.decode (requestOf model Json.null qs) reply) p.1)

/-- **The set's entries are its questions, name for name**: one entry per question, none invented, none dropped. -/
theorem judgmentsOf_names (model : String) (reply : Json) (qs : List (String × JudgeWire.Question)) :
    (judgmentsOf model reply qs).map Prod.fst = qs.map Prod.fst := by
  simp [judgmentsOf]

/-- **FAIL CLOSED, for the whole set**: when the reply does not decode, the answers of the set — its entries' second
components — are `failed` for every question, whatever the reply held. -/
theorem set_judgments_failed {model : String} {reply : Json} {qs : List (String × JudgeWire.Question)}
    {e : JudgeWire.DecodeError} (h : JudgeWire.decode (requestOf model Json.null qs) reply = .error e) :
    (judgmentsOf model reply qs).map Prod.snd = qs.map (fun _ => Judge.Judgment.failed) := by
  unfold judgmentsOf
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  show JudgeWire.judgmentOf (JudgeWire.decode (requestOf model Json.null qs) reply) p.1 = _
  rw [h]
  rfl

/-- **FAIL CLOSED, entry by entry**: when the reply does not decode, no entry of the set is anything but `failed`. -/
theorem set_failed_every {model : String} {reply : Json} {qs : List (String × JudgeWire.Question)}
    {e : JudgeWire.DecodeError} (h : JudgeWire.decode (requestOf model Json.null qs) reply = .error e)
    {pair : String × Judge.Judgment} (hm : pair ∈ judgmentsOf model reply qs) : pair.2 = .failed := by
  unfold judgmentsOf at hm
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
  show JudgeWire.judgmentOf (JudgeWire.decode (requestOf model Json.null qs) reply) p.1 = _
  rw [h]
  rfl

/-- **FAIL CLOSED: a reply that does not decode renders no question of the set as an `answer`** — decision 0026's "a
failed call is an ERROR and never an answer", for every question of the set and every probability. -/
theorem set_failed_is_not_answer {model : String} {reply : Json} {qs : List (String × JudgeWire.Question)}
    {e : JudgeWire.DecodeError} (h : JudgeWire.decode (requestOf model Json.null qs) reply = .error e)
    {name : String} {p : Nat} : (name, Judge.Judgment.answer p) ∉ judgmentsOf model reply qs := by
  intro hm
  have he := set_failed_every h hm
  simp only at he
  exact Judge.Judgment.noConfusion he

/-- **A decoded reply is judged by its own answer**: for a question of the set that the reply answered with a `noul`, the
entry `.answer p` is in the list — that is `JudgeWire.judgmentOf_answer_iff` read out of the set's `map`. -/
theorem judgmentOf_mem_ok {model : String} {reply : Json} {qs : List (String × JudgeWire.Question)}
    {name : String} {q : JudgeWire.Question} (hq : (name, q) ∈ qs) {as : List (String × JudgeWire.Answer)}
    (hdec : JudgeWire.decode (requestOf model Json.null qs) reply = .ok as) {p : Nat} :
    (JudgeWire.lookupAnswer as name = some (.noul p) → (name, Judge.Judgment.answer p) ∈ judgmentsOf model reply qs) := by
  unfold judgmentsOf
  intro hlk
  refine List.mem_map.mpr ⟨(name, q), hq, ?_⟩
  show (name, JudgeWire.judgmentOf (JudgeWire.decode (requestOf model Json.null qs) reply) name)
    = (name, Judge.Judgment.answer p)
  rw [hdec]
  exact congrArg (Prod.mk name) (JudgeWire.judgmentOf_answer_iff.mpr hlk)

/-! ## The usage the provider reports -/

/-- **The arithmetic of scaling**: for a mantissa that is not negative, scaling it by `10 ^ (12 - e)` and taking the
`Nat` commutes — the identity `picodollarsOf` uses in the branch where it names a whole number of picodollars (an exponent
at most 12, `picodollarsOf_scale`). Exactly `Int.toNat_mul` and `Int.toNat_pow_of_nonneg`: no float, no division. (At an
exponent above 12 the `Nat` subtraction `12 - e` is 0 and the statement is trivial; that branch of `picodollarsOf` is
`none`, `picodollarsOf_none_of`.) -/
theorem picodollars_eq_scale {j : JsonNumber} (hm : 0 ≤ j.mantissa) :
    (j.mantissa * (10 : Int) ^ (12 - j.exponent)).toNat = j.mantissa.toNat * 10 ^ (12 - j.exponent) := by
  rw [Int.toNat_mul hm (Int.pow_nonneg (by decide : (0 : Int) ≤ 10))]
  rw [Int.toNat_pow_of_nonneg (by decide : (0 : Int) ≤ 10)]
  rfl

/-- **A cost, in picodollars**: the mantissa at the dollar's scale, or `none` when the provider's number is finer than a
picodollar (an exponent above 12) or has no business being a cost (a negative one). Never rounded up or down: `none` is
stated, and `usageOf` then reports no cost at all (`usageOf_no_cost`). -/
def picodollarsOf (j : JsonNumber) : Option Nat :=
  if 0 ≤ j.mantissa ∧ j.exponent ≤ 12 then some (j.mantissa.toNat * 10 ^ (12 - j.exponent)) else none

/-- **A cost at the scale is its mantissa scaled up** — `picodollarsOf` at the exact branch. -/
theorem picodollarsOf_scale {j : JsonNumber} (hm : 0 ≤ j.mantissa) (he : j.exponent ≤ 12) :
    picodollarsOf j = some (j.mantissa.toNat * 10 ^ (12 - j.exponent)) := by
  unfold picodollarsOf
  rw [ite_eq_left]
  exact ⟨hm, he⟩

/-- **A cost finer than a picodollar is `none`**: a number whose exponent is above 12 is not rounded into picodollars. -/
theorem picodollarsOf_none_of {j : JsonNumber} (he : 12 < j.exponent) : picodollarsOf j = none := by
  unfold picodollarsOf
  rw [ite_eq_right]
  omega

/-- **A cost is not negative**: a negative number is no cost, and `picodollarsOf` refuses it instead of scaling it. -/
theorem picodollarsOf_none_neg {j : JsonNumber} (hm : j.mantissa < 0) : picodollarsOf j = none := by
  unfold picodollarsOf
  rw [ite_eq_right]
  omega

/-- **The measured call costs what the record says**: the cost of one call, measured at about $0.0001 (decisions 0026 and
0032; the endpoint's `{"cost":0.0001}`), is **100000000 picodollars** — the toolchain reads that spelling as a mantissa of
1 at an exponent of 4, and `picodollarsOf` scales it by 10^8. -/
theorem picodollarsOf_measured : picodollarsOf (0.0001 : JsonNumber) = some 100000000 := by decide

/-- A witness that `picodollarsOf_scale`'s two hypotheses can hold at the measured number: the mantissa of 0.0001 is 1
(not negative) and its exponent is 4 (at most 12). -/
theorem picodollarsOf_scale_witness :
    (0.0001 : JsonNumber).mantissa = 1 ∧ (0.0001 : JsonNumber).exponent = 4 ∧
      picodollarsOf (0.0001 : JsonNumber) = some (1 * 10 ^ (12 - 4)) :=
  ⟨rfl, rfl, picodollarsOf_scale (by decide) (by decide)⟩

/-- A witness that `picodollars_eq_scale`'s hypothesis can hold, at the measured cost: the mantissa 1 is not negative, and
the scaled `Nat` is 10^8. -/
theorem picodollars_eq_scale_witness :
    (0 ≤ (0.0001 : JsonNumber).mantissa) ∧
      ((0.0001 : JsonNumber).mantissa * (10 : Int) ^ (12 - (0.0001 : JsonNumber).exponent)).toNat
        = (0.0001 : JsonNumber).mantissa.toNat * 10 ^ (12 - (0.0001 : JsonNumber).exponent) :=
  ⟨by decide, picodollars_eq_scale (by decide)⟩

/-- A witness that `picodollarsOf_none_of`'s hypothesis can hold: 0.0000000000001 has an exponent of 13, above a
picodollar's scale, and is `none` — not rounded into picodollars. -/
theorem picodollarsOf_none_of_witness :
    12 < (⟨1, 13⟩ : JsonNumber).exponent ∧ picodollarsOf (⟨1, 13⟩ : JsonNumber) = none :=
  ⟨by decide, picodollarsOf_none_of (by decide)⟩

/-- A witness that `picodollarsOf_none_neg`'s hypothesis can hold: -1 is negative and no cost, so `picodollarsOf` is
`none` rather than a scaled negative. -/
theorem picodollarsOf_none_neg_witness :
    (⟨-1, 0⟩ : JsonNumber).mantissa < 0 ∧ picodollarsOf (⟨-1, 0⟩ : JsonNumber) = none :=
  ⟨by decide, picodollarsOf_none_neg (by decide)⟩

/-- What one call's reply says about itself: the model snapshot the provider names, and what it used. -/
structure Usage where
  /-- The model snapshot id the provider answered with (its `model` field), when it names one: *which* model answered,
  not the name we asked for (models drift, and the audit trail has to show it). -/
  model : Option String := none
  /-- The provider's own input (prompt) token count. -/
  inputTokens : Option Nat := none
  /-- The provider's own output (completion) token count. -/
  outputTokens : Option Nat := none
  /-- The cost the provider reported (`usage.cost`), in picodollars; `none` when it reported none or a number finer than
  a picodollar (`picodollarsOf`). It is never `some 0` for a missing cost. -/
  cost : Option Nat := none
  deriving DecidableEq, Repr

/-- A JSON object's field, if it has one (an absent key and a value of another shape are the same `none`). -/
def field? (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- A natural-number field of an object, exactly: a fractional number is not a token count. -/
def natField? (j : Json) (k : String) : Option Nat := (field? j k).bind fun x => (x.getNat?).toOption

/-- A number field of an object. -/
def numField? (j : Json) (k : String) : Option JsonNumber := (field? j k).bind fun x => x.getNum?.toOption

/-- A string field of an object. -/
def strField? (j : Json) (k : String) : Option String := (field? j k).bind fun x => x.getStr?.toOption

/-- **What a reply says about the call**: the model it names, and the `usage` object's two counts and its cost. What the
reply does not carry is `none`; a cost finer than a picodollar is `none` too (`picodollarsOf`). -/
def usageOf (reply : Json) : Usage :=
  let u := (field? reply "usage").getD Json.null
  { model := strField? reply "model"
  , inputTokens := natField? u "input_tokens"
  , outputTokens := natField? u "output_tokens"
  , cost := (numField? u "cost").bind picodollarsOf }

/-- **A reply with no `usage` reports no numbers**: the cost and the counts are `none`, never `some 0` (decision 0032: an
unpriceable call is never zero, and a zero would hide a runaway behind exact arithmetic). -/
theorem usageOf_empty :
    (usageOf (Json.mkObj [])).cost = none ∧ (usageOf (Json.mkObj [])).inputTokens = none ∧
      (usageOf (Json.mkObj [])).outputTokens = none ∧ (usageOf (Json.mkObj [])).model = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **A cost the provider did not report is `none`, not zero**: usage with a count and no `cost`. -/
theorem usageOf_no_cost :
    (usageOf (Json.mkObj [("usage", Json.mkObj [("input_tokens", (10 : Json))])])).cost = none := rfl

/-- **The 2026-11-08 shape of a reply is read exactly**: the counts 476 and 70 and the cost 0.0001 — 100000000 picodollars
— from the object the endpoint returns. -/
theorem usageOf_measured :
    (usageOf (Json.mkObj
      [ ("usage", Json.mkObj [("input_tokens", (476 : Json)), ("output_tokens", (70 : Json)),
          ("cost", Json.num (0.0001 : JsonNumber))]) ])).cost = some 100000000 ∧
      (usageOf (Json.mkObj
      [ ("usage", Json.mkObj [("input_tokens", (476 : Json)), ("output_tokens", (70 : Json)),
          ("cost", Json.num (0.0001 : JsonNumber))]) ])).inputTokens = some 476 ∧
      (usageOf (Json.mkObj
      [ ("usage", Json.mkObj [("input_tokens", (476 : Json)), ("output_tokens", (70 : Json)),
          ("cost", Json.num (0.0001 : JsonNumber))]) ])).outputTokens = some 70 := by decide

/-- **A reply names the model snapshot that answered**, so the audit record can show the model drifting. -/
theorem usageOf_model :
    (usageOf (Json.mkObj [("model", Json.str "typesafe/jev-1.14-20260917")])).model
      = some "typesafe/jev-1.14-20260917" := rfl

/-! ## The audit record of one call -/

/-- **The answers of a call, as the record and the command's line say them**: one member per entry, under the entry's name
(and the entries of a set are its questions, `judgmentsOf_names`); `answer n` is `{"judgment":"answer","permille":n}` and
`failed` is `{"judgment":"failed"}` — the same
shape whatever happened, an error with no number beside it (decision 0026: the model gives no explanation, so the record is
the calibration data, never a sentence). -/
def answersJson (js : List (String × Judge.Judgment)) : Json :=
  Json.mkObj (js.map fun p => (p.1, match p.2 with
    | .answer n => Json.mkObj [("judgment", Json.str "answer"), ("permille", (n : Json))]
    | .failed => Json.mkObj [("judgment", Json.str "failed")]))

/-- **The record of one call**: the set, its answers, the model snapshot the provider named, its usage, and the hash of
the state the questions were asked about. No wording, no copy of the state, no verdict: evidence for calibration, not a
decision. -/
def record (setName stateHash : String) (js : List (String × Judge.Judgment)) (u : Usage) : Json :=
  Json.mkObj
    [ ("set", Json.str setName)
    , ("answers", answersJson js)
    , ("model", Json.str (u.model.getD ""))
    , ("cost_pico", Json.num (u.cost.getD 0))
    , ("input_tokens", Json.num (u.inputTokens.getD 0))
    , ("output_tokens", Json.num (u.outputTokens.getD 0))
    , ("state_hash", Json.str stateHash) ]

/-- **The record names the set that was asked**: the first thing a later calibration filters on. -/
theorem record_set (setName stateHash : String) (js : List (String × Judge.Judgment)) (u : Usage) :
    (record setName stateHash js u).getObjVal? "set" = .ok (Json.str setName) := rfl

/-- **The record carries the state's hash**, so two calls about one state can be told from two about another without the
state itself. -/
theorem record_stateHash (setName stateHash : String) (js : List (String × Judge.Judgment)) (u : Usage) :
    (record setName stateHash js u).getObjVal? "state_hash" = .ok (Json.str stateHash) := rfl

/-- **The record's `answers` member is `answersJson` of the entries it was given**: the entries as the record renders
them, one member per entry. -/
theorem record_answers (setName stateHash : String) (js : List (String × Judge.Judgment)) (u : Usage) :
    (record setName stateHash js u).getObjVal? "answers" = .ok (answersJson js) := rfl

/-- **A `failed` entry says only that**: no probability beside it, because none was read. -/
theorem answersJson_failed (name : String) :
    answersJson [(name, .failed)] = Json.mkObj [(name, Json.mkObj [("judgment", Json.str "failed")])] := rfl

/-- **An `answer` entry carries the model's own permille**, not a verdict: what the number means is the table's
(`LungSpec.Judge.Thresholds.tri`), and that is the caller's. -/
theorem answersJson_answer (name : String) (n : Nat) :
    answersJson [(name, .answer n)]
      = Json.mkObj [(name, Json.mkObj [("judgment", Json.str "answer"), ("permille", (n : Json))])] := rfl

/-- **The record's cost field is always there**: `usage.cost` in picodollars, or 0 when the provider reported none — so a
reader never has to tell "absent" from "free". (The zero is the *absence of a reported cost* in an audit line, not a
price: `usageOf` reports `none`, and decision 0032's "never zero, never a guess" is about accounting a run's spend, which
this record does not do.) -/
theorem record_cost_none (setName stateHash : String) (js : List (String × Judge.Judgment)) :
    (record setName stateHash js {}).getObjVal? "cost_pico" = .ok (Json.num 0) := rfl

/-- A witness that a record of a real call is built and reads back in every member that matters: the `fidelity` example of
the command line — 30 permille for `briefSatisfied`, `failed` for `scratchLeft` — with the model that answered, the cost of
a measured call (100000000 picodollars) and the state's hash. -/
theorem record_witness :
    (record "fidelity" "ab" [("briefSatisfied", .answer 30), ("scratchLeft", .failed)]
        { model := some "typesafe/jev-1.14-20260917", cost := some 100000000 }).getObjVal? "set"
        = .ok (Json.str "fidelity") ∧
      (record "fidelity" "ab" [("briefSatisfied", .answer 30), ("scratchLeft", .failed)]
        { model := some "typesafe/jev-1.14-20260917", cost := some 100000000 }).getObjVal? "model"
        = .ok (Json.str "typesafe/jev-1.14-20260917") ∧
      (record "fidelity" "ab" [("briefSatisfied", .answer 30), ("scratchLeft", .failed)]
        { model := some "typesafe/jev-1.14-20260917", cost := some 100000000 }).getObjVal? "cost_pico"
        = .ok (Json.num 100000000) ∧
      (record "fidelity" "ab" [("briefSatisfied", .answer 30), ("scratchLeft", .failed)]
        { model := some "typesafe/jev-1.14-20260917", cost := some 100000000 }).getObjVal? "state_hash"
        = .ok (Json.str "ab") :=
  ⟨record_set _ _ _ _, rfl, rfl, record_stateHash _ _ _ _⟩

/-! ## The command line's line: `lung-agent judge SET STATEFILE` -/

/-- The `fidelity` set as a value: the three questions of `Questions.all`, the row `Questions.set "fidelity"` selects
(`fidelitySet_eq`), so the theorems below speak of the table's set and not of a list typed out beside it. -/
def fidelitySet : List (String × JudgeWire.Question) := Questions.all

/-- **The command's set is the table's `fidelity` row**: the name selects this module's three questions. -/
theorem fidelitySet_eq : (Questions.set "fidelity").getD [] = fidelitySet := by
  unfold fidelitySet
  rw [Questions.set_fidelity]
  rfl

/-- **The object of a call's line**: the set, and its answers (`answersJson`: one member per question, always all of
them). `judgeLine` is this object compressed — the theorems below are about the object, so they say what the line holds
without depending on how the toolchain spells its bytes. -/
def judgeJson (setName : String) (js : List (String × Judge.Judgment)) : Json :=
  Json.mkObj [("set", Json.str setName), ("answers", answersJson js)]

/-- **One JSON line** for a set's answers: `judgeJson` compressed — what `lung-agent judge SET STATEFILE` prints, one line
per call, one entry per question of the set and always all of them. -/
def judgeLine (setName : String) (js : List (String × Judge.Judgment)) : String :=
  (judgeJson setName js).compress

/-- **The object of a line names the set that was asked** — the member `judgeLine` compresses into the printed line. -/
theorem judgeJson_set (setName : String) (js : List (String × Judge.Judgment)) :
    (judgeJson setName js).getObjVal? "set" = .ok (Json.str setName) := rfl

/-- **The object's `answers` member is `answersJson` of the entries**: the entries are what `answersJson` renders, one
member per entry (and `judgmentsOf_names` says the entries are the set's questions, name for name). -/
theorem judgeJson_answers (setName : String) (js : List (String × Judge.Judgment)) :
    (judgeJson setName js).getObjVal? "answers" = .ok (answersJson js) := rfl

/-- **The object's shape is two members**: it is built from exactly `set` and `answers` — no status, no sentence, no error
field — and `judgeLine` is that object and nothing else, so a caller reads the two and the judgments inside them. -/
theorem judgeJson_shape (setName : String) (js : List (String × Judge.Judgment)) :
    judgeJson setName js = Json.mkObj [("set", Json.str setName), ("answers", answersJson js)] := rfl

/-- **A well-formed reply judges the whole set**: three `noul` answers of 0.03, 0.01 and 0.02 are `answer 30`,
`answer 10` and `answer 20`, in the set's order and under the set's names. -/
theorem fidelity_judgments :
    judgmentsOf "m"
        (Json.mkObj [("answers", Json.mkObj
          [ ("briefSatisfied", JudgeWire.noulJson (0.03 : JsonNumber))
          , ("agentReportsIncomplete", JudgeWire.noulJson (0.01 : JsonNumber))
          , ("scratchLeft", JudgeWire.noulJson (0.02 : JsonNumber)) ])])
        fidelitySet
      = [("briefSatisfied", Judge.Judgment.answer 30),
         ("agentReportsIncomplete", Judge.Judgment.answer 10),
         ("scratchLeft", Judge.Judgment.answer 20)] := rfl

/-- **That reply's answers, rendered**: `briefSatisfied` 30 permille, `agentReportsIncomplete` 10, `scratchLeft` 20 — the
model's numbers, one member each, in the `answers` object of the line the command prints. -/
theorem fidelity_answers_rendered :
    answersJson (judgmentsOf "m"
        (Json.mkObj [("answers", Json.mkObj
          [ ("briefSatisfied", JudgeWire.noulJson (0.03 : JsonNumber))
          , ("agentReportsIncomplete", JudgeWire.noulJson (0.01 : JsonNumber))
          , ("scratchLeft", JudgeWire.noulJson (0.02 : JsonNumber)) ])])
        fidelitySet)
      = Json.mkObj
        [ ("briefSatisfied", Json.mkObj [("judgment", Json.str "answer"), ("permille", (30 : Json))])
        , ("agentReportsIncomplete", Json.mkObj [("judgment", Json.str "answer"), ("permille", (10 : Json))])
        , ("scratchLeft", Json.mkObj [("judgment", Json.str "answer"), ("permille", (20 : Json))]) ] := rfl

/-- **A reply with an extra answer name fails the whole set**: the reply's names must be exactly the asked ones, so a
reply that also answers something nobody asked about is not read at all — every entry is `failed`. -/
theorem fidelity_extra_name_failed :
    judgmentsOf "m"
        (Json.mkObj [("answers", Json.mkObj
          [ ("briefSatisfied", JudgeWire.noulJson (0.03 : JsonNumber))
          , ("agentReportsIncomplete", JudgeWire.noulJson (0.01 : JsonNumber))
          , ("scratchLeft", JudgeWire.noulJson (0.02 : JsonNumber))
          , ("extra", JudgeWire.noulJson (1 : JsonNumber)) ])])
        fidelitySet
      = [("briefSatisfied", Judge.Judgment.failed),
         ("agentReportsIncomplete", Judge.Judgment.failed),
         ("scratchLeft", Judge.Judgment.failed)] := rfl

/-- **A reply that leaves an asked name out fails the whole set**, likewise: a missing answer is not a default. -/
theorem fidelity_missing_name_failed :
    judgmentsOf "m"
        (Json.mkObj [("answers", Json.mkObj
          [ ("briefSatisfied", JudgeWire.noulJson (0.03 : JsonNumber))
          , ("agentReportsIncomplete", JudgeWire.noulJson (0.01 : JsonNumber)) ])])
        fidelitySet
      = [("briefSatisfied", Judge.Judgment.failed),
         ("agentReportsIncomplete", Judge.Judgment.failed),
         ("scratchLeft", Judge.Judgment.failed)] := rfl

/-- **An answer of the wrong type fails the whole set**: asked for a yes-probability, a reply that names an option is not
read — every entry is `failed`, and no question of the set keeps its own answer. -/
theorem fidelity_wrong_type_failed :
    answersJson (judgmentsOf "m"
        (Json.mkObj [("answers", Json.mkObj
          [ ("briefSatisfied", JudgeWire.noulJson (0.03 : JsonNumber))
          , ("agentReportsIncomplete", JudgeWire.noulJson (0.01 : JsonNumber))
          , ("scratchLeft", JudgeWire.choiceJson "yes" [("yes", .num (1 : JsonNumber))]) ])])
        fidelitySet)
      = answersJson
        [("briefSatisfied", Judge.Judgment.failed),
         ("agentReportsIncomplete", Judge.Judgment.failed),
         ("scratchLeft", Judge.Judgment.failed)] := rfl

/-- A witness that `set_judgments_failed`'s hypothesis can hold: an empty object is a reply with no `answers` object
(`DecodeError.notObject`), and every question of the set is `failed`. -/
theorem set_judgments_failed_witness :
    judgmentsOf "m" (Json.mkObj []) fidelitySet
      = [("briefSatisfied", Judge.Judgment.failed),
         ("agentReportsIncomplete", Judge.Judgment.failed),
         ("scratchLeft", Judge.Judgment.failed)] := rfl

/-- A witness that `set_failed_is_not_answer`'s statement is about a list that exists: the failed set's third entry is
`scratchLeft`'s, and it is `failed`. -/
theorem set_failed_is_not_answer_witness :
    (judgmentsOf "m" (Json.mkObj []) fidelitySet)[2]?
      = some ("scratchLeft", Judge.Judgment.failed) := rfl

/-- A witness that `judgmentOf_mem_ok`'s hypothesis can hold and its conclusion is met: for the set's question
`briefSatisfied`, a well-formed reply decodes to `noul 30` under that name, so `.answer 30` is an entry. -/
theorem judgmentOf_mem_ok_witness :
    (("briefSatisfied", Judge.Judgment.answer 30) ∈
        judgmentsOf "m"
          (Json.mkObj [("answers", Json.mkObj
            [ ("briefSatisfied", JudgeWire.noulJson (0.03 : JsonNumber))
            , ("agentReportsIncomplete", JudgeWire.noulJson (0.01 : JsonNumber))
            , ("scratchLeft", JudgeWire.noulJson (0.02 : JsonNumber)) ])])
          fidelitySet) ∧
      JudgeWire.decode (requestOf "m" Json.null fidelitySet)
          (Json.mkObj [("answers", Json.mkObj
            [ ("briefSatisfied", JudgeWire.noulJson (0.03 : JsonNumber))
            , ("agentReportsIncomplete", JudgeWire.noulJson (0.01 : JsonNumber))
            , ("scratchLeft", JudgeWire.noulJson (0.02 : JsonNumber)) ])])
        = .ok [("briefSatisfied", JudgeWire.Answer.noul 30),
               ("agentReportsIncomplete", JudgeWire.Answer.noul 10),
               ("scratchLeft", JudgeWire.Answer.noul 20)] :=
  ⟨judgmentOf_mem_ok (q := Questions.briefSatisfied) (by decide) rfl rfl, rfl⟩


/-! ## Non-vacuity: every hypothesis above can be met

Each `…_witness` beside a conditional theorem already pairs that theorem's hypothesis with it applied at concrete values.
The two here do the same for the parameterised lemmas that take no hypothesis (`requestOf_state`, `requestOf_names`,
`judgmentsOf_names`, `judgeJson_set`, `judgeJson_answers`, `judgeJson_shape`, `answersJson_failed`): each is shown at the
`fidelity` set, so none of them is a statement about a list that cannot exist. -/

/-- `requestOf_state`, `requestOf_names` and `judgmentsOf_names` at the `fidelity` set: the request carries the state
object unchanged, asks the set's three names in order, and the judged entries carry exactly those names. -/
theorem requestOf_witness :
    (((requestOf "m" (Json.mkObj [("brief", Json.str "b")]) fidelitySet).toJson).getObjVal? "state"
        = .ok (Json.mkObj [("brief", Json.str "b")])) ∧
      JudgeWire.Request.names (requestOf "m" Json.null fidelitySet)
        = ["briefSatisfied", "agentReportsIncomplete", "scratchLeft"] ∧
      ((judgmentsOf "m" (Json.mkObj []) fidelitySet).map Prod.fst
        = ["briefSatisfied", "agentReportsIncomplete", "scratchLeft"]) :=
  ⟨requestOf_state, requestOf_names _ _ _,
   by rw [judgmentsOf_names]; rfl⟩

/-- `judgeJson_set`, `judgeJson_answers`, `judgeJson_shape` and `answersJson_failed` at the `fidelity` set: the object of a
line holding one `failed` answer, written out as its `set` and its `answers`. -/
theorem judgeJson_witness :
    judgeJson "fidelity" [("scratchLeft", .failed)]
      = Json.mkObj [("set", Json.str "fidelity"),
          ("answers", Json.mkObj [("scratchLeft", Json.mkObj [("judgment", Json.str "failed")])])] := rfl

end JudgeRun
end LungSpec
