import LeanJson.Compat
import VbmOrchestrator
import LungSpec.Judge
import LungSpec.JudgeRun
import LungSpec.JudgeShadow
import LungSpec.JudgeSteps
import LungSpec.OrchJudge
import LungSpec.JsonBridge
import LungSpec.JsonRead
/-! # JudgeRound: what a judged round WOULD decide, and the one typed record it leaves

**The cause this module names (found by reading the code; no `judgments.jsonl` was on the box that wrote it).** `LungSpec.OrchJudge.answerOf` turns the progress judgment into `VbmOrchestrator.JudgeAnswer`, which has three words: `progressing`,
`stuck`, `unavailable`. Two different things are both `unavailable`: a call that did not answer (`failed`: no key, a zero bound, a transport error, a reply that does not decode) and an answer that DID arrive but falls in the band between the two
thresholds (`Judge.Tri.unsettled`: more than `lo` and less than `hi`, 0.3 and 0.7 by default). The shadow's `abstain` (`JudgeShadow.Verdict`) is the same band on the `converging` answer, whose measured sample is 0.33. So a record that shows the decision model's
probabilities present, `"judge":"unavailable"` and `"would_decide":"abstain"` is not an outage: it is a probability in the band, which the machine reads as `stuck` (`VbmOrchestrator.onJudged`) and the record could not tell from an outage.
`Reading` keeps the two apart (`answer_unavailable_iff`): `unsettled p` carries the probability, `unreached` carries nothing.

* **The reading** (`readingOf`): the table of `Judge` with its band kept: `progressing p`, `stuck p`, `unsettled p`, `unreached`. Its `answer` IS `OrchJudge.answerOf`'s (`answerOf_eq_reading`), its `decision` is binary and FAILS CLOSED:
  only a confident high answer is `progressing` (`decision_progressing_iff`), a band answer and a failed call are `stuck`.
* **The thresholds are data** (`thresholdsOfProfile`): the host profile's `judge_thresholds` (`lo_permille`, `hi_permille`); absent is the captain's default (`Judge.Thresholds.default`, decision 0026); present and not a band (`lo < hi ≤ 1000`) is `none`, and
  `none` reads every judgment as `unreached`, so a misconfigured profile never lets a task go on (`readingOfSetting_none`).
* **The round record** (`roundJson`): one `{"round": {...}}` line per judged round: the task, the round, the feedback's kind, the spend (picodollars), the Judge's probability, its reading and what it would decide, the decision model's whole answer
  (`JudgeShadow.shadowJson`) with its reading and decision when it was asked, and the event the machine was given. **The record decides nothing**; the machine's event is `JudgeShadow.decisionOf`, unchanged.
* **The end record** (`endJson`): `{"end": {...}}`, the task's final outcome, written once at the end by the entry point, so `LungSpec.JudgeReport` can join a round to what happened.

Pure: no I/O, no clock, no float, no regex, no word list. -/
namespace LungSpec
namespace JudgeRound
open LeanJson.Compat

/-- **A judgment read with its band kept.** -/
inductive Reading where
  | progressing (p : Nat)
  | stuck (p : Nat)
  | unsettled (p : Nat)
  | unreached
  deriving DecidableEq, Repr

/-- **The table of `Judge`, band kept**: an answer is its band's row, a failed call is `unreached`. -/
def readingOf (t : Judge.Thresholds) : Judge.Judgment → Reading
  | .answer p => match t.tri p with
    | .yes => .progressing p
    | .no => .stuck p
    | .unsettled => .unsettled p
  | .failed => .unreached

/-- The machine's three words: the band and the failure are both `unavailable`. -/
def Reading.answer : Reading → VbmOrchestrator.JudgeAnswer
  | .progressing _ => .progressing
  | .stuck _ => .stuck
  | .unsettled _ => .unavailable
  | .unreached => .unavailable

/-- The word for a reading, in the record. -/
def Reading.name : Reading → String
  | .progressing _ => "progressing" | .stuck _ => "stuck" | .unsettled _ => "unsettled" | .unreached => "unreached"

/-- The probability a reading carries, if it carries one. -/
def Reading.prob : Reading → Option Nat
  | .progressing p | .stuck p | .unsettled p => some p
  | .unreached => none

/-- **The binary decision a reading WOULD take.** -/
inductive Decision where
  | progressing
  | stuck
  deriving DecidableEq, Repr

/-- The word for a decision. -/
def Decision.name : Decision → String
  | .progressing => "progressing" | .stuck => "stuck"

/-- The decision a word stands for; `none` for a word that names none. -/
def Decision.ofName? (s : String) : Option Decision :=
  if s = "progressing" then some .progressing else if s = "stuck" then some .stuck else none

theorem Decision.ofName_name (d : Decision) : Decision.ofName? d.name = some d := by cases d <;> simp [Decision.ofName?, Decision.name]

/-- **FAIL CLOSED**: only a confident high answer is `progressing`; the band and a failed call are `stuck`. -/
def Reading.decision : Reading → Decision
  | .progressing _ => .progressing
  | _ => .stuck

/-- A reading under a setting that may be missing (`thresholdsOfProfile`): no thresholds reads nothing. -/
def readingOfSetting (t : Option Judge.Thresholds) (j : Judge.Judgment) : Reading :=
  match t with
  | some t => readingOf t j
  | none => .unreached

/-- **The reading's answer IS the orchestrator table's**: `OrchJudge.answerOf` is the reading of the `progress` judgment, as the machine's word. -/
theorem answerOf_eq_reading (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) :
    OrchJudge.answerOf t js = (readingOf t (OrchJudge.judgmentOf js OrchJudge.progress.key)).answer := by
  rw [OrchJudge.answerOf_eq_row]
  cases hj : OrchJudge.judgmentOf js OrchJudge.progress.key with
  | failed => rfl
  | answer p =>
    show OrchJudge.row (t.tri p) = _
    cases ht : t.tri p <;> simp [readingOf, ht, Reading.answer, OrchJudge.row]

/-- **THE CAUSE, as a theorem**: `unavailable` is two cases, a call that did not answer and an answer in the band; a reading with a probability that is not in the band is never `unavailable`. -/
theorem answer_unavailable_iff (r : Reading) :
    r.answer = .unavailable ↔ r = .unreached ∨ ∃ p, r = .unsettled p := by
  cases r with
  | progressing p => simp [Reading.answer]
  | stuck p => simp [Reading.answer]
  | unsettled p => simp [Reading.answer]
  | unreached => simp [Reading.answer]

/-- **A failed call is `unreached` and decides `stuck`.** -/
theorem failed_unreached (t : Judge.Thresholds) : readingOf t .failed = .unreached ∧ (readingOf t .failed).decision = .stuck := ⟨rfl, rfl⟩

/-- **No thresholds, nothing is read**: every judgment is `unreached` and decides `stuck`. -/
theorem readingOfSetting_none (j : Judge.Judgment) : readingOfSetting none j = .unreached ∧ (readingOfSetting none j).decision = .stuck := ⟨rfl, rfl⟩

/-- **`progressing` only from a confident high answer**: the decision is `progressing` exactly when the reading is. -/
theorem decision_progressing_iff (r : Reading) : r.decision = .progressing ↔ ∃ p, r = .progressing p := by
  cases r <;> simp [Reading.decision]

/-- **Which answer is `progressing`**: the band `yes`. -/
theorem decision_answer_iff (t : Judge.Thresholds) (p : Nat) :
    (readingOf t (.answer p)).decision = .progressing ↔ t.tri p = .yes := by
  cases ht : t.tri p <;> simp [readingOf, ht, Reading.decision]

/-- **An answer in the band keeps its probability**: it is `unsettled p`, never `unreached`. -/
theorem band_is_unsettled (t : Judge.Thresholds) {p : Nat} (h : t.tri p = .unsettled) : readingOf t (.answer p) = .unsettled p := by
  simp [readingOf, h]

/-- **The reading carries the probability it was given** (or none, for a failure). -/
theorem prob_readingOf (t : Judge.Thresholds) (j : Judge.Judgment) :
    (readingOf t j).prob = (match j with | .answer p => some p | .failed => none) := by
  cases j with
  | failed => rfl
  | answer p => cases ht : t.tri p <;> simp [readingOf, ht, Reading.prob]

/-! ## The thresholds are the profile's -/

/-- **The host profile's thresholds**: `judge_thresholds` with `lo_permille` and `hi_permille`; absent is the captain's default; present and not a band (or not two whole numbers) is `none`. -/
def thresholdsOfProfile (prof : Option Json) : Option Judge.Thresholds :=
  match prof.bind (fun p => (p.getObjVal? "judge_thresholds").toOption) with
  | none => some Judge.Thresholds.default
  | some j =>
    match (j.getObjVal? "lo_permille").toOption.bind (·.getNat?.toOption),
          (j.getObjVal? "hi_permille").toOption.bind (·.getNat?.toOption) with
    | some lo, some hi => if lo < hi ∧ hi ≤ 1000 then some ⟨lo, hi⟩ else none
    | _, _ => none

/-- **No profile, the default.** -/
theorem thresholdsOfProfile_none : thresholdsOfProfile none = some Judge.Thresholds.default := rfl

/-- **What is accepted is a band**: whatever `thresholdsOfProfile` returns is well formed. -/
theorem thresholdsOfProfile_wellFormed {prof : Option Json} {t : Judge.Thresholds} (h : thresholdsOfProfile prof = some t) : t.WellFormed := by
  unfold thresholdsOfProfile at h
  split at h
  · cases h; exact Judge.Thresholds.default_wellFormed
  · split at h
    · rename_i lo hi _ _
      split at h
      · rename_i hc
        cases h
        exact hc
      · simp at h
    · simp at h

/-- The thresholds as the decision model's millionths: the same band, a thousand times finer. -/
def scaled (t : Judge.Thresholds) : Judge.Thresholds := ⟨t.lo * 1000, t.hi * 1000⟩

/-- **The decision model's reading**: its `converging` answer (millionths) against the same band; a refused answer is `unreached`. -/
def shadowReading (t : Option Judge.Thresholds) : JudgeShadow.Decoded → Reading
  | .ok a => readingOfSetting (t.map scaled) (.answer a.converging)
  | .refused _ => .unreached

/-- **A refused answer is `unreached` and would decide `stuck`**, whatever the thresholds. -/
theorem shadowReading_refused (t : Option Judge.Thresholds) (r : JudgeShadow.Refusal) :
    shadowReading t (.refused r) = .unreached ∧ (shadowReading t (.refused r)).decision = .stuck := ⟨rfl, rfl⟩

/-! ## The records -/

/-- What the round knew when the Judge was asked. -/
structure Facts where
  task : String
  round : Nat
  kind : VbmWork.Kind
  spent : Nat
  stateHash : String

/-- A number or `null`. -/
def optNat : Option Nat → Json
  | some n => (n : Json)
  | none => Json.null

/-- The Judge's part of the round record: its probability (permille), its reading, what it would decide and the event the machine was given. -/
def judgeJson (t : Option Judge.Thresholds) (j : Judge.Judgment) (event : VbmOrchestrator.JudgeAnswer) : Json :=
  let r := readingOfSetting t j
  Json.mkObj [("permille", optNat r.prob), ("reading", Json.str r.name), ("would_decide", Json.str r.decision.name), ("event", Json.str (JudgeShadow.judgeName event))]

/-- The decision model's part: `null` when it was not asked; else its whole answer (`JudgeShadow.shadowJson`), its reading and what it would decide. -/
def modelJson (t : Option Judge.Thresholds) (judge : VbmOrchestrator.JudgeAnswer) (stateHash : String) : Option (String × JudgeShadow.Decoded) → Json
  | none => Json.null
  | some (asked, d) =>
    let r := shadowReading t d
    Json.mkObj [("answers", JudgeShadow.shadowJson asked 0 judge (some stateHash) JudgeShadow.Thresholds.default d), ("reading", Json.str r.name), ("would_decide", Json.str r.decision.name)]

/-- The thresholds the record says were read. -/
def thresholdsJson : Option Judge.Thresholds → Json
  | some t => Json.mkObj [("lo_permille", (t.lo : Json)), ("hi_permille", (t.hi : Json))]
  | none => Json.null

/-- **The decision model's answer, or `noReply` when it was not asked**: what `decisionOf` is handed (it ignores it). -/
def decodedOf (m : Option (String × JudgeShadow.Decoded)) : JudgeShadow.Decoded := (m.map (·.2)).getD JudgeShadow.noReply

/-- **The round record's body**: one per judged round. -/
def roundBody (f : Facts) (t : Option Judge.Thresholds) (j : Judge.Judgment) (model : Option (String × JudgeShadow.Decoded)) (event : VbmOrchestrator.JudgeAnswer) : Json :=
  Json.mkObj
    [ ("task", Json.str f.task), ("round", (f.round : Json)), ("feedback_kind", Json.str f.kind.name), ("spent_pico", (f.spent : Json))
    , ("state_hash", Json.str f.stateHash), ("thresholds", thresholdsJson t), ("judge", judgeJson t j event)
    , ("decision_model", modelJson t event f.stateHash model) ]

/-- **The round record**: `{"round": {...}}`, one JSON line. -/
def roundJson (f : Facts) (t : Option Judge.Thresholds) (j : Judge.Judgment) (model : Option (String × JudgeShadow.Decoded)) (event : VbmOrchestrator.JudgeAnswer) : Json :=
  Json.mkObj [("round", roundBody f t j model event)]

/-- The keys of a round record's body. -/
def roundKeys : List String := ["task", "round", "feedback_kind", "spent_pico", "state_hash", "thresholds", "judge", "decision_model"]

/-- **The record carries the round's facts**: the feedback's kind and the spend, as the machine had them. -/
theorem roundBody_facts (f : Facts) (t : Option Judge.Thresholds) (j : Judge.Judgment) (m : Option (String × JudgeShadow.Decoded)) (e : VbmOrchestrator.JudgeAnswer) :
    (roundBody f t j m e).getObjVal? "feedback_kind" = .ok (Json.str f.kind.name) ∧ (roundBody f t j m e).getObjVal? "spent_pico" = .ok (f.spent : Json) ∧
      (roundBody f t j m e).getObjVal? "task" = .ok (Json.str f.task) ∧ (roundBody f t j m e).getObjVal? "judge" = .ok (judgeJson t j e) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  exact Records.mkObj_get _ roundKeys rfl (by decide) (by simp)

/-- **The record carries what the Judge would decide**, next to the event the machine was given. -/
theorem judgeJson_fields (t : Option Judge.Thresholds) (j : Judge.Judgment) (e : VbmOrchestrator.JudgeAnswer) :
    (judgeJson t j e).getObjVal? "would_decide" = .ok (Json.str (readingOfSetting t j).decision.name) ∧
      (judgeJson t j e).getObjVal? "event" = .ok (Json.str (JudgeShadow.judgeName e)) ∧
      (judgeJson t j e).getObjVal? "reading" = .ok (Json.str (readingOfSetting t j).name) := by
  refine ⟨?_, ?_, ?_⟩ <;>
  exact Records.mkObj_get _ ["permille", "reading", "would_decide", "event"] rfl (by decide) (by simp)

/-- **Everything one judged round appends to the trail, in order**: the Judge's own record (`JudgeRun.record`), the decision model's record when it was asked (`JudgeShadow.recordOf`, joined by the state hash) and the round record. A list built here so
the port only appends it. -/
def trailOf (f : Facts) (t : Option Judge.Thresholds) (js : List (String × Judge.Judgment)) (u : JudgeRun.Usage) (model : Option (String × JudgeShadow.Decoded)) (event : VbmOrchestrator.JudgeAnswer) : List Json :=
  let judge := JudgeSteps.answerOfJudgments js
  [JsonBridge.ofLean (JudgeRun.record "orchestrator" (some f.stateHash) js u)]
    ++ (model.map fun m => JudgeShadow.recordOf m.1 f.round judge (some f.stateHash) JudgeShadow.Thresholds.default m.2).toList
    ++ [roundJson f t (OrchJudge.judgmentOf js OrchJudge.progress.key) model event]

/-- **The round record is the last of the trail, and the Judge's own record the first**: the shadow's, when there is one, is between. -/
theorem trailOf_shape (f : Facts) (t : Option Judge.Thresholds) (js : List (String × Judge.Judgment)) (u : JudgeRun.Usage) (model : Option (String × JudgeShadow.Decoded)) (e : VbmOrchestrator.JudgeAnswer) :
    (trailOf f t js u model e).head? = some (JsonBridge.ofLean (JudgeRun.record "orchestrator" (some f.stateHash) js u)) ∧
      (trailOf f t js u model e).getLast? = some (roundJson f t (OrchJudge.judgmentOf js OrchJudge.progress.key) model e) ∧
      (trailOf f t js u model e).length = 2 + model.isSome.toNat := by
  cases model <;> simp [trailOf, Bool.toNat]

/-- **The end record's body**: the task's final outcome as the entry point reports it. -/
def endBody (task : String) (o : VbmWork.Outcome) (landed : Option String) (rounds spent : Nat) : Json :=
  Json.mkObj
    [ ("task", Json.str task), ("outcome", Json.str o.tag.name)
    , ("kind", match o with | .blocked k _ _ => Json.str k.name | _ => Json.null)
    , ("landed", match landed with | some s => Json.str s | none => Json.null)
    , ("rounds", (rounds : Json)), ("spent_pico", (spent : Json)) ]

/-- **The end record**: `{"end": {...}}`, one JSON line. -/
def endJson (task : String) (o : VbmWork.Outcome) (landed : Option String) (rounds spent : Nat) : Json :=
  Json.mkObj [("end", endBody task o landed rounds spent)]

/-- **The end record names the task and the outcome's tag.** -/
theorem endBody_fields (task : String) (o : VbmWork.Outcome) (l : Option String) (r s : Nat) :
    (endBody task o l r s).getObjVal? "task" = .ok (Json.str task) ∧ (endBody task o l r s).getObjVal? "outcome" = .ok (Json.str o.tag.name) := by
  refine ⟨?_, ?_⟩ <;>
  exact Records.mkObj_get _ ["task", "outcome", "kind", "landed", "rounds", "spent_pico"] rfl (by decide) (by simp)

/-! ## Non-vacuity -/

-- the cause: 0.33 (in millionths 330000; in permille 330) is an ANSWER in the band, read `unsettled`, and the machine's word for it is `unavailable`
example : readingOf Judge.Thresholds.default (.answer 330) = .unsettled 330 := by decide
example : (readingOf Judge.Thresholds.default (.answer 330)).answer = .unavailable := by decide
example : (readingOf Judge.Thresholds.default (.answer 330)).decision = .stuck := by decide
-- a failed call has the same machine word and no probability
example : (readingOf Judge.Thresholds.default .failed).answer = .unavailable ∧ (readingOf Judge.Thresholds.default .failed).prob = none := ⟨rfl, rfl⟩
example : readingOf Judge.Thresholds.default (.answer 330) ≠ readingOf Judge.Thresholds.default .failed := by decide
-- the three confident rows
example : readingOf Judge.Thresholds.default (.answer 900) = .progressing 900 ∧ (readingOf Judge.Thresholds.default (.answer 900)).decision = .progressing := by decide
example : readingOf Judge.Thresholds.default (.answer 50) = .stuck 50 := by decide
example : OrchJudge.answerOf Judge.Thresholds.default [(OrchJudge.progress.key, .answer 330)] = (readingOf Judge.Thresholds.default (.answer 330)).answer := by
  rw [answerOf_eq_reading]; rfl
example : ∃ p, (readingOf Judge.Thresholds.default (.answer 900)).decision = .progressing ∧ readingOf Judge.Thresholds.default (.answer 900) = .progressing p :=
  ⟨900, by decide, by decide⟩
example : Judge.Thresholds.default.tri 330 = .unsettled ∧ readingOf Judge.Thresholds.default (.answer 330) = .unsettled 330 :=
  ⟨by decide, band_is_unsettled _ (by decide)⟩
-- the profile's thresholds: set and used, absent is the default, a non-band is refused
example : thresholdsOfProfile (some (Json.mkObj [("judge_thresholds", Json.mkObj [("lo_permille", (200 : Nat)), ("hi_permille", (800 : Nat))])])) = some ⟨200, 800⟩ := by decide +kernel
example : thresholdsOfProfile (some (Json.mkObj [("judge_thresholds", Json.mkObj [("lo_permille", (800 : Nat)), ("hi_permille", (200 : Nat))])])) = none := by decide +kernel
example : thresholdsOfProfile (some (Json.mkObj [])) = some Judge.Thresholds.default := by decide +kernel
example : (thresholdsOfProfile (some (Json.mkObj [("judge_thresholds", Json.mkObj [("lo_permille", (200 : Nat)), ("hi_permille", (800 : Nat))])]))).isSome ∧
    readingOf ⟨200, 800⟩ (.answer 330) = .unsettled 330 := ⟨by decide +kernel, by decide⟩
example : readingOf ⟨400, 800⟩ (.answer 330) = .stuck 330 := by decide
-- the decision model: 0.33 converging is in the band, a refused answer is unreached
example : (shadowReading (some Judge.Thresholds.default) (.ok JudgeShadow.sampleAnswer)) = .unsettled 330000 := by decide +kernel
example : (shadowReading (some Judge.Thresholds.default) (.ok { JudgeShadow.sampleAnswer with converging := 900000 })).decision = .progressing := by decide +kernel
example : (shadowReading none (.ok JudgeShadow.sampleAnswer)) = .unreached := rfl
-- the records
def sampleFacts : Facts := ⟨"t1", 2, .checksFailed, 4495500000, "h"⟩
example : (trailOf sampleFacts none [(OrchJudge.progress.key, .answer 330)] {} none .unavailable).length = 2 := by decide +kernel
example : (trailOf sampleFacts none [(OrchJudge.progress.key, .answer 330)] {} (some ("m", .ok JudgeShadow.sampleAnswer)) .unavailable).length = 3 := by decide +kernel
example : (trailOf sampleFacts none [(OrchJudge.progress.key, .answer 330)] {} none .unavailable).head? = some (JsonBridge.ofLean (JudgeRun.record "orchestrator" (some "h") [(OrchJudge.progress.key, .answer 330)] {})) :=
  (trailOf_shape _ _ _ _ _ _).1
example : (roundBody sampleFacts (some Judge.Thresholds.default) (.answer 330) none .unavailable).getObjVal? "feedback_kind" = .ok (Json.str "checksFailed") :=
  (roundBody_facts _ _ _ _ _).1
example : (roundBody sampleFacts (some Judge.Thresholds.default) (.answer 330) (some ("m", .ok JudgeShadow.sampleAnswer)) .unavailable).getObjVal? "spent_pico" = .ok ((4495500000 : Nat) : Json) :=
  (roundBody_facts _ _ _ _ _).2.1
example : (judgeJson (some Judge.Thresholds.default) (.answer 330) .unavailable).getObjVal? "would_decide" = .ok (Json.str "stuck") := by
  have := (judgeJson_fields (some Judge.Thresholds.default) (.answer 330) .unavailable).1
  simpa [readingOfSetting, readingOf, Judge.Thresholds.tri, Judge.Thresholds.default, Reading.decision, Decision.name] using this
example : (endBody "t1" (.blocked .checksFailed "r" []) none 3 9).getObjVal? "outcome" = .ok (Json.str "blocked") :=
  (endBody_fields _ _ _ _ _).2

end JudgeRound
end LungSpec
