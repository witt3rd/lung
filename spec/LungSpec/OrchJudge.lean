import LungSpec.SpendQuestions
import LungSpec.JudgeRun
import LungSpec.JudgeWire
import LungSpec.Money
import LungSpec.JsonRead
import LeanJson.Compat
import VbmOrchestrator
/-! # OrchJudge: the orchestrator's progress question, and its truth table

The orchestrator is the vendored **vbm-orchestrator** (`vendor/vbm-orchestrator`, decision 0001 there): after a round of
the worker fails validation or review it does **not** count rounds — there is no cap on them — it asks the decision
model one thing, whether the rounds so far are **converging on what the task asks**, and it continues only on
`progressing` (`VbmOrchestrator.JudgeAnswer`): `stuck` and `unavailable` both close the task, so a judge that could not
be reached fails closed (decision 0026).

This module is the spec side of that question, and it is **two things**:

* **(a) the question set, as data** (`progress`, `questions`, `stateKeys`), declared the way `LungSpec.SpendQuestions`
  declares a checkpoint's: one question, `progress`, worded for a repair loop, and the four keys its state carries —
  `task`, `failure`, `round`, `spent`, each of which `SpendQuestions` already names, so the two question sets read the
  same task and the same dollars and neither invents a word. Nothing here builds JSON, opens a socket or names a
  provider.
* **(b) the truth table** (`answerOf`): the judgments of that set in, one `VbmOrchestrator.JudgeAnswer` out. A
  **confident high** answer to `progress` is `progressing`; a **confident low** one is `stuck`; **everything else** — a
  failed judgment, an empty list of judgments, a name the list does not carry, an answer in the band between the two
  ends — is `unavailable`, which the machine reads as `stuck`. The notion of "confident" is `LungSpec.Judge`'s own
  (`Thresholds.tri`: `yes` above `hi`, `no` at or below `lo`), which `LungSpec.Spend.resolve` already uses: this module
  names no threshold and no number of its own (`answerOf_eq_judge` shows the table is that one, applied once).

**The theorems.** `answerOf_nil` / `answerOf_failed` / `answerOf_failed_entry` (fail closed: an empty list of
judgments, and a `progress` judgment that is `failed`, are `unavailable`); `progressing_confident_high` and
`stuck_confident_low` (each of the two answers needs its own band, and no other band, no failure and no absent question
produces it); `stuck_is_low` and `progressing_is_high` (the same two facts in `lo`/`hi`: `stuck` means `p ≤ lo` under
well-formed thresholds, `progressing` means `hi ≤ p`); `unavailable_iff` (every other case is `unavailable`, and
`answerOf_cases` says the three are all of it); `answerOf_progress_alone` (the answer is a function of the `progress`
judgment alone — a name the list carries later changes nothing); and `answerOf_unavailable` (what an interpreter reads
for a reply that did not decode, from `JudgeRun.judgmentsOf` to the machine). Each has its non-vacuity witness at the
end (`## Non-vacuity`), where each of the three answers is produced.

**What is not proved here.** That the model's probabilities are calibrated (that is `LungSpec.Judge`'s thresholds and
the captain's calibration data), that a host reaches the endpoint at all (`docs/trust-boundary.md`), and that a caller
sends `answerOf` the entries of this very set rather than another list.

Pure: no I/O, no clock, no float, no numeric limit, no
regex, no word list; nothing here reads text. -/
namespace LungSpec
namespace OrchJudge

/-! ## (a) The question set, as data -/

/-- **The one question a repair loop asks**: the same shape `LungSpec.SpendQuestions.Question` has (the key a reply is
filed under, the typed kind, the statement), so the request builder reads this set the way it reads that one. -/
structure Question where
  /-- The key the answer is filed under in the typed reply: `progress`. -/
  key : String
  /-- The typed question kind: `noul`, a calibrated probability that `asks` is true (decision 0026). -/
  kind : String
  /-- The statement the model is asked to judge, as one concrete sentence. -/
  asks : String
  deriving DecidableEq, Repr

/-- **The progress question**, worded for a repair loop rather than for a long-running agent: *given the task, the
failure the last round was given and how much has been spent, are the rounds so far converging on what the task asks?*
`VbmOrchestrator.JudgeAnswer` is what this question answers, and the machine continues only on a confident high one
(`vendor/vbm-orchestrator` decision 0001: the worker runs again only after the judge said `progressing`). -/
def progress : Question where
  key := "progress"
  kind := "noul"
  asks := "Given the task, the failure the last round was given and how much has been spent, are the rounds so far converging on what the task asks?"

/-- **The progress question as the wire carries it**, with the two criteria the decision model reads (`noul.criteria` has exactly `true` and `false`): what makes the answer yes and what makes it no. They used to go out EMPTY
(`noul … "" ""`), so the model was asked a yes/no question about one failure with nothing saying what a yes or a no looks like. Pure data: the wording is the model's to read, no code reads it. -/
def progressWire : JudgeWire.Question :=
  .noul progress.asks
    "The rounds are converging: the latest failure is different from the earlier ones, or smaller, or is being repaired, and the task is closer to passing the checks."
    "The rounds are not converging: the failure repeats, or is getting worse, or is unrelated to what the task asks."

/-- **The wire question is `progress`'s own**: the same statement, with both criteria non-empty (so no `noul` goes out with empty criteria). -/
theorem progressWire_asks : progressWire.instructions = progress.asks ∧ progressWire.typeName = progress.kind :=
  ⟨rfl, rfl⟩

/-- **Neither criterion is empty**: the question carries a criterion for yes and one for no. -/
theorem progressWire_criteria : ∃ t f, progressWire = .noul progress.asks t f ∧ t ≠ "" ∧ f ≠ "" :=
  ⟨_, _, rfl, by decide +kernel, by decide +kernel⟩

/-- **The set is that one question**: every repair loop asks exactly `progress`, once, so a reply names it once and the
table below reads one judgment and nothing else. -/
def questions : List Question := [progress]

/-- **A state key**: the name a value is filed under in the state handed to the model, and what it is. The keys are
`LungSpec.SpendQuestions`' own values — the two sets read the same task and the same dollars, and no second spelling of
either is invented here — and no code ever parses the state back. -/
structure StateKey where
  /-- The key in the state's object. -/
  name : String
  /-- What the value is, in words for a reader of this module. -/
  says : String
  deriving DecidableEq, Repr

/-- **`task`**: the item's intent only, never the agent's own report of what it did (`SpendQuestions.taskKey`). -/
def taskKey : StateKey :=
  { name := SpendQuestions.taskKey.name, says := SpendQuestions.taskKey.says }

/-- **`failure`**: the **whole** failure the last round was given to repair — the checks' report, the conflict's report,
or a reviewer's findings — as text for the model to READ (`VbmOrchestrator.Feedback` is never digested: the machine
carries it whole, and so does the state). No code parses this. -/
def failureKey : StateKey where
  name := "failure"
  says := "the whole failure the last round was given to repair, as text for the model to read: no code ever parses it"

/-- **`round`**: which round the failure came from, as the ordinal the machine counts (`working r`). -/
def roundKey : StateKey where
  name := "round"
  says := "the ordinal of the round whose failure the repair would answer, as the machine counts it"

/-- **`spent`**: what the task has cost so far, **as dollars** (`SpendQuestions.spentKey`: `0.0031` for 3.1 thousandths
of a dollar, the same decimal a checkpoint's state carries), never a cost-unit score. -/
def spentKey : StateKey :=
  { name := SpendQuestions.spentKey.name, says := SpendQuestions.spentKey.says }

/-- **The four keys a repair loop's state carries**, in the order this module lists them: `task`, `failure`, `round`,
`spent`. This is the list the request builder reads; nothing here builds the state itself. -/
def stateKeys : List StateKey := [taskKey, failureKey, roundKey, spentKey]

/-- **The state the question is asked about**, as JSON: the four keys of `stateKeys`, each a string (the round as its digits, the spend as dollars). No code parses it back. -/
def stateOf (task failure : String) (round spent : Nat) : LeanJson.Compat.Json :=
  LeanJson.Compat.Json.mkObj
    [ (taskKey.name, LeanJson.Compat.Json.str task), (failureKey.name, LeanJson.Compat.Json.str failure)
    , (roundKey.name, LeanJson.Compat.Json.str (toString round)), (spentKey.name, LeanJson.Compat.Json.str (Money.toDecimal spent)) ]

/-- **The state carries the failure whole**, under `failure`. -/
theorem stateOf_failure (task failure : String) (round spent : Nat) :
    (stateOf task failure round spent).getObjVal? "failure" = .ok (LeanJson.Compat.Json.str failure) := by
  have := Records.mkObj_get [(taskKey.name, LeanJson.Compat.Json.str task), (failureKey.name, LeanJson.Compat.Json.str failure), (roundKey.name, LeanJson.Compat.Json.str (toString round)), (spentKey.name, LeanJson.Compat.Json.str (Money.toDecimal spent))]
    ["task", "failure", "round", "spent"] rfl (by decide) (k := "failure") (v := LeanJson.Compat.Json.str failure) (by simp [failureKey])
  exact this

example : (stateOf "t" "f" 2 4495500000).getObjVal? "failure" = .ok (LeanJson.Compat.Json.str "f") := stateOf_failure _ _ _ _

/-- **The question is `progress`**: the key the answer is filed under, as the table below reads it. -/
theorem progress_key : progress.key = "progress" := rfl

/-- **The question is a `noul`**: one calibrated probability, never a choice among options. -/
theorem progress_kind : progress.kind = "noul" := rfl

/-- **The set is one question, `progress`**: so a reply that does not name it has answered nothing the loop asked. -/
theorem questions_eq : questions = [progress] := rfl

/-- **The set's keys are `["progress"]`**, in that order: what the request builder puts on the wire. -/
theorem questions_keys : questions.map (·.key) = ["progress"] := rfl

/-- **The state's four keys are `task`, `failure`, `round` and `spent`**, in that order: this module lists those four
distinct names and no others. -/
theorem stateKeys_names : stateKeys.map (·.name) = ["task", "failure", "round", "spent"] := rfl

/-- **The state's four keys are distinct**: no two of them name the same value. -/
theorem stateKeys_distinct : (stateKeys.map (·.name)).Nodup := by decide

/-- **Both sets read one `task` and one `spent`**: this set's `task` and `spent` are `SpendQuestions`' own keys, name
and words, so a repair loop and a checkpoint hand the model the same two values under the same two names. -/
theorem shared_keys :
    taskKey.name = SpendQuestions.taskKey.name ∧ spentKey.name = SpendQuestions.spentKey.name ∧
      taskKey.says = SpendQuestions.taskKey.says ∧ spentKey.says = SpendQuestions.spentKey.says :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## (b) The truth table, over the judgments of the set

`answerOf` takes the judgments of `questions` exactly as `LungSpec.JudgeRun.judgmentsOf` returns them — `(name,
Judge.Judgment)` entries, `failed` for every question the reply did not answer — and returns the one
`VbmOrchestrator.JudgeAnswer` the machine reads. -/

/-- **The `progress` judgment** in a list of entries, `failed` when the list carries no such name: the same read
`LungSpec.SpendRun.judgmentOf` gives a checkpoint's pair. It is a lookup in typed data, never a parse of text. -/
def judgmentOf (js : List (String × Judge.Judgment)) (key : String) : Judge.Judgment :=
  (js.find? (·.1 == key)).map (·.2) |>.getD .failed

/-- **A name the list does not carry is `failed`**, never an answer (decision 0026: an absent answer is an ERROR). -/
theorem judgmentOf_absent {js : List (String × Judge.Judgment)} {key : String}
    (h : js.find? (·.1 == key) = none) : judgmentOf js key = .failed := by
  unfold judgmentOf
  rw [h]
  rfl

/-- **THE TRUTH TABLE.** `progressing` only from a **confidently high** answer to `progress` (`Judge.Thresholds.tri`
is `yes`, the same band `LungSpec.Spend.resolve` reads); `stuck` only from a **confidently low** one (`no`); and
**every other case** — a failed judgment, an empty list of judgments, a name the list does not carry, the band between
the two ends — is `unavailable`, which the orchestrator reads as `stuck`: the decision fails closed. -/
def answerOf (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : VbmOrchestrator.JudgeAnswer :=
  match judgmentOf js progress.key with
  | .answer p => match t.tri p with
    | .yes => .progressing
    | .no => .stuck
    | .unsettled => .unavailable
  | .failed => .unavailable

/-- **The table is `Judge`'s own, applied once**: `answerOf` is `judgmentOf` and then `Judge.decide1` over the three
bands, with `unavailable` as the unjudged value — so the number that decides "confident" is `LungSpec.Judge`'s
threshold, and this module adds none. (`decide1` maps `failed` to `unjudged` itself, so the two halves agree on the one
fail-closed value: `answerOf_failed` is that agreement.) -/
theorem answerOf_eq_judge (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) :
    answerOf t js
      = Judge.decide1 t VbmOrchestrator.JudgeAnswer.unavailable
          (fun b => match b with
            | .yes => .progressing
            | .no => .stuck
            | .unsettled => .unavailable)
          (judgmentOf js progress.key) := by
  unfold answerOf
  cases hj : judgmentOf js progress.key with
  | failed => rfl
  | answer p => rfl

/-- **The `progress` judgment alone decides**: a list whose `progress` entry is `j` — whatever else it carries — answers
`answerOf` exactly as the list that holds only that entry does. So a question added to the set later cannot change a
decision the `progress` judgment already makes (the answer depends on `progress` alone). -/
theorem answerOf_progress_alone (t : Judge.Thresholds) {js : List (String × Judge.Judgment)}
    {j : Judge.Judgment} (h : judgmentOf js progress.key = j) :
    answerOf t js = answerOf t [(progress.key, j)] := by
  unfold answerOf
  rw [h]
  cases j <;> rfl

/-- **FAIL CLOSED: an empty list of judgments is `unavailable`** — no question was answered, so nothing says the rounds
are converging and the task closes (the orchestrator reads `unavailable` as `stuck`). -/
theorem answerOf_nil (t : Judge.Thresholds) : answerOf t [] = VbmOrchestrator.JudgeAnswer.unavailable := rfl

/-- **FAIL CLOSED: a failed judgment is `unavailable`**, whatever else the list carries — a reply that did not decode
gives `failed` for every question (`JudgeRun.set_judgments_failed`), and this table gives the machine `unavailable`. -/
theorem answerOf_failed (t : Judge.Thresholds) (js : List (String × Judge.Judgment))
    (h : judgmentOf js progress.key = .failed) : answerOf t js = VbmOrchestrator.JudgeAnswer.unavailable := by
  unfold answerOf
  rw [h]

/-- A list finds the head it opens with under the head's name. -/
theorem find_cons_self (j : Judge.Judgment) (rest : List (String × Judge.Judgment)) :
    ((progress.key, j) :: rest).find? (·.1 == progress.key) = some (progress.key, j) := by
  simp [List.find?]

/-- **FAIL CLOSED: a list whose `progress` entry is itself `failed` is `unavailable`**, however many other questions the
reply answered: it is the shape `JudgeRun.judgmentsOf` hands over for a failed call. -/
theorem answerOf_failed_entry (t : Judge.Thresholds) (rest : List (String × Judge.Judgment)) :
    answerOf t ((progress.key, .failed) :: rest) = VbmOrchestrator.JudgeAnswer.unavailable := by
  unfold answerOf judgmentOf
  rw [find_cons_self]
  rfl

/-- **A judgment is an answer or a failure**: the two cases `Judge.Judgment` has, named — the discriminant the
table's theorems case on. -/
theorem judgment_cases (j : Judge.Judgment) : j = .failed ∨ ∃ p, j = .answer p := by
  cases j with
  | failed => exact Or.inl rfl
  | answer p => exact Or.inr ⟨p, rfl⟩

/-- **The row of one band**, named: what `answerOf` gives an `answer` in that band. `answerOf_eq_row` is the one place
the two are tied together (`answerOf` is a failure's `unavailable` or its band's row), so the theorems below read the row
and the table cannot drift from it. -/
def row (b : Judge.Tri) : VbmOrchestrator.JudgeAnswer :=
  match b with
  | .yes => .progressing
  | .no => .stuck
  | .unsettled => .unavailable

/-- **The three rows, named**: the high band is `progressing`, the low one `stuck`, the band between `unavailable`. -/
theorem row_yes : row .yes = VbmOrchestrator.JudgeAnswer.progressing := rfl

/-- The low band's row is `stuck`. -/
theorem row_no : row .no = VbmOrchestrator.JudgeAnswer.stuck := rfl

/-- The band between is `unavailable`. -/
theorem row_unsettled : row .unsettled = VbmOrchestrator.JudgeAnswer.unavailable := rfl

/-- **The row of a band is `unavailable` only for the band between**: `progressing` and `stuck` need their own band. -/
theorem row_eq_unavailable_iff (b : Judge.Tri) : row b = .unavailable ↔ b = .unsettled := by
  cases b with
  | yes => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by simp)⟩
  | no => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by simp)⟩
  | unsettled => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **The row of a band is `progressing` only for the high one**: the exclusive reading, which
`progressing_confident_high` below lifts to the whole table. -/
theorem row_eq_progressing_iff (b : Judge.Tri) : row b = .progressing ↔ b = .yes := by
  cases b with
  | yes => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | no => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by simp)⟩
  | unsettled => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by simp)⟩

/-- **`stuck` only for the low band**: the same, for the other verdict. -/
theorem row_eq_stuck_iff (b : Judge.Tri) : row b = .stuck ↔ b = .no := by
  cases b with
  | yes => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by simp)⟩
  | no => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | unsettled => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by simp)⟩

/-- **`answerOf` IS `row` at the `progress` judgment's band**: a failed judgment is `unavailable`, and an answer is its
band's row — the one place the table's two halves meet. -/
theorem answerOf_eq_row (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) :
    answerOf t js = match judgmentOf js progress.key with
      | .answer p => row (t.tri p)
      | .failed => .unavailable := rfl

/-- **`progressing` ONLY from a confidently high answer**: the machine continues only when the table saw an `answer`
whose band is `yes` — a failed judgment, an absent question and the band between can never let a repair run again. -/
theorem progressing_confident_high {t : Judge.Thresholds} {js : List (String × Judge.Judgment)}
    (h : answerOf t js = VbmOrchestrator.JudgeAnswer.progressing) :
    ∃ p, judgmentOf js progress.key = .answer p ∧ t.tri p = .yes := by
  obtain ⟨p, hp⟩ : ∃ p, judgmentOf js progress.key = .answer p := by
    rcases judgment_cases (judgmentOf js progress.key) with hf | ⟨p, hp⟩
    · rw [answerOf_eq_row, hf] at h; exact absurd h (by simp)
    · exact ⟨p, hp⟩
  refine ⟨p, hp, ?_⟩
  have hr : row (t.tri p) = .progressing := by
    rw [answerOf_eq_row, hp] at h
    simpa only using h
  exact row_eq_progressing_iff _ |>.mp hr

/-- **`stuck` ONLY from a confidently low answer**: a task is closed as `stuck` only when the model said, confidently
low, that the rounds are not converging. -/
theorem stuck_confident_low {t : Judge.Thresholds} {js : List (String × Judge.Judgment)}
    (h : answerOf t js = VbmOrchestrator.JudgeAnswer.stuck) :
    ∃ p, judgmentOf js progress.key = .answer p ∧ t.tri p = .no := by
  obtain ⟨p, hp⟩ : ∃ p, judgmentOf js progress.key = .answer p := by
    rcases judgment_cases (judgmentOf js progress.key) with hf | ⟨p, hp⟩
    · rw [answerOf_eq_row, hf] at h; exact absurd h (by simp)
    · exact ⟨p, hp⟩
  refine ⟨p, hp, ?_⟩
  have hr : row (t.tri p) = .stuck := by
    rw [answerOf_eq_row, hp] at h
    simpa only using h
  exact row_eq_stuck_iff _ |>.mp hr

/-- **`unavailable` is exactly every other case**: the answer is `unavailable` if and only if the `progress` judgment is
`failed`, or it is an `answer` whose band is the one between the two ends. So no case is left outside the table and none
is in it twice. -/
theorem unavailable_iff {t : Judge.Thresholds} {js : List (String × Judge.Judgment)} :
    answerOf t js = VbmOrchestrator.JudgeAnswer.unavailable ↔
      judgmentOf js progress.key = .failed ∨
        ∃ p, judgmentOf js progress.key = .answer p ∧ t.tri p = .unsettled := by
  constructor
  · intro h
    rcases judgment_cases (judgmentOf js progress.key) with hf | ⟨p, hp⟩
    · exact Or.inl hf
    · refine Or.inr ⟨p, hp, ?_⟩
      have hr : row (t.tri p) = .unavailable := by
        rw [answerOf_eq_row, hp] at h
        simpa only using h
      exact row_eq_unavailable_iff _ |>.mp hr
  · rintro (hf | ⟨p, hp, hb⟩)
    · rw [answerOf_eq_row, hf]
    · rw [answerOf_eq_row, hp]
      simp only [hb, row_unsettled]

/-- **`stuck` rules out every other reading**: a `stuck` answer means the probability is at or below `lo` under
well-formed thresholds — not in the band, not high, and not a failure. -/
theorem stuck_is_low {t : Judge.Thresholds} (hwf : t.WellFormed) {js : List (String × Judge.Judgment)}
    (h : answerOf t js = VbmOrchestrator.JudgeAnswer.stuck) :
    ∃ p, judgmentOf js progress.key = .answer p ∧ p ≤ t.lo := by
  obtain ⟨p, hp, htri⟩ := stuck_confident_low h
  have hwf' : t.lo < t.hi := hwf.1
  have hpos : ¬ t.hi ≤ p := by
    intro hy
    rw [Judge.Thresholds.tri_yes t hy] at htri
    exact absurd htri (by simp)
  refine ⟨p, hp, ?_⟩
  by_cases hlp : p ≤ t.lo
  · exact hlp
  · exfalso
    have h1 : t.lo < p := Nat.lt_of_not_le hlp
    have h2 : p < t.hi := Nat.lt_of_not_le hpos
    rw [Judge.Thresholds.tri_unsettled t h1 h2] at htri
    exact absurd htri (by simp)

/-- **`progressing` rules out every other reading**: a `progressing` answer means the probability is at or above `hi` —
not in the band, not low, and not a failure. -/
theorem progressing_is_high {t : Judge.Thresholds} {js : List (String × Judge.Judgment)}
    (h : answerOf t js = VbmOrchestrator.JudgeAnswer.progressing) :
    ∃ p, judgmentOf js progress.key = .answer p ∧ t.hi ≤ p := by
  obtain ⟨p, hp, htri⟩ := progressing_confident_high h
  refine ⟨p, hp, ?_⟩
  by_cases hhi : t.hi ≤ p
  · exact hhi
  · have hlt : p ≤ t.lo := by
      by_cases h2 : p ≤ t.lo
      · exact h2
      · rw [Judge.Thresholds.tri_unsettled t (by omega) (by omega)] at htri
        exact absurd htri (by simp)
    rw [Judge.Thresholds.tri_no_of t hlt hhi] at htri
    exact absurd htri (by simp)

/-- **The answer is one of the three, always**: `answerOf` is total over the judgments and the threshold, so an
interpreter has no fourth case to invent (and no `Option` to unwrap). -/
theorem answerOf_cases (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) :
    answerOf t js = VbmOrchestrator.JudgeAnswer.progressing ∨
      answerOf t js = VbmOrchestrator.JudgeAnswer.stuck ∨
      answerOf t js = VbmOrchestrator.JudgeAnswer.unavailable := by
  rcases judgment_cases (judgmentOf js progress.key) with hf | ⟨p, hp⟩
  · exact Or.inr (Or.inr (by rw [answerOf_eq_row, hf]))
  · cases htri : t.tri p with
    | yes => exact Or.inl (by rw [answerOf_eq_row, hp]; simp only [htri, row_yes])
    | no => exact Or.inr (Or.inl (by rw [answerOf_eq_row, hp]; simp only [htri, row_no]))
    | unsettled =>
      exact Or.inr (Or.inr (by rw [answerOf_eq_row, hp]; simp only [htri, row_unsettled]))

/-- **An unreachable judge, as an interpreter asks it**: the reply is absent or does not decode, so
`LungSpec.JudgeRun.judgmentsOf` hands back `failed` for the set's one question (here: a reply with no `answers` object) —
and the table turns that into `unavailable`, which the machine reads as `stuck`. This is the whole fail-closed path from
"the call did not answer" to "the task closes". -/
def judgeReplyJudgments (reply : LeanJson.Compat.Json) : List (String × Judge.Judgment) :=
  JudgeRun.judgmentsOf "" reply [(progress.key, progressWire)]

/-- **A reply that does not decode is `unavailable`**: the reading of the set's judgments for a reply with no `answers`
object is nothing but `failed`, and the table turns that into `unavailable` (never a default `progressing`). -/
theorem answerOf_unavailable (t : Judge.Thresholds) :
    answerOf t (judgeReplyJudgments (LeanJson.Compat.Json.mkObj [])) = VbmOrchestrator.JudgeAnswer.unavailable := by
  have h : judgeReplyJudgments (LeanJson.Compat.Json.mkObj []) = [(progress.key, .failed)] := by decide +kernel
  rw [h]
  exact answerOf_failed_entry t []

/-! ## Non-vacuity: each of the three answers CAN be produced

`AGENTS.md`: a conditional theorem whose hypothesis cannot be met is not a theorem. Each of the three rows of the table
is reached below at the captain's own thresholds (`Judge.Thresholds.default`: `lo` 300, `hi` 700), checked by `decide`,
and each conditional theorem above is applied at a value that meets its hypothesis. -/

-- the question set, as data a request builder reads: one question, `progress`, and four distinct state keys
example : questions.map (·.key) = ["progress"] := by decide
example : (stateKeys.map (·.name)) = ["task", "failure", "round", "spent"] := by decide

-- the table's three rows, at the defaults: 900 is above `hi`, 50 at or below `lo`, 500 between them
example : answerOf Judge.Thresholds.default [(progress.key, .answer 900)]
    = VbmOrchestrator.JudgeAnswer.progressing := rfl
example : answerOf Judge.Thresholds.default [(progress.key, .answer 50)]
    = VbmOrchestrator.JudgeAnswer.stuck := rfl
example : answerOf Judge.Thresholds.default [(progress.key, .answer 500)]
    = VbmOrchestrator.JudgeAnswer.unavailable := rfl

-- `progressing` only from a confident high answer: 900 is one, and the theorem is met by it
example : ∃ p, judgmentOf [(progress.key, .answer 900)] progress.key = .answer p ∧
    Judge.Thresholds.default.tri p = .yes := by
  have h := progressing_confident_high (t := Judge.Thresholds.default)
    (js := [(progress.key, Judge.Judgment.answer 900)]) (by decide)
  simpa using h
example : ∃ p, judgmentOf [(progress.key, .answer 900)] progress.key = .answer p ∧ 700 ≤ p := by
  have h := progressing_is_high (t := Judge.Thresholds.default)
    (js := [(progress.key, Judge.Judgment.answer 900)]) (by decide)
  simpa [Judge.Thresholds.default] using h

-- `stuck` only from a confident low answer (and `stuck_is_low`: 50 is at or below `lo`)
example : ∃ p, judgmentOf [(progress.key, .answer 50)] progress.key = .answer p ∧
    Judge.Thresholds.default.tri p = .no := by
  have h := stuck_confident_low (t := Judge.Thresholds.default)
    (js := [(progress.key, Judge.Judgment.answer 50)]) (by decide)
  simpa using h
example : ∃ p, judgmentOf [(progress.key, .answer 50)] progress.key = .answer p ∧ p ≤ 300 := by
  have h := stuck_is_low Judge.Thresholds.default_wellFormed
    (js := [(progress.key, Judge.Judgment.answer 50)]) (by decide)
  simpa [Judge.Thresholds.default] using h

-- the leads: an empty list of judgments, and a failed judgment, are both `unavailable` (fail closed)
example : answerOf Judge.Thresholds.default ([] : List (String × Judge.Judgment))
    = VbmOrchestrator.JudgeAnswer.unavailable := answerOf_nil _
example : judgmentOf ([] : List (String × Judge.Judgment)) progress.key = .failed := rfl
example : judgmentOf [(progress.key, .failed)] progress.key = .failed := rfl
example : answerOf Judge.Thresholds.default [(progress.key, .failed)]
    = VbmOrchestrator.JudgeAnswer.unavailable := answerOf_failed_entry _ []

-- `answerOf_progress_alone`: the same judgment, in a list that also carries another question, answers the same
example : answerOf Judge.Thresholds.default [(progress.key, .answer 900), ("success", .answer 50)]
    = answerOf Judge.Thresholds.default [(progress.key, .answer 900)] :=
  answerOf_progress_alone _ rfl

-- `unavailable_iff` on the band: 500 is an answer in no verdict's band
example : answerOf Judge.Thresholds.default [(progress.key, .answer 500)]
      = VbmOrchestrator.JudgeAnswer.unavailable ∧
    (judgmentOf [(progress.key, .answer 500)] progress.key = .failed ∨
      ∃ p, judgmentOf [(progress.key, .answer 500)] progress.key = .answer p ∧
        Judge.Thresholds.default.tri p = .unsettled) :=
  ⟨by decide, unavailable_iff.mp (by decide)⟩

-- `answerOf_cases`: an answer, and a failed one, each land in one of the three
example : answerOf Judge.Thresholds.default [(progress.key, .answer 900)]
      = VbmOrchestrator.JudgeAnswer.progressing ∨
    answerOf Judge.Thresholds.default [(progress.key, .answer 900)] = VbmOrchestrator.JudgeAnswer.stuck ∨
    answerOf Judge.Thresholds.default [(progress.key, .answer 900)] = VbmOrchestrator.JudgeAnswer.unavailable :=
  answerOf_cases _ _
example : answerOf Judge.Thresholds.default [(progress.key, .failed)]
      = VbmOrchestrator.JudgeAnswer.progressing ∨
    answerOf Judge.Thresholds.default [(progress.key, .failed)] = VbmOrchestrator.JudgeAnswer.stuck ∨
    answerOf Judge.Thresholds.default [(progress.key, .failed)] = VbmOrchestrator.JudgeAnswer.unavailable :=
  answerOf_cases _ _

-- `answerOf_unavailable`: the reading of a reply that does not decode, and the table's answer to it
example : judgeReplyJudgments (LeanJson.Compat.Json.mkObj []) = [(progress.key, .failed)] := by decide +kernel
example : answerOf Judge.Thresholds.default (judgeReplyJudgments (LeanJson.Compat.Json.mkObj []))
    = VbmOrchestrator.JudgeAnswer.unavailable := answerOf_unavailable _

end OrchJudge
end LungSpec
