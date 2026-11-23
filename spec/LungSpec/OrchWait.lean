import LungSpec.OrchJudge
/-! # OrchWait: a judge that cannot answer does not close the task

The orchestrator's progress question (`LungSpec.OrchJudge`) returns one of three `VbmOrchestrator.JudgeAnswer` values:
`progressing`, `stuck`, or `unavailable` (a failed call, a reply that did not decode, an absent question, or a probability
inside the 300..700 permille band). In `VbmOrchestrator.Step.onJudged`, `unavailable` used to close the task as blocked.

This module is the truth table that fails toward **waiting** (the rule of `Spend.resolve` and `CallProgress.table`):
`stuck` (a confidently low answer) closes; everything else (`progressing`, `unsettled`, `failed`) resumes, bounded by
the money fuse and the item wall (`orchestrate_wall_s`).

**The theorems.** `unavailable_resumes`, `resolve_unavailable`, `resolve_failed`, `resolve_unsettled`,
`stuck_closes_iff_low`, `answerOf_eq_progressing_of_unavailable`, and `answerOf_stuck_iff_low`, each with non-vacuity
witnesses including probability 500 (inside the band) and a failed call. Pure: no I/O, no clock, no float, no number of
its own. -/
namespace LungSpec
namespace OrchWait

/-- What the orchestrator does after the judge is asked: resume the worker (bounded by fuse and wall) or close. -/
inductive Action where
  | resume
  | close
  deriving DecidableEq, Repr

/-- **THE TRUTH TABLE**: `stuck` closes; `progressing` and `unavailable` both resume. -/
def table : VbmOrchestrator.JudgeAnswer → Action
  | .progressing => .resume
  | .stuck => .close
  | .unavailable => .resume

/-- **An unreachable or unsure judge resumes.** -/
theorem unavailable_resumes : table .unavailable = .resume := rfl

/-- **Close only on `stuck`.** -/
theorem table_close_iff (a : VbmOrchestrator.JudgeAnswer) : table a = .close ↔ a = .stuck := by
  cases a <;> simp [table]

/-- The machine event action for `VbmOrchestrator.Step.onJudged`: `resume` becomes `.progressing`, `close` becomes `.stuck`. -/
def machineAnswer : Action → VbmOrchestrator.JudgeAnswer
  | .resume => .progressing
  | .close => .stuck

/-- **The decision over `OrchJudge.answerOf`**: `stuck` closes, everything else resumes. -/
def resolve (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : Action :=
  table (OrchJudge.answerOf t js)

/-- **The machine answer over `OrchJudge.answerOf`**: `stuck` only from a confidently low answer; `unavailable` becomes `progressing`. -/
def answerOf (t : Judge.Thresholds) (js : List (String × Judge.Judgment)) : VbmOrchestrator.JudgeAnswer :=
  machineAnswer (resolve t js)

/-- **An `unavailable` judge answer resumes.** -/
theorem resolve_unavailable {t : Judge.Thresholds} {js : List (String × Judge.Judgment)}
    (h : OrchJudge.answerOf t js = .unavailable) : resolve t js = .resume := by
  simp [resolve, h, table]

/-- **A failed judgment resumes.** -/
theorem resolve_failed (t : Judge.Thresholds) (js : List (String × Judge.Judgment))
    (h : OrchJudge.judgmentOf js OrchJudge.progress.key = .failed) : resolve t js = .resume :=
  resolve_unavailable (OrchJudge.answerOf_failed t js h)

/-- **An answer in the band between the thresholds resumes.** -/
theorem resolve_unsettled {t : Judge.Thresholds} {js : List (String × Judge.Judgment)} {p : Nat}
    (h : OrchJudge.judgmentOf js OrchJudge.progress.key = .answer p) (hb : t.tri p = .unsettled) :
    resolve t js = .resume :=
  resolve_unavailable (OrchJudge.unavailable_iff.mpr (Or.inr ⟨p, h, hb⟩))

/-- **`close` if and only if the judge gave a confidently LOW answer.** -/
theorem stuck_closes_iff_low {t : Judge.Thresholds} {js : List (String × Judge.Judgment)} :
    resolve t js = .close ↔ ∃ p, OrchJudge.judgmentOf js OrchJudge.progress.key = .answer p ∧ t.tri p = .no := by
  constructor
  · intro h
    have hs : OrchJudge.answerOf t js = .stuck := (table_close_iff _).mp h
    exact OrchJudge.stuck_confident_low hs
  · rintro ⟨p, hp, htri⟩
    have hs : OrchJudge.answerOf t js = .stuck := by
      rw [OrchJudge.answerOf_eq_row, hp]
      simp [OrchJudge.row, htri]
    simp [resolve, hs, table]

/-- **An `unavailable` judge answer maps to `.progressing` for `VbmOrchestrator`.** -/
theorem answerOf_eq_progressing_of_unavailable {t : Judge.Thresholds} {js : List (String × Judge.Judgment)}
    (h : OrchJudge.answerOf t js = .unavailable) : answerOf t js = .progressing := by
  simp [answerOf, resolve_unavailable h, machineAnswer]

/-- **`answerOf` is `.stuck` if and only if the judge gave a confidently LOW answer.** -/
theorem answerOf_stuck_iff_low {t : Judge.Thresholds} {js : List (String × Judge.Judgment)} :
    answerOf t js = .stuck ↔ ∃ p, OrchJudge.judgmentOf js OrchJudge.progress.key = .answer p ∧ t.tri p = .no := by
  rw [← stuck_closes_iff_low]
  unfold answerOf
  cases h : resolve t js <;> simp [machineAnswer]

/-! ## Non-vacuity: probability 500 (in the band) and a failed call both resume; 50 closes -/

example : resolve Judge.Thresholds.default [(OrchJudge.progress.key, .answer 500)] = .resume := by decide
example : resolve Judge.Thresholds.default [(OrchJudge.progress.key, .failed)] = .resume := by decide
example : resolve Judge.Thresholds.default [] = .resume := by decide
example : resolve Judge.Thresholds.default [(OrchJudge.progress.key, .answer 900)] = .resume := by decide
example : resolve Judge.Thresholds.default [(OrchJudge.progress.key, .answer 50)] = .close := by decide

example : answerOf Judge.Thresholds.default [(OrchJudge.progress.key, .answer 500)] = .progressing := by decide
example : answerOf Judge.Thresholds.default [(OrchJudge.progress.key, .failed)] = .progressing := by decide
example : answerOf Judge.Thresholds.default [] = .progressing := by decide
example : answerOf Judge.Thresholds.default [(OrchJudge.progress.key, .answer 50)] = .stuck := by decide

example : ∃ p, OrchJudge.judgmentOf [(OrchJudge.progress.key, .answer 50)] OrchJudge.progress.key = .answer p ∧
    Judge.Thresholds.default.tri p = .no :=
  stuck_closes_iff_low.mp (by decide)

end OrchWait
end LungSpec
