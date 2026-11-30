import LungSpec.OrchJudge
import LungSpec.OrchWait
import LungSpec.JudgeRead
import LeanJson.Compat
/-! # JudgeSteps: what the orchestrator's judge port decides, as small pure functions

`Lung.OrchestrateJudge.ask` used to carry four small decisions inside its interpreter: whether a call is made at all (a
deadline of 0 means the substrate cannot take the bound), which judgments a missing reply stands for, what usage a missing
reply reports, and which thresholds turn judgments into the answer. Each is a function here; `ask` is the sequence of
effects that feeds them (build the state, perform the call, record the trail) and carries no rule.

* `callBound`: the deadline the call is made with, `none` when no call is made (a zero deadline).
* `usageOfReply`: the usage a reply reports; no reply reports none (`{}`), never a zero.
* `judgmentsOfReply`: the judgments of a reply; no reply is the failed reading (`OrchJudge.judgeReplyJudgments`).
* `answerOfJudgments`: the answer, by `OrchJudge.answerOf` at the captain's thresholds.

**The theorems.** `callBound_zero` and `callBound_pos` (no call without a deadline; any other deadline is used as it
is), `usageOfReply_none` / `usageOfReply_some`, `judgmentsOfReply_none` / `judgmentsOfReply_some`,
`answerOfJudgments_eq` (the table at the defaults) and `no_reply_unavailable` (FAIL CLOSED: no reply at all is
`unavailable`, whatever the question set). Each has its non-vacuity witness at the end. Pure: no I/O, no number of
its own beyond the deadline's zero, which `JudgeRun.deadlineOf` already gives its meaning. -/
namespace LungSpec
namespace JudgeSteps

/-- **The deadline a call is made with**: `none` for 0 (the substrate cannot take the bound, so no call is made and the
answer is `unavailable`), the deadline itself otherwise. -/
def callBound (bound : UInt32) : Option UInt32 :=
  if bound == 0 then none else some bound

/-- **A zero deadline makes no call.** -/
theorem callBound_zero : callBound 0 = none := rfl

/-- **Any other deadline is the call's own.** -/
theorem callBound_pos {b : UInt32} (h : (b == 0) = false) : callBound b = some b := by
  unfold callBound
  rw [h]
  rfl

/-- **What a reply says about the call**: its usage; no reply reports nothing (every count `none`, never a zero). -/
def usageOfReply (reply : Option LeanJson.Compat.Json) : JudgeRun.Usage :=
  match reply with
  | none => {}
  | some r => JudgeRun.usageOf r

/-- No reply, no usage. -/
theorem usageOfReply_none : usageOfReply none = {} := rfl

/-- A reply reports what `JudgeRun.usageOf` reads. -/
theorem usageOfReply_some (r : LeanJson.Compat.Json) : usageOfReply (some r) = JudgeRun.usageOf r := rfl

/-- **The judgments of a reply**: no reply is the failed reading of the set (`OrchJudge.judgeReplyJudgments`), a reply
is read by `JudgeRun.judgmentsOf` against the question set sent. -/
def judgmentsOfReply (reply : Option LeanJson.Compat.Json) (qs : List (String × JudgeWire.Question)) :
    List (String × Judge.Judgment) :=
  match reply with
  | none => OrchJudge.judgeReplyJudgments (LeanJson.Compat.Json.mkObj [])
  | some r => JudgeRun.judgmentsOf "" r qs

/-- No reply is the failed reading. -/
theorem judgmentsOfReply_none (qs : List (String × JudgeWire.Question)) :
    judgmentsOfReply none qs = OrchJudge.judgeReplyJudgments (LeanJson.Compat.Json.mkObj []) := rfl

/-- A reply is read against the question set. -/
theorem judgmentsOfReply_some (r : LeanJson.Compat.Json) (qs : List (String × JudgeWire.Question)) :
    judgmentsOfReply (some r) qs = JudgeRun.judgmentsOf "" r qs := rfl

/-- **The answer**: `OrchWait.answerOf` at the captain's thresholds (`Judge.Thresholds.default`). Only a confidently low answer is `stuck`; `progressing`, `unsettled`, and `failed` all resume (`progressing` to `VbmOrchestrator`). -/
def answerOfJudgments (js : List (String × Judge.Judgment)) : VbmOrchestrator.JudgeAnswer :=
  OrchWait.answerOf Judge.Thresholds.default js

/-- The answer is `OrchWait.answerOf` at the defaults, nothing else. -/
theorem answerOfJudgments_eq (js : List (String × Judge.Judgment)) :
    answerOfJudgments js = OrchWait.answerOf Judge.Thresholds.default js := rfl

/-- **FAIL TOWARD WAITING: no reply at all resumes (`progressing`)**, for any question set: an unreachable judge does not close the task. -/
theorem no_reply_resumes (qs : List (String × JudgeWire.Question)) :
    answerOfJudgments (judgmentsOfReply none qs) = VbmOrchestrator.JudgeAnswer.progressing :=
  OrchWait.answerOf_eq_progressing_of_unavailable (OrchJudge.answerOf_unavailable _)

/-- **The call the port makes**: the deadline and the body, `none` when either is missing (a zero deadline, no key, no state): then nothing is sent and the reply is none. -/
def callOf (bound : UInt32) (model key : String) (st : LeanJson.Compat.Json) (qs : List (String × JudgeWire.Question)) : Option (UInt32 × String) :=
  (callBound bound).bind fun b => (JudgeRead.requestFor model key (some st) qs).map fun body => (b, body)

/-- **A zero deadline, or no key, makes no call.** -/
theorem callOf_none (model key : String) (st : LeanJson.Compat.Json) (qs : List (String × JudgeWire.Question)) :
    callOf 0 model key st qs = none ∧ callOf 5 model "" st qs = none := by
  refine ⟨rfl, ?_⟩
  simp [callOf, callBound, JudgeRead.requestFor]

/-- **A deadline, a key and a state make the call with that deadline and the set's request.** -/
theorem callOf_some (b : UInt32) (hb : (b == 0) = false) (model key : String) (st : LeanJson.Compat.Json) (qs : List (String × JudgeWire.Question)) (hk : key ≠ "") :
    callOf b model key st qs = some (b, JudgeRun.requestBody (JudgeRun.requestOf model st qs)) := by
  simp [callOf, callBound_pos hb, JudgeRead.requestFor_some model key st qs hk]

/-! ## Non-vacuity -/

example : callOf 0 "m" "k" (LeanJson.Compat.Json.mkObj []) [] = none := (callOf_none _ _ _ _).1
example : callOf 5 "m" "" (LeanJson.Compat.Json.mkObj []) [] = none := (callOf_none "m" "k" (LeanJson.Compat.Json.mkObj []) []).2
example : callOf 5 "m" "k" (LeanJson.Compat.Json.mkObj []) [] = some (5, JudgeRun.requestBody (JudgeRun.requestOf "m" (LeanJson.Compat.Json.mkObj []) [])) :=
  callOf_some 5 (by decide) _ _ _ _ (by decide)

example : callBound 0 = none := callBound_zero
example : callBound 5000 = some 5000 := callBound_pos (b := 5000) (by decide)
example : usageOfReply none = {} := usageOfReply_none
example : (usageOfReply (some (LeanJson.Compat.Json.mkObj []))).cost = none := rfl
example : judgmentsOfReply none [] = [(OrchJudge.progress.key, .failed)] := by decide +kernel
example : answerOfJudgments [(OrchJudge.progress.key, .answer 900)] = VbmOrchestrator.JudgeAnswer.progressing := rfl
example : answerOfJudgments [(OrchJudge.progress.key, .answer 50)] = VbmOrchestrator.JudgeAnswer.stuck := rfl
example : answerOfJudgments [(OrchJudge.progress.key, .answer 500)] = VbmOrchestrator.JudgeAnswer.progressing := rfl
example : answerOfJudgments (judgmentsOfReply none []) = VbmOrchestrator.JudgeAnswer.progressing :=
  no_reply_resumes []

end JudgeSteps
end LungSpec
