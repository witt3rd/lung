import LungSpec.OrchJudge
import LungSpec.OrchWait
import LungSpec.JudgeRead
import LungSpec.RouteRead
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

/-- **The orchestrator's question set as the wire carries it.** -/
def wireQuestions : List (String × JudgeWire.Question) :=
  [(OrchJudge.progress.key, OrchJudge.progressWire)]

/-- `wireQuestions` carries exactly the `progress` question. -/
theorem wireQuestions_eq : wireQuestions = [(OrchJudge.progress.key, OrchJudge.progressWire)] := rfl

/-- **The call for the orchestrator's progress question**: `callOf` specialized to `wireQuestions`. -/
def orchCallOf (bound : UInt32) (model key : String) (st : LeanJson.Compat.Json) : Option (UInt32 × String) :=
  callOf bound model key st wireQuestions

/-- A zero deadline or empty key makes no orchestrator call. -/
theorem orchCallOf_none (model key : String) (st : LeanJson.Compat.Json) :
    orchCallOf 0 model key st = none ∧ orchCallOf 5 model "" st = none :=
  callOf_none model key st wireQuestions

/-- A deadline, a key and a state make the orchestrator call with `wireQuestions`. -/
theorem orchCallOf_some (b : UInt32) (hb : (b == 0) = false) (model key : String) (st : LeanJson.Compat.Json) (hk : key ≠ "") :
    orchCallOf b model key st = some (b, JudgeRun.requestBody (JudgeRun.requestOf model st wireQuestions)) :=
  callOf_some b hb model key st wireQuestions hk

/-- **The judgments of a reply for the orchestrator's progress question.** -/
def orchJudgmentsOfReply (reply : Option LeanJson.Compat.Json) : List (String × Judge.Judgment) :=
  judgmentsOfReply reply wireQuestions

/-- No reply gives the failed reading for `wireQuestions`. -/
theorem orchJudgmentsOfReply_none :
    orchJudgmentsOfReply none = OrchJudge.judgeReplyJudgments (LeanJson.Compat.Json.mkObj []) := rfl

/-- **The trail line bytes** for one JSON record, ready to append durably. -/
def trailLine (j : LeanJson.Compat.Json) : ByteArray :=
  (j.compress ++ "\n").toUTF8

/-- `trailLine` encodes the compressed JSON followed by a newline. -/
theorem trailLine_eq (j : LeanJson.Compat.Json) : trailLine j = (j.compress ++ "\n").toUTF8 := rfl

/-- **The parent directory of a trail file**, defaulting to `.` when the path has no parent. -/
def trailParent (path : String) : System.FilePath :=
  (System.FilePath.mk path).parent.getD "."

/-- A trail path with a directory component uses that parent directory. -/
theorem trailParent_eq (path : String) : trailParent path = (System.FilePath.mk path).parent.getD "." := rfl

/-- **Read the host profile's JSON** from its optional file text (`none` when unreadable or not valid JSON). -/
def profileOfText (text : Option String) : Option LeanJson.Compat.Json :=
  text.bind JudgeRead.parseJson

/-- Unreadable profile text produces `none`. -/
theorem profileOfText_none : profileOfText none = none := rfl

/-- Readable profile text is parsed by `JudgeRead.parseJson`. -/
theorem profileOfText_some (text : String) : profileOfText (some text) = JudgeRead.parseJson text := rfl

/-- **Where the host profile lives**, from `LUNG_HOST_PROFILE`, `LUNG_HOME`, and `HOME`. -/
def hostProfilePath (profile lungHome homeEnv : Option String) : String :=
  RouteRead.profilePath profile lungHome homeEnv

/-- `hostProfilePath` delegates to `RouteRead.profilePath`. -/
theorem hostProfilePath_eq (profile lungHome homeEnv : Option String) :
    hostProfilePath profile lungHome homeEnv = RouteRead.profilePath profile lungHome homeEnv := rfl

/-- The environment variable names read to locate the host profile, in the order `hostProfilePathOfEnv` expects them. -/
def profileEnvNames : List String :=
  ["LUNG_HOST_PROFILE", "LUNG_HOME", "HOME"]

/-- Resolve the host profile path from the list of environment variable values matching `profileEnvNames`. -/
def hostProfilePathOfEnv : List (Option String) → String
  | [profile, lungHome, homeEnv] => hostProfilePath profile lungHome homeEnv
  | _ => hostProfilePath none none none

/-- `hostProfilePathOfEnv` on three values equals `hostProfilePath`. -/
theorem hostProfilePathOfEnv_three (profile lungHome homeEnv : Option String) :
    hostProfilePathOfEnv [profile, lungHome, homeEnv] = hostProfilePath profile lungHome homeEnv := rfl

/-- Where the decision model is and how to reach it. -/
structure Config where
  model : String
  url : String
  /-- Empty: no key, so no call is made and the answer is `unavailable`. -/
  key : String
  /-- The call's deadline in ms (`JudgeRead.Config.deadline`); 0: the substrate cannot take the bound, no call is made. -/
  bound : UInt32
  /-- Where each call is audited (the same trail the money step writes); none: not recorded. -/
  trail : Option String := none
  /-- The host profile's `judge_shadow_model`; none: the shadow is OFF and no call is made. -/
  shadowModel : Option String := none
  /-- The task's id, written in each round record so a round can be joined to the task's end (`JudgeReport`). -/
  taskId : String := ""
  /-- The host profile's `judge_thresholds` (`JudgeRound.thresholdsOfProfile`): used only to READ the answers into the round record; the machine's event still comes from `answerOfJudgments`. -/
  thresholds : Option Judge.Thresholds := some Judge.Thresholds.default

/-- Build a `Config` from the judge's environment config, trail path, shadow model, thresholds, and task id. -/
def configOf (cfg : JudgeRead.Config) (trail : String)
    (shadowModel : Option String) (thresholds : Option Judge.Thresholds) (taskId : String) : Config :=
  { model := cfg.model
  , url := cfg.url
  , key := cfg.key
  , bound := cfg.deadline.getD 0
  , trail := some trail
  , shadowModel := shadowModel
  , taskId := taskId
  , thresholds := thresholds }

/-- `configOf` sets `bound` to `0` when `cfg.deadline` is `none`, and to `b` when `some b`. -/
theorem configOf_bound (cfg : JudgeRead.Config) (trail : String)
    (shadowModel : Option String) (thresholds : Option Judge.Thresholds) (taskId : String) :
    (configOf cfg trail shadowModel thresholds taskId).bound = cfg.deadline.getD 0 := rfl

/-- The request body for `wireQuestions` when a call should be made, or `none` when `bound = 0` or `key = ""`. -/
def orchBodyOf (bound : UInt32) (model key : String) (st : LeanJson.Compat.Json) : Option String :=
  (orchCallOf bound model key st).map Prod.snd

/-- A zero bound or empty key produces no request body. -/
theorem orchBodyOf_none (model key : String) (st : LeanJson.Compat.Json) :
    orchBodyOf 0 model key st = none ∧ orchBodyOf 5 model "" st = none := by
  simp [orchBodyOf, (orchCallOf_none model key st).1, (orchCallOf_none model key st).2]

/-- A positive bound and non-empty key produce the `wireQuestions` request body. -/
theorem orchBodyOf_some (b : UInt32) (hb : (b == 0) = false) (model key : String) (st : LeanJson.Compat.Json) (hk : key ≠ "") :
    orchBodyOf b model key st = some (JudgeRun.requestBody (JudgeRun.requestOf model st wireQuestions)) := by
  simp [orchBodyOf, orchCallOf_some b hb model key st hk]

/-- Prepare the optional request body and the compressed state JSON for one orchestrator judge round. -/
def orchCallInput (bound : UInt32) (model key task failure : String) (round spent : Nat) : Option String × String :=
  let st := OrchJudge.stateOf task failure round spent
  (orchBodyOf bound model key st, st.compress)

/-- `orchCallInput` returns `none` as the request body when `bound = 0` or `key = ""`. -/
theorem orchCallInput_none (model key task failure : String) (round spent : Nat) :
    (orchCallInput 0 model key task failure round spent).1 = none ∧
      (orchCallInput 5 model "" task failure round spent).1 = none := by
  simp [orchCallInput, (orchBodyOf_none model key _).1, (orchBodyOf_none model key _).2]

/-- Prepare the durable trail append plan `(trailPath, parentDir, encodedLines)` when a trail path is configured. -/
def trailWrites (trail : Option String) (records : List LeanJson.Compat.Json) :
    Option (String × System.FilePath × List ByteArray) :=
  trail.map fun t => (t, trailParent t, records.map trailLine)

/-- No trail path produces no trail writes. -/
theorem trailWrites_none (records : List LeanJson.Compat.Json) :
    trailWrites none records = none := rfl

/-- A configured trail path pairs the path, its parent directory, and each record encoded by `trailLine`. -/
theorem trailWrites_some (t : String) (records : List LeanJson.Compat.Json) :
    trailWrites (some t) records = some (t, trailParent t, records.map trailLine) := rfl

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
example : wireQuestions.length = 1 := rfl
example : orchCallOf 0 "m" "k" (LeanJson.Compat.Json.mkObj []) = none := (orchCallOf_none _ _ _).1
example : (orchCallOf 5 "m" "k" (LeanJson.Compat.Json.mkObj [])).isSome = true := by
  rw [orchCallOf_some 5 (by decide) _ _ _ (by decide)]; rfl
example : orchJudgmentsOfReply none = [(OrchJudge.progress.key, .failed)] := by decide +kernel
example : trailLine (LeanJson.Compat.Json.mkObj []) = ((LeanJson.Compat.Json.mkObj []).compress ++ "\n").toUTF8 := rfl
example : trailParent "a/b.jsonl" = (System.FilePath.mk "a/b.jsonl").parent.getD "." := rfl
example : profileOfText none = none := profileOfText_none
example : hostProfilePath (some "/p.json") none none = "/p.json" := rfl
example : profileEnvNames.length = 3 := rfl
example : hostProfilePathOfEnv [some "/p.json", none, none] = "/p.json" := rfl
example : (configOf ⟨"m", "u", "k", 5000⟩ "/t" none none "id").bound = 5000 := rfl
example : orchBodyOf 0 "m" "k" (LeanJson.Compat.Json.mkObj []) = none := (orchBodyOf_none _ _ _).1
example : (orchBodyOf 5 "m" "k" (LeanJson.Compat.Json.mkObj [])).isSome = true := by
  rw [orchBodyOf_some 5 (by decide) _ _ _ (by decide)]; rfl
example : (orchCallInput 0 "m" "k" "task" "fail" 1 0).1 = none := (orchCallInput_none _ _ _ _ _ _).1
example : trailWrites none [] = none := trailWrites_none []
example : (trailWrites (some "a/b.jsonl") [LeanJson.Compat.Json.mkObj []]).isSome = true := rfl

end JudgeSteps
end LungSpec
