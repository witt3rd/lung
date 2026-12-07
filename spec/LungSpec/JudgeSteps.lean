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

/-- **The shadow step** over effect ports: when `callPlan shadowModel key trail.isSome bound facts` is `none`,
no HTTP call is made and `none` is returned; when `some call`, posts `callBody call` with `callBound call`,
decodes `JudgeRead.replyOf` with `decode`, and pairs the result with `callModel call`. -/
def shadowStepM {m : Type → Type} [Monad m] {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (post : String → String → String → UInt32 → m (Except String String))
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts) : m (Option (String × Decoded)) :=
  (callPlan c.shadowModel c.key c.trail.isSome c.bound facts).mapM fun call => do
    let resp ← post c.url c.key (callBody call) (callBound call)
    pure (callModel call, decode (JudgeRead.replyOf resp))

/-- When `callPlan` returns `none`, `shadowStepM` makes no call and returns `none`. -/
theorem shadowStepM_none {m : Type → Type} [Monad m] {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (post : String → String → String → UInt32 → m (Except String String))
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts)
    (h : callPlan c.shadowModel c.key c.trail.isSome c.bound facts = none) :
    shadowStepM callPlan callModel callBody callBound post decode c facts = pure none := by
  simp [shadowStepM, h]

/-- When `callPlan` returns `some call` and `post` returns `.error err`, `shadowStepM` decodes `none`. -/
theorem shadowStepM_some_err {m : Type → Type} [Monad m] [LawfulMonad m] {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (call : Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts) (err : String)
    (h : callPlan c.shadowModel c.key c.trail.isSome c.bound facts = some call) :
    shadowStepM (m := m) callPlan callModel callBody callBound (fun _ _ _ _ => pure (.error err)) decode c facts =
      pure (some (callModel call, decode none)) := by
  simp [shadowStepM, h, JudgeRead.replyOf_error]

/-- When `callPlan` returns `some call` and `post` returns `.ok body`, `shadowStepM` decodes `JudgeRead.parseJson body`. -/
theorem shadowStepM_some_ok {m : Type → Type} [Monad m] [LawfulMonad m] {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (call : Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts) (body : String)
    (h : callPlan c.shadowModel c.key c.trail.isSome c.bound facts = some call) :
    shadowStepM (m := m) callPlan callModel callBody callBound (fun _ _ _ _ => pure (.ok body)) decode c facts =
      pure (some (callModel call, decode (JudgeRead.parseJson body))) := by
  simp [shadowStepM, h, JudgeRead.replyOf_ok]

/-- **Ask the decision model** over effect ports, with `combine` as the one place the Judge's judgments and
the shadow's answer meet. Performs the Judge call (when `orchCallInput` produces a body), runs `shadowStepM`
with `mkFacts task fb.text round spent`, combines the answers, builds the trail records (`mkFactsRound`),
and writes any configured trail lines via `appendLine`. -/
def askWithM {m : Type → Type} [Monad m] {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (post : String → String → String → UInt32 → m (Except String String))
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (appendLine : String → System.FilePath → ByteArray → m Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat) :
    m VbmOrchestrator.Event := do
  let (body?, stJson) := orchCallInput c.bound c.model c.key task fb.text round spent
  let replyC ← body?.bindM fun body => JudgeRead.replyOf <$> post c.url c.key body c.bound
  let js := orchJudgmentsOfReply replyC
  let shadow ← shadowStepM callPlan callModel callBody callBound post decodeShadow c
    (mkShadowFacts task fb.text round spent)
  let event := combine js (decodedOf shadow)
  let records := trailOf (mkRoundFacts c.taskId round fb.kind spent (sha256 stJson))
    c.thresholds js (usageOfReply replyC) shadow event
  (trailWrites c.trail records).forM fun (t, parent, lines) =>
    lines.forM fun line => appendLine t parent line
  pure (.judged event)

/-- When `c.bound = 0` or `c.key = ""` and `c.trail = none` and `callPlan` returns `none`, `askWithM` makes
no HTTP call (neither Judge nor shadow) and no trail write, deciding with `orchJudgmentsOfReply none`. -/
theorem askWithM_no_call_no_trail {m : Type → Type} [Monad m] [LawfulMonad m]
    {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (post : String → String → String → UInt32 → m (Except String String))
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (appendLine : String → System.FilePath → ByteArray → m Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat)
    (hb : c.bound = 0 ∨ c.key = "") (ht : c.trail = none)
    (hs : callPlan c.shadowModel c.key c.trail.isSome c.bound (mkShadowFacts task fb.text round spent) = none) :
    askWithM post callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
      mkRoundFacts trailOf sha256 appendLine combine c task round fb spent =
      pure (.judged (combine (orchJudgmentsOfReply none) (decodedOf none))) := by
  have hBody : (orchCallInput c.bound c.model c.key task fb.text round spent).1 = none := by
    rcases hb with hb0 | hk0
    · rw [hb0]; exact (orchCallInput_none c.model c.key task fb.text round spent).1
    · rw [hk0]; simp [orchCallInput, orchBodyOf, orchCallOf, callOf, JudgeRead.requestFor]
  simp [askWithM, hBody, ht, trailWrites_none, shadowStepM_none _ _ _ _ _ _ _ _ hs]

/-- **Ensure the trail directory exists and durably append one trail line**, ignoring any I/O error so a
trail-write failure never aborts the orchestrator's judge step. -/
def appendTrailLineM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (path : String) (parent : System.FilePath) (line : ByteArray) : m Unit :=
  tryCatch (do createDirAll parent; appendDurable path line) (fun _ => pure ())

/-- When `createDirAll` and `appendDurable` both succeed, `appendTrailLineM` succeeds with `()`. -/
theorem appendTrailLineM_ok {ε : Type} (path : String) (parent : System.FilePath) (line : ByteArray) :
    appendTrailLineM (m := Except ε) (fun _ => pure ()) (fun _ _ => pure ()) path parent line = pure () :=
  rfl

/-- When `createDirAll` throws, `appendTrailLineM` catches the exception and returns `()`. -/
theorem appendTrailLineM_err_dir {ε : Type} (e : ε)
    (appendDurable : String → ByteArray → Except ε Unit)
    (path : String) (parent : System.FilePath) (line : ByteArray) :
    appendTrailLineM (m := Except ε) (fun _ => throw e) appendDurable path parent line = pure () := by
  simp [appendTrailLineM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]

/-- When `createDirAll` succeeds and `appendDurable` throws, `appendTrailLineM` catches the exception and returns `()`. -/
theorem appendTrailLineM_err_append {ε : Type} (e : ε)
    (path : String) (parent : System.FilePath) (line : ByteArray) :
    appendTrailLineM (m := Except ε) (fun _ => pure ()) (fun _ _ => throw e) path parent line = pure () := by
  simp [appendTrailLineM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]

/-- **Read the host profile's JSON** over `getEnv` and `readText` ports (`none` when unreadable or not JSON). -/
def readProfileM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (readText : String → m (Option String)) : m (Option LeanJson.Compat.Json) := do
  let envVals ← profileEnvNames.mapM getEnv
  pure (profileOfText (← readText (hostProfilePathOfEnv envVals)))

/-- When `readText` returns `none`, `readProfileM` returns `none`. -/
theorem readProfileM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv : String → m (Option String)) :
    readProfileM getEnv (fun _ => pure none) =
      (do let _ ← profileEnvNames.mapM getEnv; pure none) := by
  simp [readProfileM, profileOfText_none]

/-- **Build the orchestrator judge `Config` from environment ports.** -/
def configFromEnvM {m : Type → Type} [Monad m]
    (readJudgeConfig : m JudgeRead.Config)
    (getEnv : String → m (Option String))
    (readText : String → m (Option String))
    (readTrail : m String)
    (modelOfProfile : Option LeanJson.Compat.Json → Option String)
    (thresholdsOfProfile : Option LeanJson.Compat.Json → Option Judge.Thresholds)
    (taskId : String) : m Config := do
  let cfg ← readJudgeConfig
  let prof ← readProfileM getEnv readText
  let trail ← readTrail
  pure (configOf cfg trail (modelOfProfile prof) (thresholdsOfProfile prof) taskId)

/-- When `readText` returns `none`, `configFromEnvM` uses `modelOfProfile none` and `thresholdsOfProfile none`. -/
theorem configFromEnvM_no_profile {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config)
    (getEnv : String → m (Option String))
    (trail : String)
    (modelOfProfile : Option LeanJson.Compat.Json → Option String)
    (thresholdsOfProfile : Option LeanJson.Compat.Json → Option Judge.Thresholds)
    (taskId : String) :
    configFromEnvM (pure cfg) getEnv (fun _ => pure none) (pure trail) modelOfProfile thresholdsOfProfile taskId =
      (do
        let _ ← profileEnvNames.mapM getEnv
        pure (configOf cfg trail (modelOfProfile none) (thresholdsOfProfile none) taskId)) := by
  simp [configFromEnvM, readProfileM_none]

/-- **Ask the decision model** over effect ports, binding `createDirAll` and `appendDurable` via `appendTrailLineM`. -/
def askWithTrailM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (post : String → String → String → UInt32 → m (Except String String))
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat) :
    m VbmOrchestrator.Event :=
  askWithM post callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
    mkRoundFacts trailOf sha256 (appendTrailLineM createDirAll appendDurable) combine c task round fb spent

/-- `askWithTrailM` delegates to `askWithM` with `appendTrailLineM createDirAll appendDurable`. -/
theorem askWithTrailM_eq {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (post : String → String → String → UInt32 → m (Except String String))
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat) :
    askWithTrailM post callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
      mkRoundFacts trailOf sha256 createDirAll appendDurable combine c task round fb spent =
      askWithM post callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
        mkRoundFacts trailOf sha256 (appendTrailLineM createDirAll appendDurable) combine c task round fb spent := rfl

/-- When `c.bound = 0` or `c.key = ""` and `c.trail = none` and `callPlan` returns `none`, `askWithTrailM` makes
no HTTP call and no trail write, deciding with `orchJudgmentsOfReply none`. -/
theorem askWithTrailM_no_call_no_trail {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m]
    {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (post : String → String → String → UInt32 → m (Except String String))
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat)
    (hb : c.bound = 0 ∨ c.key = "") (ht : c.trail = none)
    (hs : callPlan c.shadowModel c.key c.trail.isSome c.bound (mkShadowFacts task fb.text round spent) = none) :
    askWithTrailM post callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
      mkRoundFacts trailOf sha256 createDirAll appendDurable combine c task round fb spent =
      pure (.judged (combine (orchJudgmentsOfReply none) (decodedOf none))) :=
  askWithM_no_call_no_trail post callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
    mkRoundFacts trailOf sha256 (appendTrailLineM createDirAll appendDurable) combine c task round fb spent hb ht hs

/-- **Read the host profile's JSON** over a lifted `getEnv` (`BaseIO`-style) and `readText`. -/
def readProfileLiftM {m base : Type → Type} [Monad m] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (readText : String → m (Option String)) : m (Option LeanJson.Compat.Json) :=
  readProfileM (fun n => liftM (getEnv n)) readText

/-- `readProfileLiftM` delegates to `readProfileM` with `liftM ∘ getEnv`. -/
theorem readProfileLiftM_eq {m base : Type → Type} [Monad m] [MonadLiftT base m]
    (getEnv : String → base (Option String))
    (readText : String → m (Option String)) :
    readProfileLiftM (m := m) getEnv readText =
      readProfileM (fun n => liftM (getEnv n)) readText := rfl

/-- When `readText` returns `none`, `readProfileLiftM` returns `none`. -/
theorem readProfileLiftM_none {m base : Type → Type} [Monad m] [LawfulMonad m] [MonadLiftT base m]
    (getEnv : String → base (Option String)) :
    readProfileLiftM (m := m) getEnv (fun _ => pure none) =
      (do let _ ← profileEnvNames.mapM (fun n => (liftM (getEnv n) : m (Option String))); pure none) :=
  readProfileM_none (m := m) (fun n => liftM (getEnv n))

/-- **Build the orchestrator judge `Config`** from a lifted `getEnv` (`BaseIO`-style) and environment ports. -/
def configFromEnvLiftM {m base : Type → Type} [Monad m] [MonadLiftT base m]
    (readJudgeConfig : m JudgeRead.Config)
    (getEnv : String → base (Option String))
    (readText : String → m (Option String))
    (readTrail : m String)
    (modelOfProfile : Option LeanJson.Compat.Json → Option String)
    (thresholdsOfProfile : Option LeanJson.Compat.Json → Option Judge.Thresholds)
    (taskId : String) : m Config :=
  configFromEnvM readJudgeConfig (fun n => liftM (getEnv n)) readText readTrail modelOfProfile thresholdsOfProfile taskId

/-- `configFromEnvLiftM` delegates to `configFromEnvM` with `liftM ∘ getEnv`. -/
theorem configFromEnvLiftM_eq {m base : Type → Type} [Monad m] [MonadLiftT base m]
    (readJudgeConfig : m JudgeRead.Config)
    (getEnv : String → base (Option String))
    (readText : String → m (Option String))
    (readTrail : m String)
    (modelOfProfile : Option LeanJson.Compat.Json → Option String)
    (thresholdsOfProfile : Option LeanJson.Compat.Json → Option Judge.Thresholds)
    (taskId : String) :
    configFromEnvLiftM (m := m) readJudgeConfig getEnv readText readTrail modelOfProfile thresholdsOfProfile taskId =
      configFromEnvM readJudgeConfig (fun n => liftM (getEnv n)) readText readTrail modelOfProfile thresholdsOfProfile taskId := rfl

/-- When `readText` returns `none`, `configFromEnvLiftM` uses `modelOfProfile none` and `thresholdsOfProfile none`. -/
theorem configFromEnvLiftM_no_profile {m base : Type → Type} [Monad m] [LawfulMonad m] [MonadLiftT base m]
    (cfg : JudgeRead.Config)
    (getEnv : String → base (Option String))
    (trail : String)
    (modelOfProfile : Option LeanJson.Compat.Json → Option String)
    (thresholdsOfProfile : Option LeanJson.Compat.Json → Option Judge.Thresholds)
    (taskId : String) :
    configFromEnvLiftM (m := m) (pure cfg) getEnv (fun _ => pure none) (pure trail) modelOfProfile thresholdsOfProfile taskId =
      (do
        let _ ← profileEnvNames.mapM (fun n => (liftM (getEnv n) : m (Option String)))
        pure (configOf cfg trail (modelOfProfile none) (thresholdsOfProfile none) taskId)) :=
  configFromEnvM_no_profile (m := m) cfg (fun n => liftM (getEnv n)) trail modelOfProfile thresholdsOfProfile taskId

/-! ## Concrete `IO` hook assembly (`ioShadowStep`, `ioAskWith`, `ioAsk`, `ioReadProfile`, `ioConfigFromEnv`) -/

/-- Concrete `IO` shadow step binding `JudgeRead.ioPost httpPost`. -/
def ioShadowStep {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (httpPost : String → String → String → UInt32 → IO String)
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts) : IO (Option (String × Decoded)) :=
  shadowStepM callPlan callModel callBody callBound (JudgeRead.ioPost httpPost) decode c facts

/-- `ioShadowStep` delegates directly to `shadowStepM` with `JudgeRead.ioPost httpPost`. -/
theorem ioShadowStep_eq {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (httpPost : String → String → String → UInt32 → IO String)
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts) :
    ioShadowStep callPlan callModel callBody callBound httpPost decode c facts =
      shadowStepM callPlan callModel callBody callBound (JudgeRead.ioPost httpPost) decode c facts := rfl

/-- When `callPlan` returns `none`, `ioShadowStep` makes no HTTP call and returns `pure none`. -/
theorem ioShadowStep_none {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (httpPost : String → String → String → UInt32 → IO String)
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts)
    (h : callPlan c.shadowModel c.key c.trail.isSome c.bound facts = none) :
    ioShadowStep callPlan callModel callBody callBound httpPost decode c facts = pure none :=
  shadowStepM_none callPlan callModel callBody callBound (JudgeRead.ioPost httpPost) decode c facts h

/-- Concrete `IO` shadow step binding a cancel-parameterized `httpPost` hook (passing `HttpPlan.cancelNone`). -/
def ioShadowStepC {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (httpPost : String → String → String → UInt32 → UInt32 → IO String)
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts) : IO (Option (String × Decoded)) :=
  ioShadowStep callPlan callModel callBody callBound
    (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone) decode c facts

/-- `ioShadowStepC` delegates directly to `ioShadowStep` with `HttpPlan.cancelNone`. -/
theorem ioShadowStepC_eq {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (httpPost : String → String → String → UInt32 → UInt32 → IO String)
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts) :
    ioShadowStepC callPlan callModel callBody callBound httpPost decode c facts =
      ioShadowStep callPlan callModel callBody callBound
        (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone) decode c facts := rfl

/-- When `callPlan` returns `none`, `ioShadowStepC` makes no HTTP call and returns `pure none`. -/
theorem ioShadowStepC_none {Call Decoded Facts : Type}
    (callPlan : Option String → String → Bool → UInt32 → Facts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (httpPost : String → String → String → UInt32 → UInt32 → IO String)
    (decode : Option LeanJson.Compat.Json → Decoded)
    (c : Config) (facts : Facts)
    (h : callPlan c.shadowModel c.key c.trail.isSome c.bound facts = none) :
    ioShadowStepC callPlan callModel callBody callBound httpPost decode c facts = pure none :=
  ioShadowStep_none callPlan callModel callBody callBound _ decode c facts h

/-- Concrete `IO` `askWith` binding `JudgeRead.ioPost httpPost` and `IO.FS.createDirAll`. -/
def ioAskWith {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (httpPost : String → String → String → UInt32 → IO String)
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (appendDurable : String → ByteArray → IO Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat) :
    IO VbmOrchestrator.Event :=
  askWithTrailM (JudgeRead.ioPost httpPost) callPlan callModel callBody callBound
    decodeShadow mkShadowFacts decodedOf mkRoundFacts trailOf sha256
    IO.FS.createDirAll appendDurable combine c task round fb spent

/-- `ioAskWith` delegates directly to `askWithTrailM` with `JudgeRead.ioPost httpPost` and `IO.FS.createDirAll`. -/
theorem ioAskWith_eq {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (httpPost : String → String → String → UInt32 → IO String)
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (appendDurable : String → ByteArray → IO Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat) :
    ioAskWith httpPost callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
      mkRoundFacts trailOf sha256 appendDurable combine c task round fb spent =
      askWithTrailM (JudgeRead.ioPost httpPost) callPlan callModel callBody callBound
        decodeShadow mkShadowFacts decodedOf mkRoundFacts trailOf sha256
        IO.FS.createDirAll appendDurable combine c task round fb spent := rfl

/-- When `c.bound = 0` or `c.key = ""` and `c.trail = none` and `callPlan` returns `none`, `ioAskWith` makes
no HTTP call and no trail write, deciding with `combine (orchJudgmentsOfReply none) (decodedOf none)`. -/
theorem ioAskWith_no_call_no_trail {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (httpPost : String → String → String → UInt32 → IO String)
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (appendDurable : String → ByteArray → IO Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat)
    (hb : c.bound = 0 ∨ c.key = "") (ht : c.trail = none)
    (hs : callPlan c.shadowModel c.key c.trail.isSome c.bound (mkShadowFacts task fb.text round spent) = none) :
    ioAskWith httpPost callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
      mkRoundFacts trailOf sha256 appendDurable combine c task round fb spent =
      (do
        let replyC ← pure (none : Option LeanJson.Compat.Json)
        let js := orchJudgmentsOfReply replyC
        let shadow ← pure (none : Option (String × ShadowDecoded))
        let event := combine js (decodedOf shadow)
        let _ ← (trailWrites none (trailOf (mkRoundFacts c.taskId round fb.kind spent
          (sha256 (orchCallInput c.bound c.model c.key task fb.text round spent).2))
          c.thresholds js (usageOfReply replyC) shadow event)).forM fun (t, parent, lines) =>
            lines.forM fun line => appendTrailLineM IO.FS.createDirAll appendDurable t parent line
        pure (.judged event)) := by
  have hBody : (orchCallInput c.bound c.model c.key task fb.text round spent).1 = none := by
    rcases hb with hb0 | hk0
    · rw [hb0]; exact (orchCallInput_none c.model c.key task fb.text round spent).1
    · rw [hk0]; simp [orchCallInput, orchBodyOf, orchCallOf, callOf, JudgeRead.requestFor]
  simp only [ioAskWith, askWithTrailM, askWithM, hBody, ht,
    shadowStepM_none callPlan callModel callBody callBound (JudgeRead.ioPost httpPost) decodeShadow c _ hs]
  rfl

/-- Concrete `IO` `askWith` binding a cancel-parameterized `httpPost` hook (passing `HttpPlan.cancelNone`) and `IO.FS.createDirAll`. -/
def ioAskWithC {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (httpPost : String → String → String → UInt32 → UInt32 → IO String)
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (appendDurable : String → ByteArray → IO Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat) :
    IO VbmOrchestrator.Event :=
  ioAskWith (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone)
    callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf mkRoundFacts
    trailOf sha256 appendDurable combine c task round fb spent

/-- `ioAskWithC` delegates directly to `ioAskWith` with `HttpPlan.cancelNone`. -/
theorem ioAskWithC_eq {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (httpPost : String → String → String → UInt32 → UInt32 → IO String)
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (appendDurable : String → ByteArray → IO Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat) :
    ioAskWithC httpPost callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
      mkRoundFacts trailOf sha256 appendDurable combine c task round fb spent =
      ioAskWith (fun url key body timeoutMs => httpPost url key body timeoutMs HttpPlan.cancelNone)
        callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf mkRoundFacts
        trailOf sha256 appendDurable combine c task round fb spent := rfl

/-- When `c.bound = 0` or `c.key = ""` and `c.trail = none` and `callPlan` returns `none`, `ioAskWithC` makes
no HTTP call and no trail write, deciding with `combine (orchJudgmentsOfReply none) (decodedOf none)`. -/
theorem ioAskWithC_no_call_no_trail {Call ShadowDecoded ShadowFacts RoundFacts : Type}
    (httpPost : String → String → String → UInt32 → UInt32 → IO String)
    (callPlan : Option String → String → Bool → UInt32 → ShadowFacts → Option Call)
    (callModel : Call → String) (callBody : Call → String) (callBound : Call → UInt32)
    (decodeShadow : Option LeanJson.Compat.Json → ShadowDecoded)
    (mkShadowFacts : String → String → Nat → Nat → ShadowFacts)
    (decodedOf : Option (String × ShadowDecoded) → ShadowDecoded)
    (mkRoundFacts : String → Nat → VbmWork.Kind → Nat → String → RoundFacts)
    (trailOf : RoundFacts → Option Judge.Thresholds → List (String × Judge.Judgment) → JudgeRun.Usage →
      Option (String × ShadowDecoded) → VbmOrchestrator.JudgeAnswer → List LeanJson.Compat.Json)
    (sha256 : String → String)
    (appendDurable : String → ByteArray → IO Unit)
    (combine : List (String × Judge.Judgment) → ShadowDecoded → VbmOrchestrator.JudgeAnswer)
    (c : Config) (task : String) (round : Nat) (fb : VbmOrchestrator.Feedback) (spent : Nat)
    (hb : c.bound = 0 ∨ c.key = "") (ht : c.trail = none)
    (hs : callPlan c.shadowModel c.key c.trail.isSome c.bound (mkShadowFacts task fb.text round spent) = none) :
    ioAskWithC httpPost callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
      mkRoundFacts trailOf sha256 appendDurable combine c task round fb spent =
      (do
        let replyC ← pure (none : Option LeanJson.Compat.Json)
        let js := orchJudgmentsOfReply replyC
        let shadow ← pure (none : Option (String × ShadowDecoded))
        let event := combine js (decodedOf shadow)
        let _ ← (trailWrites none (trailOf (mkRoundFacts c.taskId round fb.kind spent
          (sha256 (orchCallInput c.bound c.model c.key task fb.text round spent).2))
          c.thresholds js (usageOfReply replyC) shadow event)).forM fun (t, parent, lines) =>
            lines.forM fun line => appendTrailLineM IO.FS.createDirAll appendDurable t parent line
        pure (.judged event)) :=
  ioAskWith_no_call_no_trail _ callPlan callModel callBody callBound decodeShadow mkShadowFacts decodedOf
    mkRoundFacts trailOf sha256 appendDurable combine c task round fb spent hb ht hs

/-- Concrete `IO` `readProfile` binding `IO.getEnv` and `JudgeRead.ioReadText?`. -/
def ioReadProfile : IO (Option LeanJson.Compat.Json) :=
  readProfileLiftM IO.getEnv JudgeRead.ioReadText?

/-- `ioReadProfile` delegates directly to `readProfileLiftM IO.getEnv JudgeRead.ioReadText?`. -/
theorem ioReadProfile_eq :
    ioReadProfile = readProfileLiftM IO.getEnv JudgeRead.ioReadText? := rfl

/-- Concrete `IO` `configFromEnv` binding `JudgeRead.ioConfig`, `IO.getEnv`, `JudgeRead.ioReadText?`, and `JudgeRead.ioTrailPath`. -/
def ioConfigFromEnv
    (modelOfProfile : Option LeanJson.Compat.Json → Option String)
    (thresholdsOfProfile : Option LeanJson.Compat.Json → Option Judge.Thresholds)
    (taskId : String) : IO Config :=
  configFromEnvLiftM JudgeRead.ioConfig IO.getEnv JudgeRead.ioReadText? JudgeRead.ioTrailPath
    modelOfProfile thresholdsOfProfile taskId

/-- `ioConfigFromEnv` delegates directly to `configFromEnvLiftM` with `JudgeRead` ports and `IO.getEnv`. -/
theorem ioConfigFromEnv_eq
    (modelOfProfile : Option LeanJson.Compat.Json → Option String)
    (thresholdsOfProfile : Option LeanJson.Compat.Json → Option Judge.Thresholds)
    (taskId : String) :
    ioConfigFromEnv modelOfProfile thresholdsOfProfile taskId =
      configFromEnvLiftM JudgeRead.ioConfig IO.getEnv JudgeRead.ioReadText? JudgeRead.ioTrailPath
        modelOfProfile thresholdsOfProfile taskId := rfl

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
example : Id.run (shadowStepM (m := Id) (fun _ _ _ _ _ => (none : Option Nat)) (fun _ => "m") (fun _ => "b") (fun _ => 1)
    (fun _ _ _ _ => .error "unused") (fun _ => ())
    { model := "m", url := "u", key := "", bound := 0 } ()) = none := rfl
example : Id.run (shadowStepM (m := Id) (fun _ _ _ _ _ => some (42 : Nat)) (fun _ => "m") (fun _ => "b") (fun _ => 1)
    (fun _ _ _ _ => .error "err") (fun o => o.isSome)
    { model := "m", url := "u", key := "", bound := 0 } ()) = some ("m", false) := rfl
example : Id.run (askWithM (m := Id) (fun _ _ _ _ => .error "unused")
    (fun _ _ _ _ _ => (none : Option Nat)) (fun _ => "m") (fun _ => "b") (fun _ => 1)
    (fun _ => false) (fun _ _ _ _ => ()) (fun _ => false) (fun _ _ _ _ _ => ())
    (fun _ _ _ _ _ _ => []) (fun s => s) (fun _ _ _ => ())
    (fun _ _ => .progressing)
    { model := "m", url := "u", key := "", bound := 0 } "t" 1 (.checks "x") 0) =
    .judged .progressing := rfl
example : appendTrailLineM (m := Except String) (fun _ => pure ()) (fun _ _ => pure ())
    "/tmp/trail.jsonl" (System.FilePath.mk "/tmp") ByteArray.empty = pure () :=
  appendTrailLineM_ok _ _ _
example : appendTrailLineM (m := Except String) (fun _ => throw "mkdir failed") (fun _ _ => pure ())
    "/tmp/trail.jsonl" (System.FilePath.mk "/tmp") ByteArray.empty = pure () :=
  appendTrailLineM_err_dir "mkdir failed" _ _ _ _
example : appendTrailLineM (m := Except String) (fun _ => pure ()) (fun _ _ => throw "write failed")
    "/tmp/trail.jsonl" (System.FilePath.mk "/tmp") ByteArray.empty = pure () :=
  appendTrailLineM_err_append "write failed" _ _ _
example : Id.run (readProfileM (m := Id) (fun _ => none) (fun _ => none)) = none := rfl
example : (Id.run (configFromEnvM (m := Id) (pure ⟨"m", "u", "k", 5000⟩) (fun _ => none) (fun _ => none)
    (pure "/t") (fun _ => none) (fun _ => none) "id")).bound = 5000 := rfl
example : askWithTrailM (m := Except String) (ε := String)
    (fun _ _ _ _ => pure (.error "unused"))
    (fun _ _ _ _ _ => (none : Option Nat)) (fun _ => "m") (fun _ => "b") (fun _ => 1)
    (fun _ => false) (fun _ _ _ _ => ()) (fun _ => false) (fun _ _ _ _ _ => ())
    (fun _ _ _ _ _ _ => []) (fun s => s) (fun _ => pure ()) (fun _ _ => pure ())
    (fun _ _ => .progressing)
    { model := "m", url := "u", key := "", bound := 0 } "t" 1 (.checks "x") 0 =
    pure (.judged .progressing) :=
  askWithTrailM_no_call_no_trail _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (.inl rfl) rfl rfl
example : readProfileLiftM (m := Except String) (base := Id) (fun _ => none) (fun _ => pure none) = pure none :=
  readProfileLiftM_none (m := Except String) (base := Id) (fun _ => none)
example : (configFromEnvLiftM (m := Except String) (base := Id)
    (pure ⟨"m", "u", "k", 5000⟩) (fun _ => none) (fun _ => pure none) (pure "/t")
    (fun _ => none) (fun _ => none) "id").map Config.bound = pure 5000 := by
  rw [configFromEnvLiftM_no_profile]; rfl

example :
    let hp : String → String → String → UInt32 → IO String := fun _ _ _ _ => pure "{}"
    let cp : Option String → String → Bool → UInt32 → Unit → Option Nat := fun _ _ _ _ _ => none
    let cfg : Config := { model := "m", url := "u", key := "", bound := 0 }
    ioShadowStep cp (fun _ => "m") (fun _ => "b") (fun _ => 1) hp (fun _ => ()) cfg () = pure none ∧
    ioAskWith hp (fun _ _ _ _ _ => (none : Option Nat)) (fun _ => "m") (fun _ => "b") (fun _ => 1)
      (fun _ => false) (fun _ _ _ _ => ()) (fun _ => false) (fun _ _ _ _ _ => ())
      (fun _ _ _ _ _ _ => []) (fun s => s) (fun _ _ => pure ())
      (fun _ _ => .progressing) cfg "t" 1 (.checks "x") 0 =
      askWithTrailM (JudgeRead.ioPost hp) (fun _ _ _ _ _ => (none : Option Nat))
        (fun _ => "m") (fun _ => "b") (fun _ => 1)
        (fun _ => false) (fun _ _ _ _ => ()) (fun _ => false) (fun _ _ _ _ _ => ())
        (fun _ _ _ _ _ _ => []) (fun s => s) IO.FS.createDirAll (fun _ _ => pure ())
        (fun _ _ => .progressing) cfg "t" 1 (.checks "x") 0 ∧
    ioReadProfile = readProfileLiftM IO.getEnv JudgeRead.ioReadText? ∧
    ioConfigFromEnv (fun _ => none) (fun _ => none) "id" =
      configFromEnvLiftM JudgeRead.ioConfig IO.getEnv JudgeRead.ioReadText? JudgeRead.ioTrailPath
        (fun _ => none) (fun _ => none) "id" :=
  ⟨ioShadowStep_none _ _ _ _ _ _ _ _ rfl,
   ioAskWith_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _,
   ioReadProfile_eq,
   ioConfigFromEnv_eq _ _ _⟩

example (hpc : String → String → String → UInt32 → UInt32 → IO String) :
    let cp : Option String → String → Bool → UInt32 → Unit → Option Nat := fun _ _ _ _ _ => none
    let cfg : Config := { model := "m", url := "u", key := "", bound := 0 }
    ioShadowStepC cp (fun _ => "m") (fun _ => "b") (fun _ => 1) hpc (fun _ => ()) cfg () = pure none ∧
    ioAskWithC hpc (fun _ _ _ _ _ => (none : Option Nat)) (fun _ => "m") (fun _ => "b") (fun _ => 1)
      (fun _ => false) (fun _ _ _ _ => ()) (fun _ => false) (fun _ _ _ _ _ => ())
      (fun _ _ _ _ _ _ => []) (fun s => s) (fun _ _ => pure ())
      (fun _ _ => .progressing) cfg "t" 1 (.checks "x") 0 =
      ioAskWith (fun url key body timeoutMs => hpc url key body timeoutMs HttpPlan.cancelNone)
        (fun _ _ _ _ _ => (none : Option Nat)) (fun _ => "m") (fun _ => "b") (fun _ => 1)
        (fun _ => false) (fun _ _ _ _ => ()) (fun _ => false) (fun _ _ _ _ _ => ())
        (fun _ _ _ _ _ _ => []) (fun s => s) (fun _ _ => pure ())
        (fun _ _ => .progressing) cfg "t" 1 (.checks "x") 0 :=
  ⟨ioShadowStepC_none _ _ _ _ _ _ _ _ rfl,
   ioAskWithC_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _⟩

end JudgeSteps
end LungSpec
