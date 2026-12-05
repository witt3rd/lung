import LeanJson.Compat
import LungSpec.CallProgress
import LungSpec.ChatRequest
import LungSpec.CopilotLogin
import LungSpec.JudgeSteps
import LungSpec.JudgeRead
import LungSpec.WireReply
/-! # LlmWatch: watched model-call orchestration over effect ports (`LungSpec.CallProgress`)

`Lung.Llm` used to hold the monadic orchestration of `judgeMoment`, `watch`, `chatRawWatched`, `chatReplyWatched`, and
`chatReplyW`. Each is moved here over pure effect ports so `impl/Lung/Llm.lean` only binds OS/substrate I/O:

* `judgeCallOf` and `judgeMomentM`: build the judge request from `JudgeRead.Config`, `CallProgress.obsOf`, and
  `CallProgress.stateOf`, send through the judge port when a deadline and key are present, record one typed
  `CallProgress.Record`, and return `CallProgress.isResend`.
* `WatchStep`, `watchStepM`, and `watchM`: compute `CallProgress.dueWait`, wait for the task or timer, check completion,
  ask the judge at due moments, and cancel on `stuck` or increment `asked` on `wait`.
* `RawStep`, `chatRawWatchedStepM`, and `chatRawWatchedM`: run one watched raw attempt, record latency samples on success,
  handle transient failures via `CallProgress.onFailure`, and resume on `stuck`.
* `ReplyStep`, `chatReplyWatchedStepM`, and `chatReplyWatchedM`: decode the raw reply and resume on `"empty reply"` via
  `CallProgress.onDecodeError`.
* `chatReplyWM`: dispatch via `CallProgress.dispatch` on `LUNG_CALL_PROGRESS`.
* `judgeMomentProgressM`: unpack `(bytes, connected, status)` from a typed progress-snapshot port (used by `Lung.Llm.judgeMoment`).
* `chatRawCopilotAttemptM`, `chatRawCopilotM`, and `chatRawM`: machine-wide breaker check, direct vs. Copilot
  profile routing, exchange-refusal wrapping, and single 401/Authorization-header bearer refresh (`ChatRequest.retryBearer`),
  plus `chatRawWithProgressM` (selects watched vs. plain HTTP ports and wraps `getBearer`/`postCopilot` with `tryCatch`).

Pure over monadic ports: no `IO`, no `Std.Internal.UV.Timer`, no `Task`, no C externs. -/
namespace LungSpec
namespace LlmWatch
open LeanJson.Compat

/-- **The judge HTTP call for a watched moment**, or `none` when `cfg.deadline` is `none`, `0`, or `cfg.key` is empty. -/
def judgeCallOf (cfg : JudgeRead.Config) (st : Json) : Option (UInt32 × String) :=
  cfg.deadline.bind fun b => JudgeSteps.callOf b cfg.model cfg.key st CallProgress.questions

theorem judgeCallOf_none_deadline (cfg : JudgeRead.Config) (st : Json) (h : cfg.deadline = none) :
    judgeCallOf cfg st = none := by
  simp [judgeCallOf, h]

theorem judgeCallOf_none_zero (model url key : String) (st : Json) :
    judgeCallOf ⟨model, url, key, 0⟩ st = none := by
  have hle : ({ model, url, key, timeoutMs := 0 } : JudgeRead.Config).timeoutMs ≤ JudgeRun.maxDeadlineMs := by
    change 0 ≤ JudgeRun.maxDeadlineMs; decide
  have hd : ({ model, url, key, timeoutMs := 0 } : JudgeRead.Config).deadline = some 0 :=
    JudgeRead.configOf_deadline_fits ⟨model, url, key, 0⟩ hle
  simp [judgeCallOf, hd, JudgeSteps.callOf, JudgeSteps.callBound]

theorem judgeCallOf_none_key (model url : String) (t : Nat) (st : Json) :
    judgeCallOf ⟨model, url, "", t⟩ st = none := by
  cases hd : ({ model, url, key := "", timeoutMs := t } : JudgeRead.Config).deadline with
  | none => simp [judgeCallOf, hd]
  | some b => simp [judgeCallOf, hd, JudgeSteps.callOf, JudgeRead.requestFor]

theorem judgeCallOf_some (model url key : String) (t : Nat) (ht : t ≤ JudgeRun.maxDeadlineMs)
    (hb : (t.toUInt32 == 0) = false) (hk : key ≠ "") (st : Json) :
    judgeCallOf ⟨model, url, key, t⟩ st =
      some (t.toUInt32, JudgeRun.requestBody (JudgeRun.requestOf model st CallProgress.questions)) := by
  have hd : ({ model, url, key, timeoutMs := t } : JudgeRead.Config).deadline = some t.toUInt32 :=
    JudgeRead.configOf_deadline_fits ⟨model, url, key, t⟩ ht
  simp [judgeCallOf, hd, JudgeSteps.callOf_some t.toUInt32 hb model key st CallProgress.questions hk]

private theorem isResend_none_false (sess : CallProgress.Session) :
    CallProgress.isResend
      (CallProgress.move sess
        (.judged (CallProgress.answerOf Judge.Thresholds.default
          (JudgeSteps.judgmentsOfReply none CallProgress.questions)))) = false := by
  have hfail :
      OrchJudge.judgmentOf (JudgeSteps.judgmentsOfReply none CallProgress.questions) CallProgress.key = .failed := by
    decide +kernel
  have hwait :
      CallProgress.answerOf Judge.Thresholds.default (JudgeSteps.judgmentsOfReply none CallProgress.questions) =
        .unavailable := by
    simp [CallProgress.answerOf, hfail, Judge.decide1]
  rw [hwait]
  rfl

/-- **One moment of a watched call with a typed `CallProgress.Obs`**: ask the judge the spec's question about
`obs`, write one typed record, and return whether to resend (`CallProgress.isResend`). An unreachable judge or missing
deadline/key waits (`false`). -/
def judgeMomentObsM {m : Type → Type} [Monad m]
    (readConfig : m JudgeRead.Config)
    (readLatencies : m (List CallProgress.Sample))
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (obs : CallProgress.Obs) (asked : Nat) (sess : CallProgress.Session) : m Bool := do
  let cfg ← readConfig
  let st := CallProgress.stateOf obs (← readLatencies)
  let reply ← match judgeCallOf cfg st with
    | none => pure none
    | some (b', body) => sendJudge cfg.url cfg.key b' body
  let js := JudgeSteps.judgmentsOfReply reply CallProgress.questions
  let t := Judge.Thresholds.default
  appendRecord (← readTrailPath) (CallProgress.recordOf t obs asked js sess).toJson
  pure (CallProgress.isResend (CallProgress.move sess (.judged (CallProgress.answerOf t js))))

/-- **One moment of a watched call with live `HttpProgress` counters**: reads `(bytes, connected, status)` from
`readProgress`, builds `CallProgress.obsOfLive`, and delegates to `judgeMomentObsM`. -/
def judgeMomentLiveM {m : Type → Type} [Monad m]
    (readConfig : m JudgeRead.Config)
    (readLatencies : m (List CallProgress.Sample))
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (readProgress : m (Nat × Bool × Option Nat))
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) : m Bool := do
  let (bytes, connected, status) ← readProgress
  let obs := CallProgress.obsOfLive since bytes connected status reqBytes kind
  judgeMomentObsM readConfig readLatencies sendJudge readTrailPath appendRecord obs asked sess

/-- **One moment of a watched call from a typed progress snapshot**: reads `α` via `readProgress`, projects
`(bytes, connected, status)` with `unpack`, and delegates to `judgeMomentLiveM`. -/
def judgeMomentProgressM {m : Type → Type} [Monad m] {α : Type}
    (readConfig : m JudgeRead.Config)
    (readLatencies : m (List CallProgress.Sample))
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (readProgress : m α) (unpack : α → Nat × Bool × Option Nat)
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) : m Bool :=
  judgeMomentLiveM readConfig readLatencies sendJudge readTrailPath appendRecord
    (do let snap ← readProgress; pure (unpack snap))
    since reqBytes kind asked sess

/-- **One moment of a watched call**: ask the judge the spec's question about the observation, write one typed record,
and return whether to resend (`CallProgress.isResend`). An unreachable judge or missing deadline/key waits (`false`). -/
def judgeMomentM {m : Type → Type} [Monad m]
    (readConfig : m JudgeRead.Config)
    (readLatencies : m (List CallProgress.Sample))
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) : m Bool :=
  judgeMomentObsM readConfig readLatencies sendJudge readTrailPath appendRecord
    (CallProgress.obsOf since reqBytes kind) asked sess

/-- When `cfg.deadline = none`, `judgeMomentObsM` makes no HTTP call and returns `false` (fail toward waiting). -/
theorem judgeMomentObsM_no_deadline {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config) (h : cfg.deadline = none)
    (hist : List CallProgress.Sample)
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (trail : String) (appendRecord : String → Json → m Unit)
    (obs : CallProgress.Obs) (asked : Nat) (sess : CallProgress.Session) :
    judgeMomentObsM (pure cfg) (pure hist) sendJudge (pure trail) appendRecord obs asked sess =
      (do
        let js := JudgeSteps.judgmentsOfReply none CallProgress.questions
        appendRecord trail (CallProgress.recordOf Judge.Thresholds.default obs asked js sess).toJson
        pure false) := by
  simp [judgeMomentObsM, judgeCallOf_none_deadline cfg _ h, isResend_none_false]

/-- When `sendJudge` returns `none` (unreachable), `judgeMomentObsM` returns `false` (fail toward waiting). -/
theorem judgeMomentObsM_unreachable {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config) (hist : List CallProgress.Sample)
    (trail : String) (appendRecord : String → Json → m Unit)
    (obs : CallProgress.Obs) (asked : Nat) (sess : CallProgress.Session) :
    judgeMomentObsM (pure cfg) (pure hist) (fun _ _ _ _ => pure none) (pure trail) appendRecord obs asked sess =
      (do
        let js := JudgeSteps.judgmentsOfReply none CallProgress.questions
        appendRecord trail (CallProgress.recordOf Judge.Thresholds.default obs asked js sess).toJson
        pure false) := by
  cases hc : judgeCallOf cfg (CallProgress.stateOf obs hist) <;>
    simp [judgeMomentObsM, hc, isResend_none_false]

/-- When `cfg.deadline = none`, `judgeMomentLiveM` reads progress, makes no HTTP call, and returns `false`. -/
theorem judgeMomentLiveM_no_deadline {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config) (h : cfg.deadline = none)
    (hist : List CallProgress.Sample)
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (trail : String) (appendRecord : String → Json → m Unit)
    (bytes : Nat) (connected : Bool) (status : Option Nat)
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) :
    judgeMomentLiveM (pure cfg) (pure hist) sendJudge (pure trail) appendRecord
        (pure (bytes, connected, status)) since reqBytes kind asked sess =
      (do
        let obs := CallProgress.obsOfLive since bytes connected status reqBytes kind
        let js := JudgeSteps.judgmentsOfReply none CallProgress.questions
        appendRecord trail (CallProgress.recordOf Judge.Thresholds.default obs asked js sess).toJson
        pure false) := by
  simp [judgeMomentLiveM, judgeMomentObsM_no_deadline cfg h]

/-- When `sendJudge` returns `none` (unreachable), `judgeMomentLiveM` returns `false` (fail toward waiting). -/
theorem judgeMomentLiveM_unreachable {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config) (hist : List CallProgress.Sample)
    (trail : String) (appendRecord : String → Json → m Unit)
    (bytes : Nat) (connected : Bool) (status : Option Nat)
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) :
    judgeMomentLiveM (pure cfg) (pure hist) (fun _ _ _ _ => pure none) (pure trail) appendRecord
        (pure (bytes, connected, status)) since reqBytes kind asked sess =
      (do
        let obs := CallProgress.obsOfLive since bytes connected status reqBytes kind
        let js := JudgeSteps.judgmentsOfReply none CallProgress.questions
        appendRecord trail (CallProgress.recordOf Judge.Thresholds.default obs asked js sess).toJson
        pure false) := by
  simp [judgeMomentLiveM, judgeMomentObsM_unreachable]

/-- `judgeMomentProgressM` reduces to `judgeMomentLiveM` over the unpacked snapshot. -/
theorem judgeMomentProgressM_eq {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (readConfig : m JudgeRead.Config)
    (readLatencies : m (List CallProgress.Sample))
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (snap : α) (unpack : α → Nat × Bool × Option Nat)
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) :
    judgeMomentProgressM readConfig readLatencies sendJudge readTrailPath appendRecord
        (pure snap) unpack since reqBytes kind asked sess =
      judgeMomentLiveM readConfig readLatencies sendJudge readTrailPath appendRecord
        (pure (unpack snap)) since reqBytes kind asked sess := by
  simp [judgeMomentProgressM]

/-- When `cfg.deadline = none`, `judgeMomentProgressM` reads progress, makes no HTTP call, and returns `false`. -/
theorem judgeMomentProgressM_no_deadline {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (cfg : JudgeRead.Config) (h : cfg.deadline = none)
    (hist : List CallProgress.Sample)
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (trail : String) (appendRecord : String → Json → m Unit)
    (snap : α) (unpack : α → Nat × Bool × Option Nat)
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) :
    judgeMomentProgressM (pure cfg) (pure hist) sendJudge (pure trail) appendRecord
        (pure snap) unpack since reqBytes kind asked sess =
      (do
        let (bytes, connected, status) := unpack snap
        let obs := CallProgress.obsOfLive since bytes connected status reqBytes kind
        let js := JudgeSteps.judgmentsOfReply none CallProgress.questions
        appendRecord trail (CallProgress.recordOf Judge.Thresholds.default obs asked js sess).toJson
        pure false) := by
  rw [judgeMomentProgressM_eq]
  exact judgeMomentLiveM_no_deadline cfg h hist sendJudge trail appendRecord
    (unpack snap).1 (unpack snap).2.1 (unpack snap).2.2 since reqBytes kind asked sess

/-- When `sendJudge` returns `none` (unreachable), `judgeMomentProgressM` returns `false` (fail toward waiting). -/
theorem judgeMomentProgressM_unreachable {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (cfg : JudgeRead.Config) (hist : List CallProgress.Sample)
    (trail : String) (appendRecord : String → Json → m Unit)
    (snap : α) (unpack : α → Nat × Bool × Option Nat)
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) :
    judgeMomentProgressM (pure cfg) (pure hist) (fun _ _ _ _ => pure none) (pure trail) appendRecord
        (pure snap) unpack since reqBytes kind asked sess =
      (do
        let (bytes, connected, status) := unpack snap
        let obs := CallProgress.obsOfLive since bytes connected status reqBytes kind
        let js := JudgeSteps.judgmentsOfReply none CallProgress.questions
        appendRecord trail (CallProgress.recordOf Judge.Thresholds.default obs asked js sess).toJson
        pure false) := by
  rw [judgeMomentProgressM_eq]
  exact judgeMomentLiveM_unreachable cfg hist trail appendRecord
    (unpack snap).1 (unpack snap).2.1 (unpack snap).2.2 since reqBytes kind asked sess

/-- When `cfg.deadline = none`, `judgeMomentM` makes no HTTP call and returns `false` (fail toward waiting). -/
theorem judgeMomentM_no_deadline {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config) (h : cfg.deadline = none)
    (hist : List CallProgress.Sample)
    (sendJudge : String → String → UInt32 → String → m (Option Json))
    (trail : String) (appendRecord : String → Json → m Unit)
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) :
    judgeMomentM (pure cfg) (pure hist) sendJudge (pure trail) appendRecord since reqBytes kind asked sess =
      (do
        let obs := CallProgress.obsOf since reqBytes kind
        let js := JudgeSteps.judgmentsOfReply none CallProgress.questions
        appendRecord trail (CallProgress.recordOf Judge.Thresholds.default obs asked js sess).toJson
        pure false) :=
  judgeMomentObsM_no_deadline cfg h hist sendJudge trail appendRecord (CallProgress.obsOf since reqBytes kind) asked sess

/-- When `sendJudge` returns `none` (unreachable), `judgeMomentM` returns `false` (fail toward waiting). -/
theorem judgeMomentM_unreachable {m : Type → Type} [Monad m] [LawfulMonad m]
    (cfg : JudgeRead.Config) (hist : List CallProgress.Sample)
    (trail : String) (appendRecord : String → Json → m Unit)
    (since reqBytes : Nat) (kind : CallProgress.Kind) (asked : Nat) (sess : CallProgress.Session) :
    judgeMomentM (pure cfg) (pure hist) (fun _ _ _ _ => pure none) (pure trail) appendRecord since reqBytes kind asked sess =
      (do
        let obs := CallProgress.obsOf since reqBytes kind
        let js := JudgeSteps.judgmentsOfReply none CallProgress.questions
        appendRecord trail (CallProgress.recordOf Judge.Thresholds.default obs asked js sess).toJson
        pure false) :=
  judgeMomentObsM_unreachable cfg hist trail appendRecord (CallProgress.obsOf since reqBytes kind) asked sess

/-- One step of `watchM`: either finish with `some r` (completed) or `none` (abandoned on `stuck`), or continue with `asked`. -/
inductive WatchStep (α : Type) where
  | finish (res : Option α)
  | again (asked : Nat)
  deriving DecidableEq, Repr

/-- **One step of watching an outstanding call** at `CallProgress.dueWait`. -/
def watchStepM {m : Type → Type} [Monad m] {α : Type}
    (monoMsNow : m Nat)
    (waitTask : m α)
    (waitUntil : Nat → m Bool)
    (hasFinished : m Bool)
    (judge : Nat → Nat → m Bool)
    (cancelTask : m Unit)
    (hist : List CallProgress.Sample) (kind : CallProgress.Kind) (t0 asked : Nat) :
    m (WatchStep α) := do
  let since := (← monoMsNow) - t0
  match CallProgress.dueWait hist kind asked since with
  | none => pure (.finish (some (← waitTask)))
  | some (some dt) =>
    if ← waitUntil dt then pure (.finish (some (← waitTask)))
    else pure (.again asked)
  | some none =>
    if ← hasFinished then pure (.finish (some (← waitTask)))
    else if ← judge since asked then
      if ← hasFinished then pure (.finish (some (← waitTask)))
      else
        cancelTask
        pure (.finish none)
    else pure (.again (asked + 1))

/-- **Watch loop** over `watchStepM`: repeats until `watchStepM` finishes. -/
partial def watchM {m : Type → Type} [Monad m] {α : Type}
    (monoMsNow : m Nat)
    (waitTask : m α)
    (waitUntil : Nat → m Bool)
    (hasFinished : m Bool)
    (judge : Nat → Nat → m Bool)
    (cancelTask : m Unit)
    (hist : List CallProgress.Sample) (kind : CallProgress.Kind) (t0 asked : Nat) :
    m (Option α) := do
  match ← watchStepM monoMsNow waitTask waitUntil hasFinished judge cancelTask hist kind t0 asked with
  | .finish res => pure res
  | .again asked' => watchM monoMsNow waitTask waitUntil hasFinished judge cancelTask hist kind t0 asked'

theorem watchStepM_empty {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (now : Nat) (waitTask : m α) (waitUntil : Nat → m Bool) (hasFinished : m Bool)
    (judge : Nat → Nat → m Bool) (cancelTask : m Unit)
    (hist : List CallProgress.Sample) (kind : CallProgress.Kind) (t0 asked : Nat)
    (he : CallProgress.similar kind hist = []) :
    watchStepM (pure now) waitTask waitUntil hasFinished judge cancelTask hist kind t0 asked =
      (do let r ← waitTask; pure (.finish (some r))) := by
  simp [watchStepM, CallProgress.dueWait_empty hist kind asked (now - t0) he]

theorem watchStepM_wait_done {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (now : Nat) (waitTask : m α) (hasFinished : m Bool)
    (judge : Nat → Nat → m Bool) (cancelTask : m Unit)
    (hist : List CallProgress.Sample) (kind : CallProgress.Kind) (t0 asked dt : Nat)
    (hd : CallProgress.dueWait hist kind asked (now - t0) = some (some dt)) :
    watchStepM (pure now) waitTask (fun _ => pure true) hasFinished judge cancelTask hist kind t0 asked =
      (do let r ← waitTask; pure (.finish (some r))) := by
  simp [watchStepM, hd]

theorem watchStepM_wait_again {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (now : Nat) (waitTask : m α) (hasFinished : m Bool)
    (judge : Nat → Nat → m Bool) (cancelTask : m Unit)
    (hist : List CallProgress.Sample) (kind : CallProgress.Kind) (t0 asked dt : Nat)
    (hd : CallProgress.dueWait hist kind asked (now - t0) = some (some dt)) :
    watchStepM (pure now) waitTask (fun _ => pure false) hasFinished judge cancelTask hist kind t0 asked =
      pure (.again asked) := by
  simp [watchStepM, hd]

theorem watchStepM_due_finished {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (now : Nat) (waitTask : m α) (waitUntil : Nat → m Bool)
    (judge : Nat → Nat → m Bool) (cancelTask : m Unit)
    (hist : List CallProgress.Sample) (kind : CallProgress.Kind) (t0 asked : Nat)
    (hd : CallProgress.dueWait hist kind asked (now - t0) = some none) :
    watchStepM (pure now) waitTask waitUntil (pure true) judge cancelTask hist kind t0 asked =
      (do let r ← waitTask; pure (.finish (some r))) := by
  simp [watchStepM, hd]

theorem watchStepM_due_judge_wait {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (now : Nat) (waitTask : m α) (waitUntil : Nat → m Bool) (cancelTask : m Unit)
    (hist : List CallProgress.Sample) (kind : CallProgress.Kind) (t0 asked : Nat)
    (hd : CallProgress.dueWait hist kind asked (now - t0) = some none) :
    watchStepM (pure now) waitTask waitUntil (pure false) (fun _ _ => pure false) cancelTask hist kind t0 asked =
      pure (.again (asked + 1)) := by
  simp [watchStepM, hd]

theorem watchStepM_due_judge_stuck {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (now : Nat) (waitTask : m α) (waitUntil : Nat → m Bool) (cancelTask : m Unit)
    (hist : List CallProgress.Sample) (kind : CallProgress.Kind) (t0 asked : Nat)
    (hd : CallProgress.dueWait hist kind asked (now - t0) = some none) :
    watchStepM (pure now) waitTask waitUntil (pure false) (fun _ _ => pure true) cancelTask hist kind t0 asked =
      (do cancelTask; pure (.finish none)) := by
  simp [watchStepM, hd]

/-- Outcome of one watched raw model-call attempt. -/
inductive RawStep (ε : Type) where
  | ok (text : String)
  | retry (sess : CallProgress.Session)
  | fail (err : ε)
  deriving DecidableEq, Repr

/-- **One watched raw model-call attempt**: watch, record latency on success, handle transient failure via
`CallProgress.onFailure`, or resume on `stuck`. -/
def chatRawWatchedStepM {m : Type → Type} [Monad m] {ε : Type}
    (readLatencies : m (List CallProgress.Sample))
    (monoMsNow : m Nat)
    (runWatch : List CallProgress.Sample → CallProgress.Session → Nat → m (Option (Except ε String)))
    (recordSample : CallProgress.Kind → Nat → m Unit)
    (classify : ε → ProviderFailure)
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sleepMs : Nat → m Unit)
    (kind : CallProgress.Kind) (sess : CallProgress.Session) : m (RawStep ε) := do
  let hist ← readLatencies
  let t0 ← monoMsNow
  match ← runWatch hist sess t0 with
  | some (.ok text) =>
    let t1 ← monoMsNow
    recordSample kind (t1 - t0)
    pure (.ok text)
  | some (.error e) =>
    match CallProgress.onFailure sess (classify e) with
    | some (sess', rec, ms) =>
      appendRecord (← readTrailPath) rec
      if ms > 0 then sleepMs ms
      pure (.retry sess')
    | none => pure (.fail e)
  | none => pure (.retry (CallProgress.resume sess))

/-- **Watched raw model-call loop** over `chatRawWatchedStepM`. -/
partial def chatRawWatchedM {m : Type → Type} [Monad m] {ε : Type}
    (readLatencies : m (List CallProgress.Sample))
    (monoMsNow : m Nat)
    (runWatch : List CallProgress.Sample → CallProgress.Session → Nat → m (Option (Except ε String)))
    (recordSample : CallProgress.Kind → Nat → m Unit)
    (classify : ε → ProviderFailure)
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sleepMs : Nat → m Unit)
    (throwErr : ε → m String)
    (kind : CallProgress.Kind) (sess : CallProgress.Session) : m String := do
  match ← chatRawWatchedStepM readLatencies monoMsNow runWatch recordSample classify readTrailPath appendRecord sleepMs kind sess with
  | .ok text => pure text
  | .retry sess' =>
    chatRawWatchedM readLatencies monoMsNow runWatch recordSample classify readTrailPath appendRecord sleepMs throwErr kind sess'
  | .fail e => throwErr e

theorem chatRawWatchedStepM_ok {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (hist : List CallProgress.Sample) (t0 : Nat) (text : String)
    (recordSample : CallProgress.Kind → Nat → m Unit)
    (classify : ε → ProviderFailure) (readTrailPath : m String)
    (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (kind : CallProgress.Kind) (sess : CallProgress.Session) :
    chatRawWatchedStepM (pure hist) (pure t0) (fun _ _ _ => pure (some (.ok text)))
      recordSample classify readTrailPath appendRecord sleepMs kind sess =
      (do recordSample kind 0; pure (.ok text)) := by
  simp [chatRawWatchedStepM]

theorem chatRawWatchedStepM_stuck {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (hist : List CallProgress.Sample) (t0 : Nat)
    (recordSample : CallProgress.Kind → Nat → m Unit)
    (classify : ε → ProviderFailure) (readTrailPath : m String)
    (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (kind : CallProgress.Kind) (sess : CallProgress.Session) :
    chatRawWatchedStepM (pure hist) (pure t0) (fun _ _ _ => pure none)
      recordSample classify readTrailPath appendRecord sleepMs kind sess =
      pure (.retry (CallProgress.resume sess)) := by
  simp [chatRawWatchedStepM]

theorem chatRawWatchedStepM_non_transient {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (hist : List CallProgress.Sample) (t0 : Nat) (e : ε)
    (recordSample : CallProgress.Kind → Nat → m Unit)
    (classify : ε → ProviderFailure) (ht : CallProgress.isTransient (classify e).cls = false)
    (readTrailPath : m String) (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (kind : CallProgress.Kind) (sess : CallProgress.Session) :
    chatRawWatchedStepM (pure hist) (pure t0) (fun _ _ _ => pure (some (.error e)))
      recordSample classify readTrailPath appendRecord sleepMs kind sess =
      pure (.fail e) := by
  simp [chatRawWatchedStepM, CallProgress.onFailure_non_transient sess (classify e) ht]

theorem chatRawWatchedStepM_transient {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (hist : List CallProgress.Sample) (t0 : Nat) (e : ε)
    (recordSample : CallProgress.Kind → Nat → m Unit)
    (classify : ε → ProviderFailure) (ht : CallProgress.isTransient (classify e).cls = true)
    (trail : String) (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (kind : CallProgress.Kind) (sess : CallProgress.Session) :
    chatRawWatchedStepM (pure hist) (pure t0) (fun _ _ _ => pure (some (.error e)))
      recordSample classify (pure trail) appendRecord sleepMs kind sess =
      (do
        let ms := retryDelay sess.transportFailures (classify e)
        appendRecord trail (CallProgress.transportRecord (classify e).cls (CallProgress.resumeTransport sess))
        if ms > 0 then sleepMs ms
        pure (.retry (CallProgress.resumeTransport sess))) := by
  simp [chatRawWatchedStepM, CallProgress.onFailure_transient sess (classify e) ht]

/-- Outcome of one watched reply decode step. -/
inductive ReplyStep where
  | done (res : Except String WireReply.Reply)
  | retry (sess : CallProgress.Session)

/-- **One step of a watched decoded reply**: decode the raw reply; an `"empty reply"` resumes the same session via
`CallProgress.onDecodeError` with audit record and backoff. -/
def chatReplyWatchedStepM {m : Type → Type} [Monad m]
    (runRaw : CallProgress.Session → m String)
    (decode : String → Except String WireReply.Reply)
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sleepMs : Nat → m Unit)
    (sess : CallProgress.Session) : m ReplyStep := do
  let text ← runRaw sess
  match decode text with
  | .ok rep => pure (.done (.ok rep))
  | .error err =>
    match CallProgress.onDecodeError sess err with
    | some (sess', rec, ms) =>
      appendRecord (← readTrailPath) rec
      if ms > 0 then sleepMs ms
      pure (.retry sess')
    | none => pure (.done (.error err))

/-- **Watched decoded reply loop** over `chatReplyWatchedStepM`. -/
partial def chatReplyWatchedM {m : Type → Type} [Monad m]
    (runRaw : CallProgress.Session → m String)
    (decode : String → Except String WireReply.Reply)
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sleepMs : Nat → m Unit)
    (sess : CallProgress.Session) : m (Except String WireReply.Reply) := do
  match ← chatReplyWatchedStepM runRaw decode readTrailPath appendRecord sleepMs sess with
  | .done res => pure res
  | .retry sess' => chatReplyWatchedM runRaw decode readTrailPath appendRecord sleepMs sess'

theorem chatReplyWatchedStepM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (text : String) (rep : WireReply.Reply)
    (decode : String → Except String WireReply.Reply) (hd : decode text = .ok rep)
    (readTrailPath : m String) (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (sess : CallProgress.Session) :
    chatReplyWatchedStepM (fun _ => pure text) decode readTrailPath appendRecord sleepMs sess =
      pure (.done (.ok rep)) := by
  simp [chatReplyWatchedStepM, hd]

theorem chatReplyWatchedStepM_empty {m : Type → Type} [Monad m] [LawfulMonad m]
    (text : String) (decode : String → Except String WireReply.Reply) (hd : decode text = .error "empty reply")
    (trail : String) (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (sess : CallProgress.Session) :
    chatReplyWatchedStepM (fun _ => pure text) decode (pure trail) appendRecord sleepMs sess =
      (do
        let ms := retryDelay sess.transportFailures ⟨.output, none⟩
        appendRecord trail (CallProgress.transportRecord .output (CallProgress.resumeTransport sess))
        if ms > 0 then sleepMs ms
        pure (.retry (CallProgress.resumeTransport sess))) := by
  simp [chatReplyWatchedStepM, hd, CallProgress.onDecodeError_empty]

theorem chatReplyWatchedStepM_other_err {m : Type → Type} [Monad m] [LawfulMonad m]
    (text err : String) (decode : String → Except String WireReply.Reply) (hd : decode text = .error err)
    (hne : err ≠ "empty reply")
    (readTrailPath : m String) (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (sess : CallProgress.Session) :
    chatReplyWatchedStepM (fun _ => pure text) decode readTrailPath appendRecord sleepMs sess =
      pure (.done (.error err)) := by
  simp [chatReplyWatchedStepM, hd, CallProgress.onDecodeError_other sess err hne]

/-- **Dispatch between watched and legacy model calls** via `CallProgress.dispatch` on `LUNG_CALL_PROGRESS`. -/
def chatReplyWM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (runWatched : CallProgress.Session → m (Except String WireReply.Reply))
    (runLegacy : UInt32 → m (Except String WireReply.Reply))
    (timeoutMs : UInt32) : m (Except String WireReply.Reply) := do
  match CallProgress.dispatch (← getEnv "LUNG_CALL_PROGRESS") timeoutMs with
  | .ok sess => runWatched sess
  | .error deadline => runLegacy deadline

theorem chatReplyWM_on {m : Type → Type} [Monad m] [LawfulMonad m]
    (runWatched : CallProgress.Session → m (Except String WireReply.Reply))
    (runLegacy : UInt32 → m (Except String WireReply.Reply))
    (timeoutMs : UInt32) :
    chatReplyWM (fun _ => pure (some "1")) runWatched runLegacy timeoutMs =
      runWatched CallProgress.Session.initial := by
  simp [chatReplyWM, CallProgress.dispatch_on]

theorem chatReplyWM_off {m : Type → Type} [Monad m] [LawfulMonad m]
    (v : Option String) (hv : v ≠ some "1")
    (runWatched : CallProgress.Session → m (Except String WireReply.Reply))
    (runLegacy : UInt32 → m (Except String WireReply.Reply))
    (timeoutMs : UInt32) :
    chatReplyWM (fun _ => pure v) runWatched runLegacy timeoutMs =
      runLegacy (CallProgress.bound false timeoutMs) := by
  simp [chatReplyWM, CallProgress.dispatch_off v timeoutMs hv]


/-- **One Copilot-profile raw call attempt**: resolve the bearer and API base for `prof` (forcing a mint when
`force = true`), map any exchange failure to `WireError.exchangeRefusal`, post to `ChatRequest.chatUrl b` with
`CopilotLogin.requestHeaders agentInit`, and pass any HTTP error to `onErr`. -/
def chatRawCopilotAttemptM {m : Type → Type} [Monad m] {ε : Type}
    (getBearer : String → Bool → m (Except String (String × String)))
    (postCopilot : String → String → String → m (Except ε String))
    (throwMsg : String → m String)
    (prof : String) (agentInit force : Bool)
    (onErr : ε → m String) : m String := do
  match ← getBearer prof force with
  | .error why => throwMsg (WireError.exchangeRefusal why)
  | .ok (tok, b) =>
    match ← postCopilot (ChatRequest.chatUrl b) tok (CopilotLogin.requestHeaders agentInit) with
    | .ok res => pure res
    | .error e => onErr e

/-- **Copilot-profile raw call with single 401 refresh**: try with `force = false`; on a failure where
`ChatRequest.retryBearer` returns `some ()`, refresh once with `force = true` and never loop. -/
def chatRawCopilotM {m : Type → Type} [Monad m] {ε : Type}
    (getBearer : String → Bool → m (Except String (String × String)))
    (postCopilot : String → String → String → m (Except ε String))
    (errText : ε → String)
    (throwMsg : String → m String)
    (throwErr : ε → m String)
    (prof : String) (agentInit : Bool) : m String :=
  chatRawCopilotAttemptM getBearer postCopilot throwMsg prof agentInit false fun e =>
    match ChatRequest.retryBearer (errText e) with
    | some () => chatRawCopilotAttemptM getBearer postCopilot throwMsg prof agentInit true throwErr
    | none => throwErr e

/-- **One raw chat-completions call**: check the machine-wide call breaker first (`WireError.breakerRefusal` on
refusal, never retried), then dispatch to direct `postDirect` (`cp = none`) or `chatRawCopilotM` (`cp = some prof`). -/
def chatRawM {m : Type → Type} [Monad m] {ε : Type}
    (checkBreaker : m (Except String Unit))
    (postDirect : String → String → m String)
    (getBearer : String → Bool → m (Except String (String × String)))
    (postCopilot : String → String → String → m (Except ε String))
    (errText : ε → String)
    (throwMsg : String → m String)
    (throwErr : ε → m String)
    (cp : Option String) (base key : String) (agentInit : Bool) : m String := do
  match ← checkBreaker with
  | .error why => throwMsg (WireError.breakerRefusal why)
  | .ok () =>
    match cp with
    | none => postDirect (ChatRequest.chatUrl base) key
    | some prof => chatRawCopilotM getBearer postCopilot errText throwMsg throwErr prof agentInit

theorem chatRawM_breaker_refused {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (why : String)
    (postDirect : String → String → m String)
    (getBearer : String → Bool → m (Except String (String × String)))
    (postCopilot : String → String → String → m (Except ε String))
    (errText : ε → String) (throwMsg : String → m String) (throwErr : ε → m String)
    (cp : Option String) (base key : String) (agentInit : Bool) :
    chatRawM (pure (.error why)) postDirect getBearer postCopilot errText throwMsg throwErr cp base key agentInit =
      throwMsg (WireError.breakerRefusal why) := by
  simp [chatRawM]

theorem chatRawM_direct {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (postDirect : String → String → m String)
    (getBearer : String → Bool → m (Except String (String × String)))
    (postCopilot : String → String → String → m (Except ε String))
    (errText : ε → String) (throwMsg : String → m String) (throwErr : ε → m String)
    (base key : String) (agentInit : Bool) :
    chatRawM (pure (.ok ())) postDirect getBearer postCopilot errText throwMsg throwErr none base key agentInit =
      postDirect (ChatRequest.chatUrl base) key := by
  simp [chatRawM]

theorem chatRawM_copilot {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (postDirect : String → String → m String)
    (getBearer : String → Bool → m (Except String (String × String)))
    (postCopilot : String → String → String → m (Except ε String))
    (errText : ε → String) (throwMsg : String → m String) (throwErr : ε → m String)
    (prof base key : String) (agentInit : Bool) :
    chatRawM (pure (.ok ())) postDirect getBearer postCopilot errText throwMsg throwErr (some prof) base key agentInit =
      chatRawCopilotM getBearer postCopilot errText throwMsg throwErr prof agentInit := by
  simp [chatRawM]

theorem chatRawCopilotAttemptM_exchange_refused {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (why : String)
    (postCopilot : String → String → String → m (Except ε String))
    (throwMsg : String → m String) (prof : String) (agentInit force : Bool) (onErr : ε → m String) :
    chatRawCopilotAttemptM (fun _ _ => pure (.error why)) postCopilot throwMsg prof agentInit force onErr =
      throwMsg (WireError.exchangeRefusal why) := by
  simp [chatRawCopilotAttemptM]

theorem chatRawCopilotM_ok {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (tok b res : String) (prof : String) (agentInit : Bool)
    (postCopilot : String → String → String → m (Except ε String))
    (hp : postCopilot (ChatRequest.chatUrl b) tok (CopilotLogin.requestHeaders agentInit) = pure (.ok res))
    (errText : ε → String) (throwMsg : String → m String) (throwErr : ε → m String) :
    chatRawCopilotM (fun _ _ => pure (.ok (tok, b))) postCopilot errText throwMsg throwErr prof agentInit =
      pure res := by
  simp [chatRawCopilotM, chatRawCopilotAttemptM, hp]

theorem chatRawCopilotM_no_retry {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (tok b : String) (e : ε) (prof : String) (agentInit : Bool)
    (postCopilot : String → String → String → m (Except ε String))
    (hp : postCopilot (ChatRequest.chatUrl b) tok (CopilotLogin.requestHeaders agentInit) = pure (.error e))
    (errText : ε → String) (hr : ChatRequest.retryBearer (errText e) = none)
    (throwMsg : String → m String) (throwErr : ε → m String) :
    chatRawCopilotM (fun _ _ => pure (.ok (tok, b))) postCopilot errText throwMsg throwErr prof agentInit =
      throwErr e := by
  simp [chatRawCopilotM, chatRawCopilotAttemptM, hp, hr]

theorem chatRawCopilotM_no_retry_quota {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (tok b : String) (e : ε) (prof : String) (agentInit : Bool)
    (postCopilot : String → String → String → m (Except ε String))
    (hp : postCopilot (ChatRequest.chatUrl b) tok (CopilotLogin.requestHeaders agentInit) = pure (.error e))
    (errText : ε → String) (hq : (WireError.classify (errText e)).1.cls = .quota)
    (throwMsg : String → m String) (throwErr : ε → m String) :
    chatRawCopilotM (fun _ _ => pure (.ok (tok, b))) postCopilot errText throwMsg throwErr prof agentInit =
      throwErr e :=
  chatRawCopilotM_no_retry tok b e prof agentInit postCopilot hp errText
    (ChatRequest.retryBearer_quota (errText e) hq) throwMsg throwErr

theorem chatRawCopilotM_retry_once {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (tok b : String) (e : ε) (prof : String) (agentInit : Bool)
    (getBearer : String → Bool → m (Except String (String × String)))
    (hb : getBearer prof false = pure (.ok (tok, b)))
    (postCopilot : String → String → String → m (Except ε String))
    (hp : postCopilot (ChatRequest.chatUrl b) tok (CopilotLogin.requestHeaders agentInit) = pure (.error e))
    (errText : ε → String) (hr : ChatRequest.retryBearer (errText e) = some ())
    (throwMsg : String → m String) (throwErr : ε → m String) :
    chatRawCopilotM getBearer postCopilot errText throwMsg throwErr prof agentInit =
      chatRawCopilotAttemptM getBearer postCopilot throwMsg prof agentInit true throwErr := by
  simp [chatRawCopilotM, chatRawCopilotAttemptM, hb, hp, hr]

/-- **Raw chat-completions call with progress-port selection and `tryCatch` error wrapping**:
selects `postPlain` vs. `postWatched` and `reqPlain` vs. `reqWatched` from `progress : Option P`, wraps
`mintBearer` and the Copilot HTTP request with `tryCatch`, and delegates to `chatRawM`. -/
def chatRawWithProgressM {m : Type → Type} {ε P : Type} [Monad m] [MonadExcept ε m] [ToString ε]
    (checkBreaker : m (Except String Unit))
    (postPlain : String → String → m String)
    (postWatched : String → String → P → m String)
    (mintBearer : String → Bool → m (String × String))
    (reqPlain : String → String → String → m String)
    (reqWatched : String → String → String → P → m String)
    (throwMsg : String → m String)
    (cp : Option String) (base key : String) (agentInit : Bool) (progress : Option P) : m String :=
  chatRawM
    checkBreaker
    (fun url k => match progress with
      | none => postPlain url k
      | some p => postWatched url k p)
    (fun prof force =>
      tryCatch (do pure (.ok (← mintBearer prof force)))
        (fun e => pure (.error (toString e))))
    (fun url tok hdrs =>
      tryCatch (do
        let res ← match progress with
          | none => reqPlain url tok hdrs
          | some p => reqWatched url tok hdrs p
        pure (.ok res))
        (fun e => pure (.error e)))
    toString
    throwMsg
    throw
    cp base key agentInit

theorem chatRawWithProgressM_breaker_refused {m : Type → Type} {ε P : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (why : String)
    (postPlain : String → String → m String) (postWatched : String → String → P → m String)
    (mintBearer : String → Bool → m (String × String))
    (reqPlain : String → String → String → m String) (reqWatched : String → String → String → P → m String)
    (throwMsg : String → m String)
    (cp : Option String) (base key : String) (agentInit : Bool) (progress : Option P) :
    chatRawWithProgressM (pure (.error why)) postPlain postWatched mintBearer reqPlain reqWatched
        throwMsg cp base key agentInit progress =
      throwMsg (WireError.breakerRefusal why) :=
  chatRawM_breaker_refused why _ _ _ toString throwMsg throw cp base key agentInit

theorem chatRawWithProgressM_direct_plain {m : Type → Type} {ε P : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (postPlain : String → String → m String) (postWatched : String → String → P → m String)
    (mintBearer : String → Bool → m (String × String))
    (reqPlain : String → String → String → m String) (reqWatched : String → String → String → P → m String)
    (throwMsg : String → m String)
    (base key : String) (agentInit : Bool) :
    chatRawWithProgressM (pure (.ok ())) postPlain postWatched mintBearer reqPlain reqWatched
        throwMsg none base key agentInit (none : Option P) =
      postPlain (ChatRequest.chatUrl base) key := by
  simp [chatRawWithProgressM, chatRawM_direct]

theorem chatRawWithProgressM_direct_watched {m : Type → Type} {ε P : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (postPlain : String → String → m String) (postWatched : String → String → P → m String)
    (mintBearer : String → Bool → m (String × String))
    (reqPlain : String → String → String → m String) (reqWatched : String → String → String → P → m String)
    (throwMsg : String → m String)
    (base key : String) (agentInit : Bool) (p : P) :
    chatRawWithProgressM (pure (.ok ())) postPlain postWatched mintBearer reqPlain reqWatched
        throwMsg none base key agentInit (some p) =
      postWatched (ChatRequest.chatUrl base) key p := by
  simp [chatRawWithProgressM, chatRawM_direct]

theorem chatRawWithProgressM_copilot_ok {m : Type → Type} {ε P : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (postPlain : String → String → m String) (postWatched : String → String → P → m String)
    (mintBearer : String → Bool → m (String × String))
    (reqPlain : String → String → String → m String) (reqWatched : String → String → String → P → m String)
    (throwMsg : String → m String)
    (prof base key tok b res : String) (agentInit : Bool)
    (hmint : tryCatch (Except.ok <$> mintBearer prof false) (fun e => pure (.error (toString e))) =
      (pure (.ok (tok, b)) : m (Except String (String × String))))
    (hreq : tryCatch (Except.ok <$> reqPlain (ChatRequest.chatUrl b) tok (CopilotLogin.requestHeaders agentInit))
        (fun e => pure (.error e)) =
      (pure (.ok res) : m (Except ε String))) :
    chatRawWithProgressM (pure (.ok ())) postPlain postWatched mintBearer reqPlain reqWatched
        throwMsg (some prof) base key agentInit (none : Option P) =
      pure res := by
  simp [chatRawWithProgressM, chatRawM_copilot, chatRawCopilotM, chatRawCopilotAttemptM,
    bind_pure_comp, hmint, hreq]

theorem chatRawWithProgressM_copilot_exchange_refused {m : Type → Type} {ε P : Type}
    [Monad m] [LawfulMonad m] [MonadExcept ε m] [ToString ε]
    (postPlain : String → String → m String) (postWatched : String → String → P → m String)
    (mintBearer : String → Bool → m (String × String))
    (reqPlain : String → String → String → m String) (reqWatched : String → String → String → P → m String)
    (throwMsg : String → m String)
    (prof base key : String) (why : String) (agentInit : Bool) (progress : Option P)
    (hmint : tryCatch (Except.ok <$> mintBearer prof false) (fun e => pure (.error (toString e))) =
      (pure (.error why) : m (Except String (String × String)))) :
    chatRawWithProgressM (pure (.ok ())) postPlain postWatched mintBearer reqPlain reqWatched
        throwMsg (some prof) base key agentInit progress =
      throwMsg (WireError.exchangeRefusal why) := by
  simp [chatRawWithProgressM, chatRawM_copilot, chatRawCopilotM, chatRawCopilotAttemptM,
    bind_pure_comp, hmint]

/-! ## Non-vacuity witnesses -/

example : judgeCallOf ⟨"m", "u", "k", 4294967296⟩ (Json.mkObj []) = none :=
  judgeCallOf_none_deadline ⟨"m", "u", "k", 4294967296⟩ (Json.mkObj []) (by decide)

example : judgeCallOf ⟨"m", "u", "k", 0⟩ (Json.mkObj []) = none :=
  judgeCallOf_none_zero "m" "u" "k" (Json.mkObj [])

example : judgeCallOf ⟨"m", "u", "", 5000⟩ (Json.mkObj []) = none :=
  judgeCallOf_none_key "m" "u" 5000 (Json.mkObj [])

example : (judgeCallOf ⟨"m", "u", "k", 5000⟩ (Json.mkObj [])).isSome = true := by
  rw [judgeCallOf_some "m" "u" "k" 5000 (by decide) (by decide) (by decide)]; rfl

example : Id.run (judgeMomentM (m := Id) (pure ⟨"m", "u", "k", 0⟩) (pure [])
    (fun _ _ _ _ => none) (pure "/t") (fun _ _ => ()) 100 10 .turn 0 CallProgress.Session.initial) = false := by
  decide +kernel

example : Id.run (judgeMomentLiveM (m := Id) (pure ⟨"m", "u", "k", 0⟩) (pure [])
    (fun _ _ _ _ => none) (pure "/t") (fun _ _ => ())
    (pure (256, true, some 200)) 100 10 .turn 0 CallProgress.Session.initial) = false := by
  decide +kernel

example : Id.run (judgeMomentProgressM (m := Id) (pure ⟨"m", "u", "k", 0⟩) (pure [])
    (fun _ _ _ _ => none) (pure "/t") (fun _ _ => ())
    (pure (256, true, some 200)) id 100 10 .turn 0 CallProgress.Session.initial) = false := by
  decide +kernel

example : Id.run (watchStepM (m := Id) (pure 100) (pure "ok") (fun _ => false) (pure false)
    (fun _ _ => false) () [] .turn 0 0) = .finish (some "ok") := rfl

example : Id.run (watchStepM (m := Id) (pure 50000) (pure "ok") (fun _ => false) (pure false)
    (fun _ _ => true) () [⟨.turn, 45000⟩] .turn 0 0) = .finish none := by decide

example : Id.run (watchStepM (m := Id) (pure 50000) (pure "ok") (fun _ => false) (pure false)
    (fun _ _ => false) () [⟨.turn, 45000⟩] .turn 0 0) = .again 1 := by decide

example : Id.run (chatRawWatchedStepM (m := Id) (pure []) (pure 10) (fun _ _ _ => pure (some (.ok "hi")))
    (fun _ _ => ()) (fun (_ : String) => ⟨.transport, none⟩) (pure "/t") (fun _ _ => ()) (fun _ => ())
    .turn CallProgress.Session.initial) = .ok "hi" := rfl

example : Id.run (chatRawWatchedStepM (m := Id) (pure []) (pure 10) (fun _ _ _ => pure none)
    (fun _ _ => ()) (fun (_ : String) => ⟨.transport, none⟩) (pure "/t") (fun _ _ => ()) (fun _ => ())
    .turn CallProgress.Session.initial) = .retry (CallProgress.resume CallProgress.Session.initial) := rfl

example : Id.run (chatRawWatchedStepM (m := Id) (pure []) (pure 10) (fun _ _ _ => pure (some (.error "auth")))
    (fun _ _ => ()) (fun (_ : String) => ⟨.auth, none⟩) (pure "/t") (fun _ _ => ()) (fun _ => ())
    .turn CallProgress.Session.initial) = .fail "auth" := rfl

example :
    (match Id.run (chatReplyWatchedStepM (m := Id) (fun _ => pure "raw") (fun _ => .error "empty reply")
        (pure "/t") (fun _ _ => ()) (fun _ => ()) CallProgress.Session.initial) with
    | .retry s => s == CallProgress.resumeTransport CallProgress.Session.initial
    | .done _ => false) = true := by decide

example :
    (match Id.run (chatReplyWatchedStepM (m := Id) (fun _ => pure "raw") (fun _ => .error "bad json")
        (pure "/t") (fun _ _ => ()) (fun _ => ()) CallProgress.Session.initial) with
    | .done (.error "bad json") => true
    | _ => false) = true := rfl

example : Id.run (chatReplyWM (m := Id) (fun _ => pure (some "1"))
    (fun _ => pure (.error "watched")) (fun _ => pure (.error "legacy")) 90000) = .error "watched" := rfl

example : Id.run (chatReplyWM (m := Id) (fun _ => pure none)
    (fun _ => pure (.error "watched")) (fun _ => pure (.error "legacy")) 90000) = .error "legacy" := rfl


example : chatRawM (m := Except String) (pure (.error "cap")) (fun _ _ => .ok "direct")
    (fun _ _ => pure (.ok ("t", "b"))) (fun _ _ _ => .ok (.ok "cp")) id Except.error Except.error
    none "b" "k" false = .error (WireError.breakerRefusal "cap") := rfl

example : chatRawM (m := Except String) (pure (.ok ())) (fun u _ => .ok u)
    (fun _ _ => pure (.ok ("t", "b"))) (fun _ _ _ => .ok (.ok "cp")) id Except.error Except.error
    none "b" "k" false = .ok "b/chat/completions" := rfl

example : chatRawM (m := Except String) (pure (.ok ())) (fun _ _ => .ok "direct")
    (fun _ _ => pure (.error "no login")) (fun _ _ _ => .ok (.ok "cp")) id Except.error Except.error
    (some "work") "b" "k" false = .error (WireError.exchangeRefusal "no login") := rfl

example : chatRawCopilotM (m := Except String) (fun _ _ => pure (.ok ("t", "b")))
    (fun _ _ _ => .ok (.ok "cp-ok")) id Except.error Except.error "work" true = .ok "cp-ok" := rfl

example : chatRawCopilotM (m := Except String) (fun _ _ => pure (.ok ("t", "b")))
    (fun _ _ _ => .ok (.error "lung:http402:-1:no credits")) id Except.error Except.error "work" false =
    .error "lung:http402:-1:no credits" := by
  have hq : (WireError.classify "lung:http402:-1:no credits").1.cls = .quota := by native_decide
  exact chatRawCopilotM_no_retry_quota "t" "b" "lung:http402:-1:no credits" "work" false
    (fun _ _ _ => .ok (.error "lung:http402:-1:no credits")) rfl id hq Except.error Except.error

example : chatRawCopilotM (m := Except String)
    (fun _ force => pure (if force then .ok ("fresh", "b") else .ok ("stale", "b")))
    (fun _ tok _ => if tok == "stale" then .ok (.error "lung:http401:-1:expired") else .ok (.ok "refreshed"))
    id Except.error Except.error "work" false = .ok "refreshed" := by
  have h1 : ChatRequest.retryBearer "lung:http401:-1:expired" = some () := by native_decide
  have h2 :
      chatRawCopilotM (m := Except String)
        (fun _ force => pure (if force then .ok ("fresh", "b") else .ok ("stale", "b")))
        (fun _ tok _ => if tok == "stale" then .ok (.error "lung:http401:-1:expired") else .ok (.ok "refreshed"))
        id Except.error Except.error "work" false =
      chatRawCopilotAttemptM (m := Except String)
        (fun _ force => pure (if force then .ok ("fresh", "b") else .ok ("stale", "b")))
        (fun _ tok _ => if tok == "stale" then .ok (.error "lung:http401:-1:expired") else .ok (.ok "refreshed"))
        Except.error "work" false true Except.error :=
    chatRawCopilotM_retry_once "stale" "b" "lung:http401:-1:expired" "work" false
      (fun _ force => pure (if force then .ok ("fresh", "b") else .ok ("stale", "b"))) rfl
      (fun _ tok _ => if tok == "stale" then .ok (.error "lung:http401:-1:expired") else .ok (.ok "refreshed"))
      rfl id h1 Except.error Except.error
  rw [h2]
  rfl

example : chatRawWithProgressM (m := Except String) (P := Unit) (pure (.error "cap"))
    (fun _ _ => .ok "plain") (fun _ _ _ => .ok "watched")
    (fun _ _ => pure ("t", "b")) (fun _ _ _ => .ok "cp") (fun _ _ _ _ => .ok "cpw")
    Except.error none "b" "k" false none = .error (WireError.breakerRefusal "cap") := rfl

example : chatRawWithProgressM (m := Except String) (P := Unit) (pure (.ok ()))
    (fun u _ => .ok s!"plain:{u}") (fun u _ _ => .ok s!"watched:{u}")
    (fun _ _ => pure ("t", "b")) (fun _ _ _ => .ok "cp") (fun _ _ _ _ => .ok "cpw")
    Except.error none "b" "k" false none = .ok "plain:b/chat/completions" := rfl

example : chatRawWithProgressM (m := Except String) (P := Unit) (pure (.ok ()))
    (fun u _ => .ok s!"plain:{u}") (fun u _ _ => .ok s!"watched:{u}")
    (fun _ _ => pure ("t", "b")) (fun _ _ _ => .ok "cp") (fun _ _ _ _ => .ok "cpw")
    Except.error none "b" "k" false (some ()) = .ok "watched:b/chat/completions" := rfl

example : chatRawWithProgressM (m := Except String) (P := Unit) (pure (.ok ()))
    (fun _ _ => .ok "plain") (fun _ _ _ => .ok "watched")
    (fun _ _ => pure ("t", "b")) (fun _ _ _ => .ok "cp-ok") (fun _ _ _ _ => .ok "cpw-ok")
    Except.error (some "work") "b" "k" true none = .ok "cp-ok" := rfl

example : chatRawWithProgressM (m := Except String) (P := Unit) (pure (.ok ()))
    (fun _ _ => .ok "plain") (fun _ _ _ => .ok "watched")
    (fun _ _ => Except.error "no login") (fun _ _ _ => .ok "cp") (fun _ _ _ _ => .ok "cpw")
    Except.error (some "work") "b" "k" false none = .error (WireError.exchangeRefusal "no login") := rfl

end LlmWatch
end LungSpec
