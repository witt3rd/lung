import LeanJson.Compat
import LungSpec.Actor
import LungSpec.Agent
/-! # RetryPace: unbounded transient-failure retry pacing (caps audit, slice 8a, C10)

Caps audit, slice 8a (C10: `Agent.maxAttempts` 3 in `spec/LungSpec/Agent.lean`):
replaces the fixed 3-attempt retry count with **pacing, not a cap**.

* **The pacing** (`delayMs`, reusing `Agent.jexp` and `Agent.retryDelay`): exponential backoff
  starting at 500 ms and doubling up to 10 s (`jexp`), honouring a provider's `Retry-After`
  up to 120 s (`delayMs_no_retryAfter_ge_500`, `delayMs_no_retryAfter_le`, `delayMs_no_retryAfter_mono`,
  `delayMs_honours_server`, `delayMs_le`).
* **No `maxAttempts` cap** (`State`, `decide`, `step`, `transient_always_retries`, `unbounded_retries`):
  `attemptIdx` is data for pacing only, never a limit. Any transient failure (`rateLimit`,
  `overloaded`, `transport`, `timeout`, `output`) retries at any `attemptIdx` (even past `maxAttempts`).
* **Immediate typed non-retryable stop** (`non_retryable_stops_immediately`, `non_retryable_classes_stop`):
  non-retryable failure classes (`auth`, `quota`, `config`, `refused`, `overflow`, `invalid`,
  `interrupted`, `off`) stop immediately with their `ProviderClass.kind`, regardless of `attemptIdx`.
* **What can end a retry loop** (`Event`, `StopCause`, `handle`, `stop_never_from_attempt_count`):
  only a typed non-retryable provider failure, the money fuse, the wall budget, or the progress
  judge (`CallProgress`); never a retry count.

Pure: no I/O, no clock, no float, no word list. Unwired (`impl/` does not import it yet);
restating `Agent.lean`'s `attempts ≤ maxAttempts` invariants and wiring follow in slice 8b+. -/
namespace LungSpec
namespace RetryPace
open LeanJson.Compat

/-! ## Pacing state and delay schedule -/

/-- Pacing state for a retried call: `attemptIdx` is data for backoff pacing only, never a cap. -/
structure State where
  attemptIdx : Nat := 0
  deriving DecidableEq, Repr

/-- Reset the pacing index after a successful reply. -/
def reset (_s : State) : State := { attemptIdx := 0 }

theorem reset_attemptIdx (s : State) : (reset s).attemptIdx = 0 := rfl

/-- Backoff delay in milliseconds for `attemptIdx` and `f`, reusing `Agent.retryDelay`
(500 ms doubling to 10 s, or `Retry-After` up to 120 s). -/
def delayMs (attemptIdx : Nat) (f : ProviderFailure) : Nat :=
  retryDelay attemptIdx f

theorem delayMs_eq_retryDelay (i : Nat) (f : ProviderFailure) :
    delayMs i f = retryDelay i f := rfl

/-- The server's `Retry-After` deadline is never undercut (up to 120 s). -/
theorem delayMs_honours_server (i : Nat) (f : ProviderFailure) (ms : Nat)
    (h : f.retryAfterMs = some ms) (hc : ms ≤ 120000) : ms ≤ delayMs i f :=
  retryDelay_honours_server i f ms h hc

/-- No retry delay ever exceeds 120 s. -/
theorem delayMs_le (i : Nat) (f : ProviderFailure) : delayMs i f ≤ 120000 :=
  retryDelay_le i f

/-- Without `Retry-After`, `delayMs` equals `jexp attemptIdx`. -/
theorem delayMs_none_eq_jexp (i : Nat) (cls : ProviderClass) :
    delayMs i ⟨cls, none⟩ = jexp i := by
  unfold delayMs retryDelay
  cases cls <;> simp [jexp]

/-- Exponential backoff `jexp` is always at least 500 ms. -/
theorem jexp_ge_500 (i : Nat) : 500 ≤ jexp i := by
  unfold jexp
  have hpow : 1 ≤ 2 ^ (min i 8) := Nat.one_le_pow _ 2 (by decide)
  have hmul : 500 ≤ 500 * 2 ^ (min i 8) := Nat.le_mul_of_pos_right 500 hpow
  exact Nat.le_min.mpr ⟨hmul, by decide⟩

/-- Exponential backoff `jexp` never exceeds 10 s. -/
theorem jexp_le_10000 (i : Nat) : jexp i ≤ 10000 :=
  Nat.min_le_right _ _

/-- Exponential backoff `jexp` is monotone in `attemptIdx`. -/
theorem jexp_mono {i j : Nat} (hij : i ≤ j) : jexp i ≤ jexp j := by
  unfold jexp
  have hmin : min i 8 ≤ min j 8 := by omega
  have hpow : 2 ^ (min i 8) ≤ 2 ^ (min j 8) := Nat.pow_le_pow_right (by decide) hmin
  have hmul : 500 * 2 ^ (min i 8) ≤ 500 * 2 ^ (min j 8) := Nat.mul_le_mul_left 500 hpow
  omega

/-- Without `Retry-After`, `delayMs` is at least 500 ms and at most 10 s. -/
theorem delayMs_no_retryAfter_bounds (i : Nat) (cls : ProviderClass) :
    500 ≤ delayMs i ⟨cls, none⟩ ∧ delayMs i ⟨cls, none⟩ ≤ 10000 := by
  rw [delayMs_none_eq_jexp]
  exact ⟨jexp_ge_500 i, jexp_le_10000 i⟩

/-- Without `Retry-After`, `delayMs` is monotone in `attemptIdx`. -/
theorem delayMs_no_retryAfter_mono {i j : Nat} (hij : i ≤ j) (cls : ProviderClass) :
    delayMs i ⟨cls, none⟩ ≤ delayMs j ⟨cls, none⟩ := by
  rw [delayMs_none_eq_jexp, delayMs_none_eq_jexp]
  exact jexp_mono hij

/-- Non-vacuity witnesses for delay schedule: 500 ms doubling to 10 s, and `Retry-After` up to 120 s. -/
example : delayMs 0 ⟨.transport, none⟩ = 500 := by decide
example : delayMs 1 ⟨.transport, none⟩ = 1000 := by decide
example : delayMs 4 ⟨.transport, none⟩ = 8000 := by decide
example : delayMs 5 ⟨.transport, none⟩ = 10000 := by decide
example : delayMs 100 ⟨.transport, none⟩ = 10000 := by decide
example : delayMs 0 ⟨.rateLimit, some 30000⟩ = 30000 := by decide
example : delayMs 0 ⟨.rateLimit, some 300000⟩ = 120000 := by decide

/-! ## Unbounded transient retry vs immediate non-retryable stop -/

/-- Decision on a classified provider failure: retry after `delayMs` or stop immediately with `kind`. -/
inductive Move where
  | retry (delayMs : Nat)
  | stop (kind : FailureKind)
  deriving DecidableEq, Repr

/-- **Pacing, not a cap**: retryable failures always retry with `delayMs`; non-retryable failures
stop immediately with `f.cls.kind`, regardless of `s.attemptIdx`. -/
def decide (s : State) (f : ProviderFailure) : Move :=
  if f.cls.retryable then .retry (delayMs s.attemptIdx f)
  else .stop f.cls.kind

/-- Advance the pacing index on a retryable failure; leave unchanged on a non-retryable failure. -/
def next (s : State) (f : ProviderFailure) : State :=
  if f.cls.retryable then { attemptIdx := s.attemptIdx + 1 } else s

/-- Combined transition on a classified provider failure. -/
def step (s : State) (f : ProviderFailure) : State × Move :=
  (next s f, decide s f)

/-- **A retryable failure ALWAYS retries, for any `attemptIdx` (no `maxAttempts` cap).** -/
theorem transient_always_retries (s : State) (f : ProviderFailure) (hr : f.cls.retryable = true) :
    decide s f = .retry (delayMs s.attemptIdx f) ∧ (step s f).1.attemptIdx = s.attemptIdx + 1 := by
  simp [decide, step, next, hr]

/-- **Unbounded retries**: at any attempt index `n`, any transient failure retries and never stops. -/
theorem unbounded_retries (n : Nat) (f : ProviderFailure) (hr : f.cls.retryable = true) :
    ∃ ms, decide ⟨n⟩ f = .retry ms :=
  ⟨delayMs n f, (transient_always_retries ⟨n⟩ f hr).1⟩

/-- **A non-retryable failure ALWAYS stops immediately with `f.cls.kind`, at any `attemptIdx`.** -/
theorem non_retryable_stops_immediately (s : State) (f : ProviderFailure) (hnr : f.cls.retryable = false) :
    decide s f = .stop f.cls.kind := by
  simp [decide, hnr]

/-- Exact characterization of `.stop` from `decide`: only non-retryable failures stop. -/
theorem decide_stop_iff (s : State) (f : ProviderFailure) (k : FailureKind) :
    decide s f = .stop k ↔ f.cls.retryable = false ∧ k = f.cls.kind := by
  unfold decide
  cases hr : f.cls.retryable <;> simp [eq_comm]

/-- Exact characterization of `.retry` from `decide`: only retryable failures retry. -/
theorem decide_retry_iff (s : State) (f : ProviderFailure) (ms : Nat) :
    decide s f = .retry ms ↔ f.cls.retryable = true ∧ ms = delayMs s.attemptIdx f := by
  unfold decide
  cases hr : f.cls.retryable <;> simp [eq_comm]

/-- Every retry delay emitted by `decide` respects the 120 s ceiling. -/
theorem decide_retry_delay_le (s : State) (f : ProviderFailure) (ms : Nat)
    (h : decide s f = .retry ms) : ms ≤ 120000 := by
  rw [decide_retry_iff] at h
  rcases h with ⟨_, rfl⟩
  exact delayMs_le s.attemptIdx f

/-- All five named non-retryable classes (`auth`, `quota`, `config`, `refused`, `overflow`) plus
`invalid`, `interrupted`, `off` have `retryable = false` and stop immediately. -/
theorem non_retryable_classes_stop (s : State) (f : ProviderFailure)
    (h : f.cls ∈ [.auth, .quota, .config, .refused, .overflow, .invalid, .interrupted, .off]) :
    decide s f = .stop f.cls.kind := by
  have hnr : f.cls.retryable = false := by
    rcases List.mem_cons.mp h with h | h
    · rw [h]; rfl
    rcases List.mem_cons.mp h with h | h
    · rw [h]; rfl
    rcases List.mem_cons.mp h with h | h
    · rw [h]; rfl
    rcases List.mem_cons.mp h with h | h
    · rw [h]; rfl
    rcases List.mem_cons.mp h with h | h
    · rw [h]; rfl
    rcases List.mem_cons.mp h with h | h
    · rw [h]; rfl
    rcases List.mem_cons.mp h with h | h
    · rw [h]; rfl
    · have h' : f.cls = .off := by
        simpa only [List.mem_singleton] using h
      rw [h']; rfl
  exact non_retryable_stops_immediately s f hnr

/-- Non-vacuity witnesses: transient failures retry even at attempt 100 (> `maxAttempts = 3`);
non-retryable classes (`auth`, `quota`, `config`, `refused`, `overflow`) stop immediately at attempt 0. -/
example : decide ⟨100⟩ ⟨.transport, none⟩ = .retry 10000 := by decide
example : decide ⟨100⟩ ⟨.rateLimit, some 45000⟩ = .retry 45000 := by decide
example : decide ⟨100⟩ ⟨.overloaded, none⟩ = .retry 10000 := by decide
example : decide ⟨100⟩ ⟨.timeout, none⟩ = .retry 10000 := by decide
example : decide ⟨100⟩ ⟨.output, none⟩ = .retry 10000 := by decide
example : decide ⟨0⟩ ⟨.auth, none⟩ = .stop .auth := by decide
example : decide ⟨0⟩ ⟨.quota, none⟩ = .stop .quota := by decide
example : decide ⟨0⟩ ⟨.config, none⟩ = .stop .config := by decide
example : decide ⟨0⟩ ⟨.refused, none⟩ = .stop .contentPolicy := by decide
example : decide ⟨0⟩ ⟨.overflow, none⟩ = .stop .overflow := by decide

/-! ## External termination only (fuse, wall, judge, or non-retryable failure) -/

/-- The only causes that end a retry loop. -/
inductive StopCause where
  | nonRetryable (kind : FailureKind)
  | fuse
  | wall
  | judge
  deriving DecidableEq, Repr

/-- Events observed by the retry loop. -/
inductive Event where
  | failed (f : ProviderFailure)
  | replied
  | fuse
  | wall
  | judgeStop
  deriving DecidableEq, Repr

/-- Outcome of handling one event in the retry loop. -/
inductive Outcome where
  | retry (delayMs : Nat)
  | answered
  | stop (cause : StopCause)
  deriving DecidableEq, Repr

/-- Handle one event in the retry loop. -/
def handle (s : State) : Event → State × Outcome
  | .failed f =>
    match decide s f with
    | .retry ms => (next s f, .retry ms)
    | .stop k => (s, .stop (.nonRetryable k))
  | .replied => (reset s, .answered)
  | .fuse => (s, .stop .fuse)
  | .wall => (s, .stop .wall)
  | .judgeStop => (s, .stop .judge)

/-- **No attempt count ever stops the retry loop**: `.stop` occurs only on a non-retryable failure,
the money fuse, the wall budget, or the progress judge. -/
theorem stop_never_from_attempt_count (s : State) (ev : Event) (c : StopCause) :
    (handle s ev).2 = .stop c ↔
      (∃ f, ev = .failed f ∧ f.cls.retryable = false ∧ c = .nonRetryable f.cls.kind) ∨
      (ev = .fuse ∧ c = .fuse) ∨
      (ev = .wall ∧ c = .wall) ∨
      (ev = .judgeStop ∧ c = .judge) := by
  cases ev with
  | failed f =>
    unfold handle decide
    cases hr : f.cls.retryable
    · cases c with
      | nonRetryable k =>
        simp only [hr, Bool.false_eq_true, ↓reduceIte, Outcome.stop.injEq, StopCause.nonRetryable.injEq,
          Event.failed.injEq, exists_eq_left', true_and, or_false, reduceCtorEq, and_false]
        exact eq_comm
      | fuse => simp [hr]
      | wall => simp [hr]
      | judge => simp [hr]
    · simp [hr]
  | replied => simp [handle]
  | fuse => cases c <;> simp [handle]
  | wall => cases c <;> simp [handle]
  | judgeStop => cases c <;> simp [handle]

/-- Non-vacuity witnesses for `handle`: retryable failure at `attemptIdx = 50` retries;
`replied` resets `attemptIdx`; `fuse` and `judgeStop` stop. -/
example : handle ⟨50⟩ (.failed ⟨.transport, none⟩) = (⟨51⟩, .retry 10000) := by decide
example : handle ⟨50⟩ .replied = (⟨0⟩, .answered) := by decide
example : (handle ⟨50⟩ .fuse).2 = .stop .fuse := by decide
example : (handle ⟨50⟩ .judgeStop).2 = .stop .judge := by decide

/-! ## Typed audit record -/

/-- Typed JSON record of one retry-pace decision for the journal. -/
def recordToJson (s : State) (f : ProviderFailure) : Json :=
  let m := decide s f
  let actionJson : List (String × Json) :=
    match m with
    | .retry ms => [("action", Json.str "retry"), ("delay_ms", (ms : Json))]
    | .stop k => [("action", Json.str "stop"), ("stop_kind", Json.str (reprStr k))]
  Json.mkObj [("retry_pace", Json.mkObj
    ([("attempt_idx", (s.attemptIdx : Json)),
      ("failure_class", Json.str (reprStr f.cls)),
      ("retryable", Json.bool f.cls.retryable),
      ("retry_after_ms", match f.retryAfterMs with | some ms => (ms : Json) | none => Json.null)]
     ++ actionJson))]

/-! ## Handler orchestration over effect ports (`Lung.Llm`, slice 8c C10) -/

/-- Default-off switch `LUNG_RETRY_UNBOUNDED=1`: absent, or any other value, is OFF. -/
def enabledOf (v : Option String) : Bool := if v = some "1" then true else false

theorem enabledOf_none : enabledOf none = false := rfl
example : enabledOf (some "1") = true ∧ enabledOf (some "0") = false := by decide

/-- Handle a classified provider failure under `RetryPace`: if retryable, return
`some (nextState, auditRecord, delayMs)`; if non-retryable, return `none` (stop immediately). -/
def onFailure (s : State) (f : ProviderFailure) : Option (State × Json × Nat) :=
  match step s f with
  | (s', .retry ms) => some (s', recordToJson s f, ms)
  | (_, .stop _) => none

theorem onFailure_transient (s : State) (f : ProviderFailure) (hr : f.cls.retryable = true) :
    onFailure s f = some (next s f, recordToJson s f, delayMs s.attemptIdx f) := by
  simp [onFailure, step, decide, hr]

theorem onFailure_non_transient (s : State) (f : ProviderFailure) (hnr : f.cls.retryable = false) :
    onFailure s f = none := by
  simp [onFailure, step, decide, hnr]

theorem onFailure_delay_le (s : State) (f : ProviderFailure) (s' : State) (rec : Json) (ms : Nat)
    (h : onFailure s f = some (s', rec, ms)) : ms ≤ 120000 := by
  unfold onFailure step decide at h
  cases hr : f.cls.retryable <;> simp [hr] at h
  rcases h with ⟨_, _, rfl⟩
  exact delayMs_le s.attemptIdx f

/-- Handle a reply-decode error under `RetryPace`: `"empty reply"` is a transient `.output` failure
and retries with backoff; any other decode error is not retried (`none`). -/
def onDecodeError (s : State) (err : String) : Option (State × Json × Nat) :=
  if err == "empty reply" then onFailure s ⟨.output, none⟩
  else none

theorem onDecodeError_empty (s : State) :
    onDecodeError s "empty reply" =
      some (next s ⟨.output, none⟩, recordToJson s ⟨.output, none⟩, delayMs s.attemptIdx ⟨.output, none⟩) := by
  simp [onDecodeError, onFailure_transient s ⟨.output, none⟩ (by decide)]

theorem onDecodeError_other (s : State) (err : String) (hne : err ≠ "empty reply") :
    onDecodeError s err = none := by
  simp [onDecodeError, hne]

/-- Outcome of one paced model-call attempt. -/
inductive PacedStep (ε α : Type) where
  | ok (res : Except String α)
  | retry (st : State)
  | fail (err : ε)
  deriving Repr

/-- **One step of a `RetryPace`-paced model call** over effect ports. -/
def chatReplyPacedStepM {m : Type → Type} [Monad m] {ε α : Type}
    (runAttempt : m (Except ε (Except String α)))
    (classify : ε → ProviderFailure)
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sleepMs : Nat → m Unit)
    (st : State) : m (PacedStep ε α) := do
  match ← runAttempt with
  | .ok (.ok rep) => pure (.ok (.ok rep))
  | .ok (.error err) =>
    match onDecodeError st err with
    | some (st', rec, ms) =>
      appendRecord (← readTrailPath) rec
      if ms > 0 then sleepMs ms
      pure (.retry st')
    | none => pure (.ok (.error err))
  | .error e =>
    match onFailure st (classify e) with
    | some (st', rec, ms) =>
      appendRecord (← readTrailPath) rec
      if ms > 0 then sleepMs ms
      pure (.retry st')
    | none => pure (.fail e)

/-- **Unbounded `RetryPace` retry loop** over `chatReplyPacedStepM`. -/
partial def chatReplyPacedM {m : Type → Type} [Monad m] {ε α : Type}
    (runAttempt : m (Except ε (Except String α)))
    (classify : ε → ProviderFailure)
    (readTrailPath : m String)
    (appendRecord : String → Json → m Unit)
    (sleepMs : Nat → m Unit)
    (throwErr : ε → m (Except String α))
    (st : State) : m (Except String α) := do
  match ← chatReplyPacedStepM runAttempt classify readTrailPath appendRecord sleepMs st with
  | .ok res => pure res
  | .retry st' =>
    chatReplyPacedM runAttempt classify readTrailPath appendRecord sleepMs throwErr st'
  | .fail e => throwErr e

/-- **Dispatch between `RetryPace`-paced and direct model calls** via `enabledOf` on `LUNG_RETRY_UNBOUNDED`. -/
def chatReplyPacedDispatchM {m : Type → Type} [Monad m] {α : Type}
    (getEnv : String → m (Option String))
    (runPaced : m (Except String α))
    (runDirect : m (Except String α)) : m (Except String α) := do
  if enabledOf (← getEnv "LUNG_RETRY_UNBOUNDED") then runPaced else runDirect

theorem chatReplyPacedStepM_ok {m : Type → Type} [Monad m] [LawfulMonad m] {ε α : Type}
    (rep : α) (classify : ε → ProviderFailure) (readTrailPath : m String)
    (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit) (st : State) :
    chatReplyPacedStepM (pure (.ok (.ok rep))) classify readTrailPath appendRecord sleepMs st =
      pure (.ok (.ok rep)) := by
  simp [chatReplyPacedStepM]

theorem chatReplyPacedStepM_empty {m : Type → Type} [Monad m] [LawfulMonad m] {ε α : Type}
    (classify : ε → ProviderFailure) (trail : String)
    (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit) (st : State) :
    chatReplyPacedStepM (α := α) (pure (.ok (.error "empty reply"))) classify (pure trail) appendRecord sleepMs st =
      (do
        let ms := delayMs st.attemptIdx ⟨.output, none⟩
        appendRecord trail (recordToJson st ⟨.output, none⟩)
        if ms > 0 then sleepMs ms
        pure (.retry (next st ⟨.output, none⟩))) := by
  simp [chatReplyPacedStepM, onDecodeError_empty]

theorem chatReplyPacedStepM_other_decode_err {m : Type → Type} [Monad m] [LawfulMonad m] {ε α : Type}
    (err : String) (hne : err ≠ "empty reply") (classify : ε → ProviderFailure)
    (readTrailPath : m String) (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (st : State) :
    chatReplyPacedStepM (α := α) (pure (.ok (.error err))) classify readTrailPath appendRecord sleepMs st =
      pure (.ok (.error err)) := by
  simp [chatReplyPacedStepM, onDecodeError_other st err hne]

theorem chatReplyPacedStepM_transient {m : Type → Type} [Monad m] [LawfulMonad m] {ε α : Type}
    (e : ε) (classify : ε → ProviderFailure) (hr : (classify e).cls.retryable = true)
    (trail : String) (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (st : State) :
    chatReplyPacedStepM (α := α) (pure (.error e)) classify (pure trail) appendRecord sleepMs st =
      (do
        let ms := delayMs st.attemptIdx (classify e)
        appendRecord trail (recordToJson st (classify e))
        if ms > 0 then sleepMs ms
        pure (.retry (next st (classify e)))) := by
  simp [chatReplyPacedStepM, onFailure_transient st (classify e) hr]

theorem chatReplyPacedStepM_non_retryable {m : Type → Type} [Monad m] [LawfulMonad m] {ε α : Type}
    (e : ε) (classify : ε → ProviderFailure) (hnr : (classify e).cls.retryable = false)
    (readTrailPath : m String) (appendRecord : String → Json → m Unit) (sleepMs : Nat → m Unit)
    (st : State) :
    chatReplyPacedStepM (α := α) (pure (.error e)) classify readTrailPath appendRecord sleepMs st =
      pure (.fail e) := by
  simp [chatReplyPacedStepM, onFailure_non_transient st (classify e) hnr]

theorem chatReplyPacedDispatchM_on {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (runPaced runDirect : m (Except String α)) :
    chatReplyPacedDispatchM (fun _ => pure (some "1")) runPaced runDirect = runPaced := by
  simp [chatReplyPacedDispatchM, enabledOf]

theorem chatReplyPacedDispatchM_off {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (v : Option String) (hv : v ≠ some "1") (runPaced runDirect : m (Except String α)) :
    chatReplyPacedDispatchM (fun _ => pure v) runPaced runDirect = runDirect := by
  simp [chatReplyPacedDispatchM, enabledOf, hv]

/-- Non-vacuity witnesses for handler orchestration (`RetryPace`). -/
example : (onFailure ⟨100⟩ ⟨.transport, none⟩).isSome = true ∧ onFailure ⟨0⟩ ⟨.auth, none⟩ = none := by decide
example : (onDecodeError ⟨10⟩ "empty reply").isSome = true ∧ onDecodeError ⟨10⟩ "bad json" = none := by decide
example : Id.run (chatReplyPacedStepM (m := Id) (ε := String) (α := Nat)
    (pure (.error "boom")) (fun _ => ⟨.transport, none⟩) (pure "/t") (fun _ _ => ()) (fun _ => ()) ⟨5⟩) =
    .retry ⟨6⟩ := by rfl
example : Id.run (chatReplyPacedStepM (m := Id) (ε := String) (α := Nat)
    (pure (.error "auth")) (fun _ => ⟨.auth, none⟩) (pure "/t") (fun _ _ => ()) (fun _ => ()) ⟨0⟩) =
    .fail "auth" := by rfl
example : Id.run (chatReplyPacedDispatchM (m := Id) (α := Nat)
    (fun _ => pure (some "1")) (pure (.ok 1)) (pure (.ok 2))) = .ok 1 := by rfl
example : Id.run (chatReplyPacedDispatchM (m := Id) (α := Nat)
    (fun _ => pure none) (pure (.ok 1)) (pure (.ok 2))) = .ok 2 := by rfl

end RetryPace
end LungSpec
