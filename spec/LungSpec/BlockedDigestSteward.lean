import LeanJson.Compat
import LungSpec.Addressing
import LungSpec.BlockedDigestWake
import LungSpec.StewardWakes
/-! # LungSpec.BlockedDigestSteward: steward handling and non-looping of `blocked_digest_wake` (I-19), **unwired**

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` yet,
and leaves `StewardRun.lean`, `StewardWakes.lean`, `BlockedDigestWake.lean`, and `PoolQueue.lean` untouched.

Defines how a project steward wake handles incoming `blocked_digest_wake` `pgmq` messages produced by
`LungSpec.BlockedDigestWake` / `Lung.BlockedDigestPort`:
1. **Fail-closed decoding (`decodeBlockedDigestWake`)**: requires `kind = "blocked_digest_wake"`, a valid
   `BlockedDigestWake.WakeHeader`, and a non-empty `recipient`.
2. **Wake-loop prevention (`wakeForSafe`, `isWakeKindWithBlockedDigest`)**: extends `StewardWakes.wakeFor`
   so any `blocked_digest_wake` message (by `kind = "blocked_digest_wake"` or `id` prefix `"blocked-digest:"`)
   yields `none` and can never trigger another `outcome_wake` or `blocked_digest_wake`.
3. **Idempotent handling without chaining (`handleBlockedDigestWake`)**: deduplicates by `WakeHeader.id`
   (`idempotencyKey`) against `seen`, records the digest notice, notifies `recipient` with `replyTo = none`
   when `0 < blockedCount + exhaustedCount`, and optionally posts a delayed `StewardWakes.WakeMessage.timerWake`
   (never a `blocked_digest_wake`, and never a pool submission).

All definitions are pure, total, generic, and free of I/O, clocks, floats, and hardcoded limits.

Proved, each beside a non-vacuity witness:
* `wakeForSafe_encodeWake_none`: `wakeForSafe (BlockedDigestWake.encodeWake w) = none` for every `WakePayload`.
* `wakeForSafe_wakeAsMsg_none`: `wakeForSafe (StewardWakes.wakeAsMsg w) = none` for every `StewardWakes.WakeMessage`.
* `wakeForSafe_blocked_digest_kind_none`: any JSON with `kind = "blocked_digest_wake"` yields `none` even when
  `project` or `reply_to` is present.
* `decodeBlockedDigestWake_encodeWake`: `decodeBlockedDigestWake (BlockedDigestWake.encodeWake w) = .ok ...`
  whenever `w.recipient ≠ ""`.
* `decodeBlockedDigestWake_empty_recipient_refused`: empty `recipient` is refused with `.emptyRecipient`.
* `decodeBlockedDigestWake_wrong_kind_refused`: any message not of kind `"blocked_digest_wake"` is refused
  with `.notBlockedDigestWake`.
* `handle_idempotent`: handling the same `blocked_digest_wake` twice produces no effects on the second arrival.
* `handle_never_chains`: every outbound `Addressing` in `handleBlockedDigestWake` effects has `replyTo = none`.
* `handle_never_loops_wakeForSafe`: every delayed `WakeMessage` emitted by `handleBlockedDigestWake` has
  `wakeForSafe (StewardWakes.wakeAsMsg w) = none` and is a `timerWake` (never a `blocked_digest_wake`).

Not proved: that `pgmq` delivers the message or commits `seen` atomically (the queue/state port contract). -/

namespace LungSpec.BlockedDigestSteward

open LeanJson.Compat
open LungSpec.BlockedDigestWake
open LungSpec.StewardWakes

/-- Typed refusal when decoding an incoming `blocked_digest_wake` message. -/
inductive DecodeError where
  /-- Message `kind` is not `"blocked_digest_wake"`. -/
  | notBlockedDigestWake
  /-- Message is missing required `WakeHeader` fields or has wrong field types. -/
  | invalidHeader
  /-- Decoded `recipient` is empty (fail closed). -/
  | emptyRecipient
  deriving DecidableEq, Repr

/-- Decode and validate an incoming `blocked_digest_wake` `pgmq` JSON message. -/
def decodeBlockedDigestWake (j : Json) : Except DecodeError WakeHeader :=
  if !isBlockedDigestWake j then
    .error .notBlockedDigestWake
  else
    match decodeWakeHeader j with
    | none => .error .invalidHeader
    | some h =>
      if h.recipient.isEmpty then
        .error .emptyRecipient
      else
        .ok h

/-- Extended wake-kind predicate including `"blocked_digest_wake"` alongside `StewardWakes.isWakeKind`. -/
def isWakeKindWithBlockedDigest (k : String) : Bool :=
  StewardWakes.isWakeKind k || k == wakeKind

private def strField (msg : Json) (k : String) : String :=
  match (msg.getObjVal? k).toOption with
  | some (.str s) => s
  | _ => ""

/-- Wake-loop-safe version of `StewardWakes.wakeFor`: any `blocked_digest_wake` (by `kind` or
    `"blocked-digest:"` id prefix) returns `none` in addition to all `StewardWakes.wakeFor` guards. -/
def wakeForSafe (msg : Json) : Option String :=
  let kindStr := strField msg "kind"
  let idStr := strField msg "id"
  if isWakeKindWithBlockedDigest kindStr || idStr.startsWith "blocked-digest:" then
    none
  else
    StewardWakes.wakeFor msg

/-- Context supplied to `handleBlockedDigestWake` (data, never hardcoded). -/
structure WakeContext where
  mode : StewardWakes.Mode
  period : Nat
  now : Nat
  deliberateQuiet : Bool
  deriving DecidableEq, Repr

/-- Typed effects emitted when a steward handles a `blocked_digest_wake`.
    Notice there is no pool-submission constructor and no `blocked_digest_wake` emitter. -/
inductive DigestEffect where
  /-- Record the decoded blocked-digest notice in steward reports/memory. -/
  | recordDigestNotice (header : WakeHeader) (mode : StewardWakes.Mode)
  /-- Deliver a non-chaining notification to `recipient` (`replyTo = none`). -/
  | notifyRecipient (recipient : String) (reportText : String) (addr : Addressing.Addressing)
  /-- Post a delayed successor `StewardWakes.WakeMessage.timerWake` (never a `blocked_digest_wake`). -/
  | postDelayedTimer (wake : StewardWakes.WakeMessage) (delaySeconds : Nat)
  deriving DecidableEq, Repr

/-- Extract the outbound `Addressing` of a `DigestEffect`, if any. -/
def DigestEffect.address? : DigestEffect → Option Addressing.Addressing
  | .recordDigestNotice .. => none
  | .notifyRecipient _ _ addr => some addr
  | .postDelayedTimer w _ => some w.address

/-- Handle one incoming `blocked_digest_wake` JSON message idempotently without looping or chaining. -/
def handleBlockedDigestWake (ctx : WakeContext) (seen : List String) (j : Json) :
    Except DecodeError (List String × List DigestEffect) :=
  match decodeBlockedDigestWake j with
  | .error e => .error e
  | .ok h =>
    if decide (h.id ∈ seen) then
      .ok (seen, [])
    else
      let recordEff := DigestEffect.recordDigestNotice h ctx.mode
      let notifyEffs :=
        if 0 < h.blockedCount + h.exhaustedCount then
          [DigestEffect.notifyRecipient h.recipient h.reportText { to := some h.recipient }]
        else
          []
      let timerEffs :=
        if ctx.deliberateQuiet || ctx.period == 0 then
          []
        else
          [DigestEffect.postDelayedTimer
            (.timerWake h.recipient ctx.period (ctx.now / ctx.period + 1)) ctx.period]
      .ok (h.id :: seen, [recordEff] ++ notifyEffs ++ timerEffs)

/-! ## Theorems -/

/-- **Non-looping for `BlockedDigestWake.encodeWake`**: `wakeForSafe` returns `none` for every encoded
    `WakePayload`, so a `blocked_digest_wake` can never trigger another wake. -/
theorem wakeForSafe_encodeWake_none (w : WakePayload) :
    wakeForSafe (encodeWake w) = none := by
  simp +decide [wakeForSafe, isWakeKindWithBlockedDigest, encodeWake, strField, wakeKind,
    Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
    Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption, pure, Except.pure]

/-- **Non-looping for `StewardWakes.wakeAsMsg`**: `wakeForSafe` also returns `none` for every
    `StewardWakes.WakeMessage`. -/
theorem wakeForSafe_wakeAsMsg_none (w : StewardWakes.WakeMessage) :
    wakeForSafe (StewardWakes.wakeAsMsg w) = none := by
  cases w <;>
    simp +decide [wakeForSafe, isWakeKindWithBlockedDigest, StewardWakes.isWakeKind,
      StewardWakes.wakeAsMsg, strField, Json.mkObj, SMap.ofList, SMap.insert,
      SMap.insertEntry, SMap.empty, Json.getObjVal?, SMap.get?, SMap.lookup,
      Except.toOption, pure, Except.pure]

/-- **Kind-based loop guard**: any JSON object with `"kind" = "blocked_digest_wake"` yields `none`
    under `wakeForSafe`, even when `project` or `reply_to` fields are present. -/
theorem wakeForSafe_blocked_digest_kind_none (msg : Json)
    (hk : strField msg "kind" = wakeKind) :
    wakeForSafe msg = none := by
  simp [wakeForSafe, isWakeKindWithBlockedDigest, hk, wakeKind]

/-- **Header decode round-trip**: `decodeBlockedDigestWake (encodeWake w)` succeeds whenever
    `w.recipient ≠ ""`. -/
theorem decodeBlockedDigestWake_encodeWake (w : WakePayload) (hrec : w.recipient ≠ "") :
    decodeBlockedDigestWake (encodeWake w) =
      .ok
        { id := w.idempotencyKey
          recipient := w.recipient
          fromCursor := w.notice.fromCursor
          toCursor := w.notice.toCursor
          blockedCount := w.notice.blocked.length
          exhaustedCount := w.notice.exhausted.length
          landed := w.notice.landed
          other := w.notice.other
          skipped := w.notice.skipped
          reportText := w.notice.reportText } := by
  have hne : w.recipient.isEmpty = false := by simp [hrec]
  simp [decodeBlockedDigestWake, isBlockedDigestWake_encodeWake, decodeWakeHeader_encodeWake, hne]

/-- **Empty recipient fails closed**: `decodeBlockedDigestWake` refuses an encoded wake with
    `recipient = ""`. -/
theorem decodeBlockedDigestWake_empty_recipient_refused (notice : BlockedDigestNotice) :
    decodeBlockedDigestWake (encodeWake { recipient := "", notice }) = .error .emptyRecipient := by
  simp [decodeBlockedDigestWake, isBlockedDigestWake_encodeWake, decodeWakeHeader_encodeWake]

/-- **Wrong kind fails closed**: any JSON not recognised by `isBlockedDigestWake` is refused with
    `.notBlockedDigestWake`. -/
theorem decodeBlockedDigestWake_wrong_kind_refused (j : Json)
    (hnot : isBlockedDigestWake j = false) :
    decodeBlockedDigestWake j = .error .notBlockedDigestWake := by
  simp [decodeBlockedDigestWake, hnot]

/-- **Idempotent handling**: handling the same valid `blocked_digest_wake` twice produces no effects
    on the second arrival. -/
theorem handle_idempotent (ctx : WakeContext) (seen : List String) (j : Json) (h : WakeHeader)
    (hdec : decodeBlockedDigestWake j = .ok h) (hnew : h.id ∉ seen) :
    ∃ seen1 effs1,
      handleBlockedDigestWake ctx seen j = .ok (seen1, effs1) ∧
      handleBlockedDigestWake ctx seen1 j = .ok (seen1, []) := by
  have h1 : handleBlockedDigestWake ctx seen j =
      .ok (h.id :: seen,
        [DigestEffect.recordDigestNotice h ctx.mode] ++
        (if 0 < h.blockedCount + h.exhaustedCount then
          [DigestEffect.notifyRecipient h.recipient h.reportText { to := some h.recipient }]
        else []) ++
        (if ctx.deliberateQuiet || ctx.period == 0 then []
        else [DigestEffect.postDelayedTimer
          (.timerWake h.recipient ctx.period (ctx.now / ctx.period + 1)) ctx.period])) := by
    simp [handleBlockedDigestWake, hdec, hnew]
  refine ⟨h.id :: seen, _, h1, ?_⟩
  simp [handleBlockedDigestWake, hdec]

/-- **Never chains**: every outbound `Addressing` emitted by `handleBlockedDigestWake` has
    `replyTo = none`. -/
theorem handle_never_chains (ctx : WakeContext) (seen : List String) (j : Json)
    (seen1 : List String) (effs : List DigestEffect)
    (hok : handleBlockedDigestWake ctx seen j = .ok (seen1, effs)) :
    ∀ e ∈ effs, ∀ addr, e.address? = some addr → addr.replyTo = none := by
  intro e he addr ha
  unfold handleBlockedDigestWake at hok
  cases hdec : decodeBlockedDigestWake j with
  | error err => simp [hdec] at hok
  | ok h =>
    simp only [hdec] at hok
    by_cases hmem : h.id ∈ seen
    · simp [hmem] at hok
      obtain ⟨_, rfl⟩ := hok
      cases he
    · simp only [hmem, decide_false, Bool.false_eq_true, ↓reduceIte,
        Except.ok.injEq, Prod.mk.injEq] at hok
      rw [← hok.2] at he
      rcases List.mem_append.1 he with h12 | h3
      · rcases List.mem_append.1 h12 with h1 | h2
        · simp at h1
          subst h1
          simp [DigestEffect.address?] at ha
        · by_cases hcnt : 0 < h.blockedCount + h.exhaustedCount
          · simp [hcnt] at h2
            subst h2
            simp [DigestEffect.address?] at ha
            rw [← ha]
          · simp [hcnt] at h2
      · by_cases hq : ctx.deliberateQuiet || ctx.period == 0
        · simp [hq] at h3
        · simp [hq] at h3
          subst h3
          simp [DigestEffect.address?, WakeMessage.address] at ha
          rw [← ha]

/-- **Never loops via `wakeForSafe`**: any delayed `WakeMessage` emitted by `handleBlockedDigestWake`
    yields `wakeForSafe (StewardWakes.wakeAsMsg w) = none`. -/
theorem handle_never_loops_wakeForSafe (ctx : WakeContext) (seen : List String) (j : Json)
    (seen1 : List String) (effs : List DigestEffect)
    (_hok : handleBlockedDigestWake ctx seen j = .ok (seen1, effs)) :
    ∀ w d, DigestEffect.postDelayedTimer w d ∈ effs → wakeForSafe (StewardWakes.wakeAsMsg w) = none := by
  intro w d _
  exact wakeForSafe_wakeAsMsg_none w

/-! ## Non-vacuity witnesses -/

def sampleNotice : BlockedDigestNotice :=
  { fromCursor := (0, 0)
    toCursor := (2000, 11)
    blocked := []
    exhausted := [⟨12, 3, "item-12", "h1"⟩]
    landed := 1
    other := 0
    skipped := 0
    reportText := "lung pool: 0 blocked, 1 landed since the last look\nexhausted: item-12 (host=h1)" }

def sampleWake : WakePayload :=
  { recipient := "steward:proj", notice := sampleNotice }

def sampleCtx : WakeContext :=
  { mode := .shadow, period := 60, now := 120, deliberateQuiet := false }

/-- Non-vacuity witness for `wakeForSafe_encodeWake_none`, `wakeForSafe_wakeAsMsg_none`, and
    `wakeForSafe_blocked_digest_kind_none`: both `blocked_digest_wake` and `StewardWakes` wakes yield
    `none`, even with `project`/`reply_to` set, whereas a regular work item yields its steward. -/
theorem witness_wakeForSafe_non_looping :
    wakeForSafe (encodeWake sampleWake) = none ∧
    wakeForSafe (StewardWakes.wakeAsMsg (.timerWake "steward:proj" 60 2)) = none ∧
    wakeForSafe (Json.mkObj [("kind", .str "blocked_digest_wake"), ("project", .str "proj"), ("reply_to", .str "steward:proj")]) = none ∧
    wakeForSafe (Json.mkObj [("id", .str "item-1"), ("project", .str "proj")]) = some "steward:proj" := by
  refine ⟨wakeForSafe_encodeWake_none sampleWake, wakeForSafe_wakeAsMsg_none _,
    wakeForSafe_blocked_digest_kind_none _ (by decide +kernel), by decide +kernel⟩

/-- Non-vacuity witness for `decodeBlockedDigestWake_encodeWake`, `decodeBlockedDigestWake_empty_recipient_refused`,
    and `decodeBlockedDigestWake_wrong_kind_refused`. -/
theorem witness_decodeBlockedDigestWake :
    (decodeBlockedDigestWake (encodeWake sampleWake)).isOk = true ∧
    decodeBlockedDigestWake (encodeWake { recipient := "", notice := sampleNotice }) = .error .emptyRecipient ∧
    decodeBlockedDigestWake (Json.mkObj [("kind", .str "outcome_wake")]) = .error .notBlockedDigestWake := by
  refine ⟨?_, decodeBlockedDigestWake_empty_recipient_refused sampleNotice,
    decodeBlockedDigestWake_wrong_kind_refused _ (by decide +kernel)⟩
  rw [decodeBlockedDigestWake_encodeWake sampleWake (by decide)]
  rfl

/-- Non-vacuity witness for `handle_idempotent`, `handle_never_chains`, and `handle_never_loops_wakeForSafe`:
    first delivery records notice, notifies `"steward:proj"` with `replyTo = none`, and posts a delayed
    `timerWake`; second delivery emits no effects. -/
theorem witness_handle_idempotent_and_non_chaining :
    ∃ seen1 effs1,
      handleBlockedDigestWake sampleCtx [] (encodeWake sampleWake) = .ok (seen1, effs1) ∧
      effs1.length = 3 ∧
      handleBlockedDigestWake sampleCtx seen1 (encodeWake sampleWake) = .ok (seen1, []) ∧
      (∀ e ∈ effs1, ∀ addr, e.address? = some addr → addr.replyTo = none) := by
  have hdec : decodeBlockedDigestWake (encodeWake sampleWake) =
      .ok
        { id := sampleWake.idempotencyKey
          recipient := sampleWake.recipient
          fromCursor := sampleWake.notice.fromCursor
          toCursor := sampleWake.notice.toCursor
          blockedCount := sampleWake.notice.blocked.length
          exhaustedCount := sampleWake.notice.exhausted.length
          landed := sampleWake.notice.landed
          other := sampleWake.notice.other
          skipped := sampleWake.notice.skipped
          reportText := sampleWake.notice.reportText } :=
    decodeBlockedDigestWake_encodeWake sampleWake (by decide)
  obtain ⟨seen1, effs1, h1, h2⟩ :=
    handle_idempotent sampleCtx [] (encodeWake sampleWake) _ hdec (by decide)
  have hlen : effs1.length = 3 := by
    have h1' : effs1 =
        [DigestEffect.recordDigestNotice
          { id := sampleWake.idempotencyKey
            recipient := sampleWake.recipient
            fromCursor := sampleWake.notice.fromCursor
            toCursor := sampleWake.notice.toCursor
            blockedCount := sampleWake.notice.blocked.length
            exhaustedCount := sampleWake.notice.exhausted.length
            landed := sampleWake.notice.landed
            other := sampleWake.notice.other
            skipped := sampleWake.notice.skipped
            reportText := sampleWake.notice.reportText } sampleCtx.mode] ++
          [DigestEffect.notifyRecipient sampleWake.recipient sampleWake.notice.reportText
            { to := some sampleWake.recipient }] ++
          [DigestEffect.postDelayedTimer
            (.timerWake sampleWake.recipient sampleCtx.period (sampleCtx.now / sampleCtx.period + 1))
            sampleCtx.period] := by
      simp [handleBlockedDigestWake, hdec, sampleCtx] at h1
      exact h1.2.symm
    rw [h1']
    rfl
  exact ⟨seen1, effs1, h1, hlen, h2, handle_never_chains sampleCtx [] (encodeWake sampleWake) seen1 effs1 h1⟩

end LungSpec.BlockedDigestSteward
