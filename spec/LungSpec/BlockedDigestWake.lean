import LeanJson.Compat
import LungSpec.BlockDigest
import LungSpec.Requeue
import LungSpec.Addressing
import LungSpec.StewardWakes
/-! # LungSpec.BlockedDigestWake: convert the blocked-digest timer into a typed `pgmq` inbox message (I-19), **unwired**

The periodic blocked-digest timer (`lung-queue blocks CURSORFILE --alert CMD`) used a host-local cursor file and an
ad-hoc alert command (`docs/studies/state-db/everything-else.md`, `docs/seed/register-seed.json` I-19). Per decisions
0029 and 0080, every trigger is a typed `pgmq` inbox message and all cursor state lives in Postgres.

This unwired spec defines the pure conversion from a `BlockDigest.Digest` (plus optional exhausted snapshot items
from `BlockDigest.ExhaustedRow`, and optional requeue plans) and a `(atUs, msgId)` cursor into:
* `BlockedDigestNotice`: the typed summary payload carried inside the `pgmq` inbox message (cursor range,
  blocked rows, exhausted snapshot rows, landed/other/skipped counts, and rendered report text);
* `WakePayload`: the typed `pgmq` inbox wake (`blocked_digest_wake`) addressed to `recipient` (the project
  steward or operator inbox) via `Addressing.Addressing` (`to := some recipient`, `replyTo := none`, so a wake
  never chains), with deterministic `idempotencyKey` from `(recipient, fromCursor, toCursor)`;
* `planWake`: the pure decision function that returns `none` (quiet-on-empty) when there are no new blocked
  rows (or all new blocked rows were resubmitted under `Requeue`) AND no exhausted snapshot items, or when
  `recipient` is empty; otherwise returns `some (wake, nextCursor)`.

Proved, each beside a non-vacuity witness:
* `planWake_quiet_when_empty`: when no new blocks need attention and no exhausted snapshot items exist,
  `planWake` returns `none` (quiet-on-empty: no `pgmq` message is enqueued).
* `planWake_cursor_monotone`: whenever `planWake` emits `(wake, nextCursor)`, `BlockDigest.leK cursor nextCursor`
  holds.
* `planWake_idempotent_replay`: re-running `planWake` on the same lines from `nextCursor` (with no exhausted items)
  returns `none` (cursor deduplication prevents duplicate `pgmq` wakes).
* `planWake_same_range_same_key`: two `WakePayload`s for the same `(recipient, fromCursor, toCursor)` have the
  same `idempotencyKey`.
* `wakePayload_never_chains`: every `WakePayload`'s `Addressing` has `to = some recipient` and `replyTo = none`.
* `isBlockedDigestWake_encodeWake`: `encodeWake` sets `kind = "blocked_digest_wake"` so `isBlockedDigestWake`
  recognises it.
* `decodeWakeHeader_encodeWake`: `decodeWakeHeader (encodeWake w)` round-trips the core wake metadata.

Not proved: that `pgmq.send` delivers the message or commits atomically with `steward_cursors` (the `StatePort` /
queue port contract). -/
namespace LungSpec.BlockedDigestWake
open LeanJson.Compat LungSpec.BlockDigest LungSpec.Requeue

/-- Closed kind string for a blocked-digest inbox wake message. -/
def wakeKind : String := "blocked_digest_wake"

/-- Typed summary of newly blocked outcomes and exhausted snapshot items since the previous `(atUs, msgId)` cursor. -/
structure BlockedDigestNotice where
  fromCursor : Nat × Nat
  toCursor : Nat × Nat
  blocked : List BlockDigest.Row
  exhausted : List BlockDigest.ExhaustedRow
  landed : Nat
  other : Nat
  skipped : Nat
  reportText : String
  deriving Repr, DecidableEq

/-- Typed `pgmq` inbox wake message (`blocked_digest_wake`) emitted instead of running `--alert CMD`. -/
structure WakePayload where
  recipient : String
  notice : BlockedDigestNotice
  deriving Repr, DecidableEq

/-- Deterministic idempotency key for `(recipient, fromCursor, toCursor)` so duplicate `pgmq` deliveries collapse. -/
def WakePayload.idempotencyKey (w : WakePayload) : String :=
  s!"blocked-digest:{w.recipient}:{w.notice.fromCursor.1}:{w.notice.fromCursor.2}:{w.notice.toCursor.1}:{w.notice.toCursor.2}"

/-- Inbox addressing of a blocked-digest wake: `to = some recipient`, never `replyTo` (a wake never chains). -/
def WakePayload.address (w : WakePayload) : Addressing.Addressing :=
  { to := some w.recipient }

/-- Whether a `BlockDigest.Digest` + `ExhaustedRow` list (with optional requeue plans) requires waking `recipient`.
    Quiet when `exhausted` is empty AND either `d.blocked` is empty or (when `requeue = true`) every blocked row
    was resubmitted rather than left for a person. -/
def needsWake (requeue : Bool) (d : BlockDigest.Digest) (plans : List Requeue.Plan)
    (exhausted : List BlockDigest.ExhaustedRow) : Bool :=
  !exhausted.isEmpty || (Requeue.exitR requeue d plans == 10)

/-- Build a `WakePayload` and advance cursor `(atUs, msgId)` from `cursor` over outcome `lines` and snapshot
    `exhausted` items. Returns `none` when quiet (nothing needs attention, or `recipient` is empty). -/
def planWake (recipient : String) (cursor : Nat × Nat) (lines : List Json)
    (exhausted : List BlockDigest.ExhaustedRow := []) (requeue : Bool := false)
    (plans : List Requeue.Plan := []) : Option (WakePayload × (Nat × Nat)) :=
  let d := BlockDigest.digest cursor lines
  if recipient.isEmpty || !needsWake requeue d plans exhausted then
    none
  else
    let baseText := Requeue.renderR requeue d plans
    let fullText := BlockDigest.renderWithExhausted baseText exhausted
    let notice : BlockedDigestNotice :=
      { fromCursor := cursor
        toCursor := d.cursor
        blocked := d.blocked
        exhausted := exhausted
        landed := d.landed
        other := d.other
        skipped := d.skipped
        reportText := fullText }
    some ({ recipient, notice }, d.cursor)

/-- Encode one `BlockDigest.Row` summary as JSON for the `pgmq` message body. -/
def encodeBlockedRow (r : BlockDigest.Row) : Json :=
  Json.mkObj
    [ ("msg_id", toJson r.msgId)
    , ("id", .str r.id)
    , ("host", .str r.host)
    , ("outcome", .str r.outcome)
    , ("kind", .str r.kind)
    , ("what", .str r.what)
    , ("rounds", toJson r.rounds)
    , ("calls", toJson r.calls)
    , ("spent_pico", toJson r.spentPico)
    , ("at_us", toJson r.atUs)
    ]

/-- Encode one `BlockDigest.ExhaustedRow` summary as JSON for the `pgmq` message body. -/
def encodeExhaustedRow (r : BlockDigest.ExhaustedRow) : Json :=
  Json.mkObj
    [ ("msg_id", toJson r.msgId)
    , ("gen", toJson r.gen)
    , ("id", .str r.id)
    , ("host", .str r.host)
    ]

/-- Serialize a `WakePayload` into a `pgmq` inbox message JSON object (`kind = "blocked_digest_wake"`). -/
def encodeWake (w : WakePayload) : Json :=
  Json.mkObj
    [ ("id", .str w.idempotencyKey)
    , ("kind", .str wakeKind)
    , ("to", .str w.recipient)
    , ("from_at_us", toJson w.notice.fromCursor.1)
    , ("from_msg_id", toJson w.notice.fromCursor.2)
    , ("to_at_us", toJson w.notice.toCursor.1)
    , ("to_msg_id", toJson w.notice.toCursor.2)
    , ("blocked_count", toJson w.notice.blocked.length)
    , ("exhausted_count", toJson w.notice.exhausted.length)
    , ("landed", toJson w.notice.landed)
    , ("other", toJson w.notice.other)
    , ("skipped", toJson w.notice.skipped)
    , ("report_text", .str w.notice.reportText)
    , ("blocked", Json.arr (w.notice.blocked.map encodeBlockedRow).toArray)
    , ("exhausted", Json.arr (w.notice.exhausted.map encodeExhaustedRow).toArray)
    ]

/-- Decoded header metadata from a `blocked_digest_wake` `pgmq` message. -/
structure WakeHeader where
  id : String
  recipient : String
  fromCursor : Nat × Nat
  toCursor : Nat × Nat
  blockedCount : Nat
  exhaustedCount : Nat
  landed : Nat
  other : Nat
  skipped : Nat
  reportText : String
  deriving Repr, DecidableEq

private def getStr? (j : Json) (k : String) : Option String :=
  match (j.getObjVal? k).toOption with
  | some (.str s) => some s
  | _ => none

private def getNat? (j : Json) (k : String) : Option Nat :=
  (j.getObjVal? k).toOption >>= (·.getNat?.toOption)

/-- Decode the header of a `blocked_digest_wake` `pgmq` message; refuses any other `kind` or missing fields. -/
def decodeWakeHeader (j : Json) : Option WakeHeader := do
  let kind ← getStr? j "kind"
  if kind != wakeKind then none else do
    let id ← getStr? j "id"
    let recipient ← getStr? j "to"
    let fromAt ← getNat? j "from_at_us"
    let fromMsg ← getNat? j "from_msg_id"
    let toAt ← getNat? j "to_at_us"
    let toMsg ← getNat? j "to_msg_id"
    let blockedCount ← getNat? j "blocked_count"
    let exhaustedCount ← getNat? j "exhausted_count"
    let landed ← getNat? j "landed"
    let other ← getNat? j "other"
    let skipped ← getNat? j "skipped"
    let reportText ← getStr? j "report_text"
    pure
      { id
        recipient
        fromCursor := (fromAt, fromMsg)
        toCursor := (toAt, toMsg)
        blockedCount
        exhaustedCount
        landed
        other
        skipped
        reportText }

/-- A `blocked_digest_wake` message is recognised by `kind == "blocked_digest_wake"` so it never triggers
    another wake. -/
def isBlockedDigestWake (j : Json) : Bool :=
  getStr? j "kind" == some wakeKind

/-! ## Theorems -/

/-- **Quiet-on-empty:** when `requeue = false`, no blocked rows are beyond `cursor`, and `exhausted = []`,
    `planWake` returns `none` (no `pgmq` message is enqueued). -/
theorem planWake_quiet_when_empty (recipient : String) (cursor : Nat × Nat) (lines : List Json)
    (hnone : (BlockDigest.digest cursor lines).blocked = []) :
    planWake recipient cursor lines [] false [] = none := by
  unfold planWake needsWake
  have hexit : Requeue.exitR false (BlockDigest.digest cursor lines) [] = 0 := by
    rw [Requeue.exitR_off, BlockDigest.exitCode_quiet _ hnone]
  simp [hexit]

/-- **Cursor monotonicity:** whenever `planWake` emits `(w, nextCursor)`, `nextCursor` is never below `cursor`
    in the `(atUs, msgId)` pair order. -/
theorem planWake_cursor_monotone (recipient : String) (cursor : Nat × Nat) (lines : List Json)
    (exhausted : List BlockDigest.ExhaustedRow) (requeue : Bool) (plans : List Requeue.Plan)
    (w : WakePayload) (nextCursor : Nat × Nat)
    (h : planWake recipient cursor lines exhausted requeue plans = some (w, nextCursor)) :
    BlockDigest.leK cursor nextCursor := by
  unfold planWake at h
  by_cases hc : (recipient.isEmpty || !needsWake requeue (BlockDigest.digest cursor lines) plans exhausted) = true
  · simp [hc] at h
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact BlockDigest.digest_cursor_monotone cursor lines

/-- **Idempotent replay (cursor deduplication):** after `planWake` advances `cursor` to `nextCursor`,
    re-running `planWake` over the same `lines` (with `exhausted = []`) returns `none`. -/
theorem planWake_idempotent_replay (recipient : String) (cursor : Nat × Nat) (lines : List Json)
    (exhausted : List BlockDigest.ExhaustedRow) (requeue : Bool) (plans : List Requeue.Plan)
    (w : WakePayload) (nextCursor : Nat × Nat)
    (h : planWake recipient cursor lines exhausted requeue plans = some (w, nextCursor)) :
    planWake recipient nextCursor lines [] false [] = none := by
  have hcur : nextCursor = (BlockDigest.digest cursor lines).cursor := by
    unfold planWake at h
    by_cases hc : (recipient.isEmpty || !needsWake requeue (BlockDigest.digest cursor lines) plans exhausted) = true
    · simp [hc] at h
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      exact h.2.symm
  rw [hcur]
  exact planWake_quiet_when_empty recipient (BlockDigest.digest cursor lines).cursor lines
    (BlockDigest.digest_cursor_stable cursor lines)

/-- **Same range, same idempotency key:** two `WakePayload`s for the same recipient and cursor span
    produce the exact same `idempotencyKey`. -/
theorem planWake_same_range_same_key (w1 w2 : WakePayload)
    (hr : w1.recipient = w2.recipient)
    (hf : w1.notice.fromCursor = w2.notice.fromCursor)
    (ht : w1.notice.toCursor = w2.notice.toCursor) :
    w1.idempotencyKey = w2.idempotencyKey := by
  simp [WakePayload.idempotencyKey, hr, hf, ht]

/-- **Never chains:** every `WakePayload`'s `Addressing` targets `recipient` and leaves `replyTo = none`. -/
theorem wakePayload_never_chains (w : WakePayload) :
    w.address.to = some w.recipient ∧ w.address.replyTo = none :=
  ⟨rfl, rfl⟩

/-- **Empty recipient fails closed:** `planWake "" ...` always returns `none`. -/
theorem planWake_empty_recipient_none (cursor : Nat × Nat) (lines : List Json)
    (exhausted : List BlockDigest.ExhaustedRow) (requeue : Bool) (plans : List Requeue.Plan) :
    planWake "" cursor lines exhausted requeue plans = none := by
  simp [planWake]

/-- **Exhausted snapshot items wake even when outcomes are empty:** when `recipient ≠ ""` and `exhausted ≠ []`,
    `planWake` emits `some`. -/
theorem planWake_exhausted_wakes (recipient : String) (hrec : recipient ≠ "") (cursor : Nat × Nat)
    (lines : List Json) (e : BlockDigest.ExhaustedRow) (es : List BlockDigest.ExhaustedRow)
    (requeue : Bool) (plans : List Requeue.Plan) :
    ∃ w nextCursor, planWake recipient cursor lines (e :: es) requeue plans = some (w, nextCursor) := by
  have hne : recipient.isEmpty = false := by simp [hrec]
  have hnw : needsWake requeue (BlockDigest.digest cursor lines) plans (e :: es) = true := by
    simp [needsWake]
  let d := BlockDigest.digest cursor lines
  let baseText := Requeue.renderR requeue d plans
  let fullText := BlockDigest.renderWithExhausted baseText (e :: es)
  let notice : BlockedDigestNotice :=
    { fromCursor := cursor
      toCursor := d.cursor
      blocked := d.blocked
      exhausted := e :: es
      landed := d.landed
      other := d.other
      skipped := d.skipped
      reportText := fullText }
  refine ⟨{ recipient, notice }, d.cursor, ?_⟩
  simp [planWake, hne, hnw, d, baseText, fullText, notice]

/-- **Encoded wake is recognised by `isBlockedDigestWake`.** -/
theorem isBlockedDigestWake_encodeWake (w : WakePayload) :
    isBlockedDigestWake (encodeWake w) = true := by
  simp [isBlockedDigestWake, encodeWake, getStr?, wakeKind, Json.mkObj, SMap.ofList, SMap.insert,
    SMap.insertEntry, SMap.empty, Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption, pure, Except.pure]

/-- **Header round-trip:** `decodeWakeHeader (encodeWake w)` recovers the exact recipient, cursors, counts, and text. -/
private theorem getNat_fromNat (n : Nat) :
    (Json.num (JsonNumber.fromNat n)).getNat? = Except.ok n := by
  rfl

theorem decodeWakeHeader_encodeWake (w : WakePayload) :
    decodeWakeHeader (encodeWake w) =
      some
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
  simp [decodeWakeHeader, encodeWake, getStr?, getNat?, wakeKind, Json.mkObj, SMap.ofList, SMap.insert,
    SMap.insertEntry, SMap.empty, Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption,
    toJson, getNat_fromNat, pure, Except.pure, bind, Option.bind]

/-! ## Non-vacuity witnesses -/

def sampleLines : List Json :=
  [ BlockDigest.rowAt 10 1000 "item-10" "landed"
  , BlockDigest.rowAt 11 2000 "item-11" "blocked"
  ]

def sampleExhausted : List BlockDigest.ExhaustedRow :=
  [⟨12, 3, "item-12", "h1"⟩]

/-- Non-vacuity witness for `planWake_quiet_when_empty`: after cursor `(2000, 11)`, `planWake` is `none`. -/
theorem witness_planWake_quiet :
    (BlockDigest.digest (2000, 11) sampleLines).blocked = [] ∧
    planWake "steward:proj" (2000, 11) sampleLines [] false [] = none := by
  decide +kernel

/-- Non-vacuity witness for `planWake_cursor_monotone` and `planWake_idempotent_replay`:
    from `(0, 0)`, `planWake` emits a wake advancing the cursor to `(2000, 11)`, and replaying from `(2000, 11)`
    returns `none`. -/
theorem witness_planWake_emits_and_deduplicates :
    ∃ w nextCursor,
      planWake "steward:proj" (0, 0) sampleLines [] false [] = some (w, nextCursor) ∧
      nextCursor = (2000, 11) ∧
      BlockDigest.leK (0, 0) nextCursor ∧
      w.address.to = some "steward:proj" ∧
      w.address.replyTo = none ∧
      planWake "steward:proj" nextCursor sampleLines [] false [] = none := by
  let d := BlockDigest.digest (0, 0) sampleLines
  let w : WakePayload :=
    { recipient := "steward:proj"
      notice :=
        { fromCursor := (0, 0)
          toCursor := d.cursor
          blocked := d.blocked
          exhausted := []
          landed := d.landed
          other := d.other
          skipped := d.skipped
          reportText := BlockDigest.renderWithExhausted (Requeue.renderR false d []) [] } }
  refine ⟨w, (2000, 11), by decide +kernel, rfl, by decide, rfl, rfl, by decide +kernel⟩

/-- Non-vacuity witness for `planWake_exhausted_wakes`: an exhausted snapshot item emits a wake even when
    outcome lines are empty. -/
theorem witness_planWake_exhausted :
    ∃ w nextCursor,
      planWake "steward:proj" (500, 5) [] sampleExhausted false [] = some (w, nextCursor) ∧
      nextCursor = (500, 5) ∧
      w.notice.exhausted = sampleExhausted := by
  let d := BlockDigest.digest (500, 5) ([] : List Json)
  let w : WakePayload :=
    { recipient := "steward:proj"
      notice :=
        { fromCursor := (500, 5)
          toCursor := d.cursor
          blocked := d.blocked
          exhausted := sampleExhausted
          landed := d.landed
          other := d.other
          skipped := d.skipped
          reportText := BlockDigest.renderWithExhausted (Requeue.renderR false d []) sampleExhausted } }
  refine ⟨w, (500, 5), by decide +kernel, rfl, rfl⟩

/-- Non-vacuity witness for `decodeWakeHeader_encodeWake` and `isBlockedDigestWake_encodeWake`. -/
theorem witness_encode_decode_roundtrip :
    let notice : BlockedDigestNotice :=
      { fromCursor := (0, 0)
        toCursor := (2000, 11)
        blocked := (BlockDigest.digest (0, 0) sampleLines).blocked
        exhausted := sampleExhausted
        landed := 1
        other := 0
        skipped := 0
        reportText := "lung pool: 1 blocked, 1 landed since the last look" }
    let w : WakePayload := { recipient := "steward:proj", notice }
    isBlockedDigestWake (encodeWake w) = true ∧
    (decodeWakeHeader (encodeWake w)).map (·.recipient) = some "steward:proj" ∧
    (decodeWakeHeader (encodeWake w)).map (·.id) = some w.idempotencyKey := by
  decide +kernel

end LungSpec.BlockedDigestWake
