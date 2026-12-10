import LeanJson.Compat
import LungSpec.BlockDigest
import LungSpec.Requeue
import LungSpec.Addressing
import LungSpec.StewardWakes
import LungSpec.QueueCli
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

/-! ## Postgres/pgmq query, variable, and cursor-decode helpers (executed by `Lung.BlockedDigestPort`) -/

/-- Parameterised SQL query reading `(at_us, msg_id)` from `lung.steward_cursors`. -/
def readCursorSql : String :=
  "select json_build_object(" ++
  "'at_us', greatest(0, (extract(epoch from last_seen_outcome_at) * 1000000)::bigint), " ++
  "'msg_id', greatest(0, last_seen_outcome_msg_id)" ++
  ")::text " ++
  "from lung.steward_cursors " ++
  "where project_id = :'project_id'::uuid and steward_identity_id = :'steward_id'::uuid"

/-- `psql -v` variable bindings for `readCursorSql`. -/
def readCursorVars (projectId stewardIdentityId : String) : List (String × String) :=
  [("project_id", projectId), ("steward_id", stewardIdentityId)]

/-- Decode a parsed cursor JSON object into `(at_us, msg_id)`, defaulting missing fields to `0`. -/
def decodeCursorJson (j : Json) : Nat × Nat :=
  let atUs := (j.getObjValAs? Nat "at_us").toOption.getD 0
  let msgId := (j.getObjValAs? Nat "msg_id").toOption.getD 0
  (atUs, msgId)

/-- Decode `psql` rows from `readCursorSql`; returns `(0, 0)` when no cursor row exists yet. -/
def decodeCursorRows (rows : List String) : Except String (Nat × Nat) :=
  match rows.head? with
  | none => .ok (0, 0)
  | some line =>
    match Json.parse line with
    | .error msg => .error s!"invalid cursor json: {msg}"
    | .ok j => .ok (decodeCursorJson j)

/-- Decode raw `psql` stdout from `readCursorSql` via `QueueCli.rows` and `decodeCursorRows`. -/
def decodeCursorOut (out : String) : Except String (Nat × Nat) :=
  decodeCursorRows (LungSpec.QueueCli.rows out)

/-- Decode raw `lung.outcomes` and `lung.snapshot` lines into typed `PlanWake` inputs. -/
def decodeQueueInputs (outLines snapLines : List String) :
    List Json × List BlockDigest.ExhaustedRow :=
  (outLines.map BlockDigest.ofLine, BlockDigest.exhaustedRows (snapLines.map BlockDigest.ofLine))

/-- Parameterised transactional SQL statement atomically enqueuing `blocked_digest_wake` via `lung.send`
    and upserting `lung.steward_cursors`. -/
def sendWakeSql : String :=
  "begin;
" ++
  "with sent as (
" ++
  "  select lung.send(:'q', :'id', :'body'::jsonb, 0) as msg_id
" ++
  "), cur as (
" ++
  "  insert into lung.steward_cursors " ++
  "(project_id, steward_identity_id, last_seen_outcome_at, last_seen_outcome_msg_id, updated_at) " ++
  "values (:'project_id'::uuid, :'steward_id'::uuid, " ++
  "to_timestamp(:'at_us'::double precision / 1000000.0), :'msg_id'::bigint, now()) " ++
  "on conflict (project_id, steward_identity_id) do update set " ++
  "last_seen_outcome_at = excluded.last_seen_outcome_at, " ++
  "last_seen_outcome_msg_id = excluded.last_seen_outcome_msg_id, " ++
  "updated_at = now()
" ++
  ")
" ++
  "select coalesce(msg_id::text, '') from sent;
" ++
  "commit;"

/-- `psql -v` variable bindings for `sendWakeSql`. -/
def sendWakeVars (projectId stewardIdentityId targetInbox : String)
    (w : WakePayload) (nextCursor : Nat × Nat) : List (String × String) :=
  [ ("q", targetInbox)
  , ("id", w.idempotencyKey)
  , ("body", (encodeWake w).compress)
  , ("project_id", projectId)
  , ("steward_id", stewardIdentityId)
  , ("at_us", toString nextCursor.1)
  , ("msg_id", toString nextCursor.2)
  ]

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
  simp +decide [isBlockedDigestWake, encodeWake, getStr?, wakeKind, Json.mkObj, SMap.ofList, SMap.insert,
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
  simp +decide [decodeWakeHeader, encodeWake, getStr?, getNat?, wakeKind, Json.mkObj, SMap.ofList, SMap.insert,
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

/-- **Cursor decode defaults to `(0, 0)` on empty rows** and `decodeCursorOut` delegates to `decodeCursorRows`. -/
theorem decodeCursorRows_empty :
    decodeCursorRows [] = .ok (0, 0) ∧
    (∀ out, decodeCursorOut out = decodeCursorRows (LungSpec.QueueCli.rows out)) :=
  ⟨rfl, fun _ => rfl⟩

/-- **Cursor JSON decode witnesses:** valid cursor JSON recovers `(at_us, msg_id)` and empty JSON defaults to `(0, 0)`. -/
theorem witness_decodeCursorJson :
    decodeCursorJson (Json.mkObj [("at_us", toJson (2000 : Nat)), ("msg_id", toJson (11 : Nat))]) = (2000, 11) ∧
    decodeCursorJson (Json.mkObj []) = (0, 0) := by
  decide +kernel

/-- **Queue input decode on empty lists returns empty lists.** -/
theorem decodeQueueInputs_nil : decodeQueueInputs [] [] = ([], []) := rfl

/-- **SQL/vars invariants for `readCursor` and `sendWake`:** parameter keys are fixed and `sendWakeSql`
    is wrapped in a `begin; ... commit;` transaction with `body` set to `(encodeWake w).compress`. -/
theorem port_sql_vars_invariants (projectId stewardId targetInbox : String)
    (w : WakePayload) (nextCursor : Nat × Nat) :
    readCursorSql ≠ "" ∧
    (readCursorVars projectId stewardId).map Prod.fst = ["project_id", "steward_id"] ∧
    sendWakeSql.startsWith "begin;" = true ∧
    sendWakeSql.endsWith "commit;" = true ∧
    (sendWakeVars projectId stewardId targetInbox w nextCursor).map Prod.fst =
      ["q", "id", "body", "project_id", "steward_id", "at_us", "msg_id"] ∧
    (sendWakeVars projectId stewardId targetInbox w nextCursor).lookup "body" =
      some (encodeWake w).compress := by
  refine ⟨by decide, rfl, by decide +kernel, by decide +kernel, rfl, ?_⟩
  simp [sendWakeVars, List.lookup]

/-! ## Monadic port orchestration (executed by `Lung.BlockedDigestPort`) -/

/-- Runtime configuration for one blocked-digest wake check. -/
structure Config where
  projectId : String
  stewardIdentityId : String
  recipient : String
  targetInbox : String
  poolQueue : String := "pool"
  requeue : Bool := false
  deriving Repr, DecidableEq

/-- Result of executing `BlockedDigestWake.runWakeM` / `BlockedDigestPort.runWake`. -/
inductive RunResult where
  /-- Quiet-on-empty (or empty recipient): no `pgmq` message was sent and the cursor was left unchanged. -/
  | quiet (cursor : Nat × Nat)
  /-- Emitted a `blocked_digest_wake` message to `targetInbox` and advanced `lung.steward_cursors`. -/
  | woken (wake : WakePayload) (nextCursor : Nat × Nat) (msgId : Option Nat)
  deriving Repr, DecidableEq

/-- Monadic orchestration of `readCursor`: executes `readCursorSql` with `readCursorVars` and decodes the
    resulting JSON cursor (defaulting to `(0, 0)` when no row exists). -/
def readCursorM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except QueueCli.Err String))
    (projectId stewardIdentityId : String) : m (Except QueueCli.Err (Nat × Nat)) := do
  match ← runSql readCursorSql (readCursorVars projectId stewardIdentityId) with
  | .error e => pure (.error e)
  | .ok out => pure ((decodeCursorOut out).mapError .refused)

/-- Monadic orchestration of `readQueueInputs`: reads `lung.outcomes` and `lung.snapshot` for `poolQueue`
    and decodes them into `(lines, exhausted)` via `decodeQueueInputs`. -/
def readQueueInputsM {m : Type → Type} [Monad m]
    (getOutcomes : String → m (Except QueueCli.Err (List String)))
    (getSnapshot : String → m (Except QueueCli.Err (List String)))
    (poolQueue : String) : m (Except QueueCli.Err (List Json × List BlockDigest.ExhaustedRow)) := do
  match ← getOutcomes poolQueue with
  | .error e => pure (.error e)
  | .ok outLines =>
    match ← getSnapshot poolQueue with
    | .error e => pure (.error e)
    | .ok snapLines => pure (.ok (decodeQueueInputs outLines snapLines))

/-- Monadic orchestration of `sendWakeAndAdvanceCursor`: atomically executes `sendWakeSql` with `sendWakeVars`
    and parses the returned `msg_id` via `QueueCli.readMsg`. -/
def sendWakeAndAdvanceCursorM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except QueueCli.Err String))
    (cfg : Config) (w : WakePayload) (nextCursor : Nat × Nat) : m (Except QueueCli.Err (Option Nat)) := do
  let vars := sendWakeVars cfg.projectId cfg.stewardIdentityId cfg.targetInbox w nextCursor
  match ← runSql sendWakeSql vars with
  | .error e => pure (.error e)
  | .ok out => pure ((LungSpec.QueueCli.readMsg out).mapError .refused)

/-- Monadic orchestration of `runWake`: reads cursor and queue inputs, runs `planWake`, and (when non-quiet)
    atomically enqueues `blocked_digest_wake` and advances `lung.steward_cursors`. -/
def runWakeM {m : Type → Type} [Monad m]
    (runSql : String → List (String × String) → m (Except QueueCli.Err String))
    (getOutcomes : String → m (Except QueueCli.Err (List String)))
    (getSnapshot : String → m (Except QueueCli.Err (List String)))
    (cfg : Config) (plans : List Requeue.Plan := []) : m (Except QueueCli.Err RunResult) := do
  match ← readCursorM runSql cfg.projectId cfg.stewardIdentityId with
  | .error e => pure (.error e)
  | .ok cursor =>
    match ← readQueueInputsM getOutcomes getSnapshot cfg.poolQueue with
    | .error e => pure (.error e)
    | .ok (lines, exhausted) =>
      match planWake cfg.recipient cursor lines exhausted cfg.requeue plans with
      | none => pure (.ok (.quiet cursor))
      | some (wake, nextCursor) =>
        match ← sendWakeAndAdvanceCursorM runSql cfg wake nextCursor with
        | .error e => pure (.error e)
        | .ok msgId => pure (.ok (.woken wake nextCursor msgId))

/-- **Cursor read error propagates:** if `runSql` fails on `readCursorSql`, `readCursorM` returns `.error e`. -/
theorem readCursorM_error
    (runSql : String → List (String × String) → Id (Except QueueCli.Err String))
    (projectId stewardIdentityId : String) (e : QueueCli.Err)
    (herr : runSql readCursorSql (readCursorVars projectId stewardIdentityId) = .error e) :
    readCursorM runSql projectId stewardIdentityId = .error e := by
  simp [readCursorM, bind, herr, pure]

/-- **Empty cursor query output defaults to `(0, 0)`.** -/
theorem readCursorM_ok_empty
    (runSql : String → List (String × String) → Id (Except QueueCli.Err String))
    (projectId stewardIdentityId : String)
    (out : String) (hrows : LungSpec.QueueCli.rows out = [])
    (hok : runSql readCursorSql (readCursorVars projectId stewardIdentityId) = .ok out) :
    readCursorM runSql projectId stewardIdentityId = .ok (0, 0) := by
  have hdec : decodeCursorOut out = .ok (0, 0) := by
    simp [decodeCursorOut, hrows, decodeCursorRows]
  simp [readCursorM, bind, hok, hdec, Except.mapError, pure]

/-- **Queue input read propagates `outcomes` errors.** -/
theorem readQueueInputsM_outcomes_error
    (getOutcomes getSnapshot : String → Id (Except QueueCli.Err (List String)))
    (poolQueue : String) (e : QueueCli.Err)
    (herr : getOutcomes poolQueue = .error e) :
    readQueueInputsM getOutcomes getSnapshot poolQueue = .error e := by
  simp [readQueueInputsM, bind, herr, pure]

/-- **Queue input read propagates `snapshot` errors.** -/
theorem readQueueInputsM_snapshot_error
    (getOutcomes getSnapshot : String → Id (Except QueueCli.Err (List String)))
    (poolQueue : String) (outLines : List String) (e : QueueCli.Err)
    (hok : getOutcomes poolQueue = .ok outLines)
    (herr : getSnapshot poolQueue = .error e) :
    readQueueInputsM getOutcomes getSnapshot poolQueue = .error e := by
  simp [readQueueInputsM, bind, hok, herr, pure]

/-- **Queue input read decodes both `outcomes` and `snapshot` lines via `decodeQueueInputs`.** -/
theorem readQueueInputsM_ok
    (getOutcomes getSnapshot : String → Id (Except QueueCli.Err (List String)))
    (poolQueue : String) (outLines snapLines : List String)
    (hok1 : getOutcomes poolQueue = .ok outLines)
    (hok2 : getSnapshot poolQueue = .ok snapLines) :
    readQueueInputsM getOutcomes getSnapshot poolQueue = .ok (decodeQueueInputs outLines snapLines) := by
  simp [readQueueInputsM, bind, hok1, hok2, pure]

/-- **Send wake error propagates:** if `runSql` fails on `sendWakeSql`, `sendWakeAndAdvanceCursorM` returns `.error e`. -/
theorem sendWakeAndAdvanceCursorM_error
    (runSql : String → List (String × String) → Id (Except QueueCli.Err String))
    (cfg : Config) (w : WakePayload) (nextCursor : Nat × Nat) (e : QueueCli.Err)
    (herr : runSql sendWakeSql (sendWakeVars cfg.projectId cfg.stewardIdentityId cfg.targetInbox w nextCursor) = .error e) :
    sendWakeAndAdvanceCursorM runSql cfg w nextCursor = .error e := by
  simp [sendWakeAndAdvanceCursorM, bind, herr, pure]

/-- **`runWakeM` fails fast on cursor read error.** -/
theorem runWakeM_cursor_error
    (runSql : String → List (String × String) → Id (Except QueueCli.Err String))
    (getOutcomes getSnapshot : String → Id (Except QueueCli.Err (List String)))
    (cfg : Config) (plans : List Requeue.Plan) (e : QueueCli.Err)
    (herr : runSql readCursorSql (readCursorVars cfg.projectId cfg.stewardIdentityId) = .error e) :
    runWakeM runSql getOutcomes getSnapshot cfg plans = .error e := by
  simp [runWakeM, bind, readCursorM_error runSql cfg.projectId cfg.stewardIdentityId e herr, pure]

/-- **`runWakeM` returns `.quiet cursor` when `planWake` returns `none`, without calling `sendWakeSql`.** -/
theorem runWakeM_quiet
    (runSql : String → List (String × String) → Id (Except QueueCli.Err String))
    (getOutcomes getSnapshot : String → Id (Except QueueCli.Err (List String)))
    (cfg : Config) (plans : List Requeue.Plan)
    (cursor : Nat × Nat) (lines : List Json) (exhausted : List BlockDigest.ExhaustedRow)
    (hcur : readCursorM runSql cfg.projectId cfg.stewardIdentityId = .ok cursor)
    (hin : readQueueInputsM getOutcomes getSnapshot cfg.poolQueue = .ok (lines, exhausted))
    (hnone : planWake cfg.recipient cursor lines exhausted cfg.requeue plans = none) :
    runWakeM runSql getOutcomes getSnapshot cfg plans = .ok (.quiet cursor) := by
  unfold runWakeM
  change (match readCursorM runSql cfg.projectId cfg.stewardIdentityId with
    | Except.error e => Except.error e
    | Except.ok cursor =>
      match readQueueInputsM getOutcomes getSnapshot cfg.poolQueue with
      | Except.error e => Except.error e
      | Except.ok (lines, exhausted) =>
        match planWake cfg.recipient cursor lines exhausted cfg.requeue plans with
        | none => Except.ok (RunResult.quiet cursor)
        | some (wake, nextCursor) =>
          match sendWakeAndAdvanceCursorM runSql cfg wake nextCursor with
          | Except.error e => Except.error e
          | Except.ok msgId => Except.ok (RunResult.woken wake nextCursor msgId)) = Except.ok (RunResult.quiet cursor)
  rw [hcur]
  dsimp only
  rw [hin]
  dsimp only
  rw [hnone]

/-- **`runWakeM` returns `.woken wake nextCursor msgId` with monotone cursor when `planWake` emits and `sendWakeAndAdvanceCursorM` succeeds.** -/
theorem runWakeM_woken
    (runSql : String → List (String × String) → Id (Except QueueCli.Err String))
    (getOutcomes getSnapshot : String → Id (Except QueueCli.Err (List String)))
    (cfg : Config) (plans : List Requeue.Plan)
    (cursor : Nat × Nat) (lines : List Json) (exhausted : List BlockDigest.ExhaustedRow)
    (wake : WakePayload) (nextCursor : Nat × Nat) (msgId : Option Nat)
    (hcur : readCursorM runSql cfg.projectId cfg.stewardIdentityId = .ok cursor)
    (hin : readQueueInputsM getOutcomes getSnapshot cfg.poolQueue = .ok (lines, exhausted))
    (hsome : planWake cfg.recipient cursor lines exhausted cfg.requeue plans = some (wake, nextCursor))
    (hsend : sendWakeAndAdvanceCursorM runSql cfg wake nextCursor = .ok msgId) :
    runWakeM runSql getOutcomes getSnapshot cfg plans = .ok (.woken wake nextCursor msgId) ∧
      BlockDigest.leK cursor nextCursor := by
  refine ⟨?_, planWake_cursor_monotone cfg.recipient cursor lines exhausted cfg.requeue plans wake nextCursor hsome⟩
  unfold runWakeM
  change (match readCursorM runSql cfg.projectId cfg.stewardIdentityId with
    | Except.error e => Except.error e
    | Except.ok cursor =>
      match readQueueInputsM getOutcomes getSnapshot cfg.poolQueue with
      | Except.error e => Except.error e
      | Except.ok (lines, exhausted) =>
        match planWake cfg.recipient cursor lines exhausted cfg.requeue plans with
        | none => Except.ok (RunResult.quiet cursor)
        | some (wake, nextCursor) =>
          match sendWakeAndAdvanceCursorM runSql cfg wake nextCursor with
          | Except.error e => Except.error e
          | Except.ok msgId => Except.ok (RunResult.woken wake nextCursor msgId)) = Except.ok (RunResult.woken wake nextCursor msgId)
  rw [hcur]
  dsimp only
  rw [hin]
  dsimp only
  rw [hsome]
  dsimp only
  rw [hsend]

/-- **`runWakeM` with empty `recipient` always returns `.quiet cursor` when reads succeed.** -/
theorem runWakeM_empty_recipient_quiet
    (runSql : String → List (String × String) → Id (Except QueueCli.Err String))
    (getOutcomes getSnapshot : String → Id (Except QueueCli.Err (List String)))
    (cfg : Config) (hrec : cfg.recipient = "") (plans : List Requeue.Plan)
    (cursor : Nat × Nat) (lines : List Json) (exhausted : List BlockDigest.ExhaustedRow)
    (hcur : readCursorM runSql cfg.projectId cfg.stewardIdentityId = .ok cursor)
    (hin : readQueueInputsM getOutcomes getSnapshot cfg.poolQueue = .ok (lines, exhausted)) :
    runWakeM runSql getOutcomes getSnapshot cfg plans = .ok (.quiet cursor) := by
  refine runWakeM_quiet runSql getOutcomes getSnapshot cfg plans cursor lines exhausted hcur hin ?_
  rw [hrec]
  exact planWake_empty_recipient_none cursor lines exhausted cfg.requeue plans

/-! ## Non-vacuity witnesses for `runWakeM` -/

private def sampleCfg : Config :=
  { projectId := "p1"
    stewardIdentityId := "s1"
    recipient := "steward:proj"
    targetInbox := "inbox_steward_proj" }

/-- Non-vacuity witness for `runWakeM_quiet`: from cursor `""` (`(0, 0)`) over empty inputs, `runWakeM` returns `.ok (.quiet (0, 0))`. -/
theorem witness_runWakeM_quiet :
    let runSql : String → List (String × String) → Id (Except QueueCli.Err String) :=
      fun sql _ => if sql == readCursorSql then .ok "" else .error (.refused "unexpected sql")
    let getOut : String → Id (Except QueueCli.Err (List String)) :=
      fun _ => .ok []
    let getSnap : String → Id (Except QueueCli.Err (List String)) :=
      fun _ => .ok []
    runWakeM runSql getOut getSnap sampleCfg = .ok (.quiet (0, 0)) := by
  let runSql : String → List (String × String) → Id (Except QueueCli.Err String) :=
    fun sql _ => if sql == readCursorSql then .ok "" else .error (.refused "unexpected sql")
  let getOut : String → Id (Except QueueCli.Err (List String)) := fun _ => .ok []
  let getSnap : String → Id (Except QueueCli.Err (List String)) := fun _ => .ok []
  have hcur : readCursorM runSql sampleCfg.projectId sampleCfg.stewardIdentityId = .ok (0, 0) := by
    have h1 : runSql readCursorSql (readCursorVars sampleCfg.projectId sampleCfg.stewardIdentityId) = .ok "" := by
      simp [runSql]
    have hdec : decodeCursorOut "" = .ok (0, 0) := by
      have hrows : LungSpec.QueueCli.rows "" = [] := by
        show ("".splitOn "\n").filter (fun x => decide (x ≠ "")) = []
        have hsplit : "".splitOn "\n" = [""] := by
          rw [String.splitOn]
          have hne : ("\n" == "") = false := by decide
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [String.splitOnAux]
          have h0 : String.Pos.Raw.atEnd "" 0 = true := by decide
          have he : String.Pos.Raw.extract "" 0 0 = "" := by decide
          simp [h0, he]
        rw [hsplit]
        decide
      simp [decodeCursorOut, hrows, decodeCursorRows]
    simp [readCursorM, bind, h1, hdec, Except.mapError, pure]
  have hin : readQueueInputsM getOut getSnap sampleCfg.poolQueue = .ok ([], []) := by
    have ho : getOut sampleCfg.poolQueue = .ok [] := rfl
    have hs : getSnap sampleCfg.poolQueue = .ok [] := rfl
    simp [readQueueInputsM, bind, ho, hs, decodeQueueInputs, BlockDigest.exhaustedRows, pure]
  have hnone : planWake sampleCfg.recipient (0, 0) [] [] sampleCfg.requeue [] = none := by
    decide +kernel
  exact runWakeM_quiet runSql getOut getSnap sampleCfg [] (0, 0) [] [] hcur hin hnone

/-- Non-vacuity witness for `runWakeM_woken`: from empty cursor `""` and non-empty `exhausted`, `runWakeM` returns `.ok (.woken _ (0, 0) none)`. -/
theorem witness_runWakeM_woken
    (snapLine : String)
    (hne : BlockDigest.exhaustedRows [BlockDigest.ofLine snapLine] ≠ []) :
    let runSql : String → List (String × String) → Id (Except QueueCli.Err String) :=
      fun sql _ =>
        if sql == readCursorSql then .ok ""
        else if sql == sendWakeSql then .ok ""
        else .error (.refused "unexpected sql")
    let getOut : String → Id (Except QueueCli.Err (List String)) := fun _ => .ok []
    let getSnap : String → Id (Except QueueCli.Err (List String)) := fun _ => .ok [snapLine]
    ∃ wake, runWakeM runSql getOut getSnap sampleCfg = .ok (.woken wake (0, 0) none) := by
  let runSql : String → List (String × String) → Id (Except QueueCli.Err String) :=
    fun sql _ =>
      if sql == readCursorSql then .ok ""
      else if sql == sendWakeSql then .ok ""
      else .error (.refused "unexpected sql")
  let getOut : String → Id (Except QueueCli.Err (List String)) := fun _ => .ok []
  let getSnap : String → Id (Except QueueCli.Err (List String)) := fun _ => .ok [snapLine]
  let exhausted := BlockDigest.exhaustedRows [BlockDigest.ofLine snapLine]
  have hcur : readCursorM runSql sampleCfg.projectId sampleCfg.stewardIdentityId = .ok (0, 0) := by
    have h1 : runSql readCursorSql (readCursorVars sampleCfg.projectId sampleCfg.stewardIdentityId) = .ok "" := by
      simp [runSql]
    have hdec : decodeCursorOut "" = .ok (0, 0) := by
      have hrows : LungSpec.QueueCli.rows "" = [] := by
        show ("".splitOn "\n").filter (fun x => decide (x ≠ "")) = []
        have hsplit : "".splitOn "\n" = [""] := by
          rw [String.splitOn]
          have hne : ("\n" == "") = false := by decide
          rw [hne]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [String.splitOnAux]
          have h0 : String.Pos.Raw.atEnd "" 0 = true := by decide
          have he : String.Pos.Raw.extract "" 0 0 = "" := by decide
          simp [h0, he]
        rw [hsplit]
        decide
      simp [decodeCursorOut, hrows, decodeCursorRows]
    simp [readCursorM, bind, h1, hdec, Except.mapError, pure]
  have hin : readQueueInputsM getOut getSnap sampleCfg.poolQueue = .ok ([], exhausted) := by
    have ho : getOut sampleCfg.poolQueue = .ok [] := rfl
    have hs : getSnap sampleCfg.poolQueue = .ok [snapLine] := rfl
    simp [readQueueInputsM, bind, ho, hs, decodeQueueInputs, exhausted, pure]
  cases hexh : exhausted with
  | nil => exact absurd hexh hne
  | cons e es =>
    obtain ⟨wake, nextCursor, hsome⟩ :=
      planWake_exhausted_wakes sampleCfg.recipient (by decide) (0, 0) ([] : List Json) e es sampleCfg.requeue []
    have hcurEq : nextCursor = (0, 0) := by
      unfold planWake at hsome
      simp [sampleCfg, needsWake] at hsome
      exact hsome.2.symm
    rw [hcurEq] at hsome
    rw [← hexh] at hsome
    have hsend : sendWakeAndAdvanceCursorM runSql sampleCfg wake (0, 0) = .ok none := by
      have h1 : runSql sendWakeSql (sendWakeVars sampleCfg.projectId sampleCfg.stewardIdentityId sampleCfg.targetInbox wake (0, 0)) = .ok "" := by
        simp [runSql]
      simp [sendWakeAndAdvanceCursorM, bind, h1, LungSpec.QueueCli.readMsg_empty, Except.mapError, pure]
    exact ⟨wake, (runWakeM_woken runSql getOut getSnap sampleCfg [] (0, 0) [] exhausted wake (0, 0) none hcur hin hsome hsend).1⟩

/-- Non-vacuity witness for `runWakeM_cursor_error`: when `readCursorSql` fails with `.unreachable "down"`, `runWakeM` fails fast with `.error (.unreachable "down")`. -/
theorem witness_runWakeM_unreachable :
    let runSql : String → List (String × String) → Id (Except QueueCli.Err String) :=
      fun _ _ => .error (.unreachable "down")
    let getOut : String → Id (Except QueueCli.Err (List String)) :=
      fun _ => .ok []
    let getSnap : String → Id (Except QueueCli.Err (List String)) :=
      fun _ => .ok []
    runWakeM runSql getOut getSnap sampleCfg = .error (.unreachable "down") := by
  simp [runWakeM, readCursorM, bind, pure]

end LungSpec.BlockedDigestWake
