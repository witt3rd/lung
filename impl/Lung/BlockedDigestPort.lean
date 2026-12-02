import LeanJson.Compat
import LungSpec.BlockedDigestWake
import LungSpec.BlockDigest
import LungSpec.QueueCli
import Lung.PoolQueue
/-! # Lung.BlockedDigestPort: thin Postgres/pgmq I/O port executing `LungSpec.BlockedDigestWake` (I-19)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) driving `LungSpec.BlockedDigestWake`:
* `readCursor`: reads `(last_seen_outcome_at, last_seen_outcome_msg_id)` for `(project_id, steward_identity_id)`
  from `lung.steward_cursors` using `BlockedDigestWake.readCursorSql`, `readCursorVars`, and `decodeCursorOut`.
* `readQueueInputs`: reads `lung.outcomes` and `lung.snapshot` for the target pool queue (`outcomes`, `snapshot`),
  decoding them via `BlockedDigestWake.decodeQueueInputs`.
* `sendWakeAndAdvanceCursor`: atomically enqueues `blocked_digest_wake` (`BlockedDigestWake.encodeWake`)
  to `targetInbox` via `lung.send` (`pgmq.send`) and upserts `lung.steward_cursors` with
  `nextCursor` in a single `psql` transaction (`BlockedDigestWake.sendWakeSql`, `sendWakeVars`).
* `runWake`: wires `readCursor`, `readQueueInputs`, `LungSpec.BlockedDigestWake.planWake`, and
  `sendWakeAndAdvanceCursor`.

Decides nothing: every cursor comparison, decode, SQL/variable builder, digest, wake decision, idempotency key,
and JSON encoding lives in `LungSpec.BlockedDigestWake`, `LungSpec.BlockDigest`, and `LungSpec.QueueCli`.
-/
namespace Lung.BlockedDigestPort

open LeanJson.Compat Lung.PoolQueue LungSpec.BlockedDigestWake LungSpec.BlockDigest

/-- Runtime configuration for one blocked-digest wake check. -/
structure Config where
  projectId : String
  stewardIdentityId : String
  recipient : String
  targetInbox : String
  poolQueue : String := "pool"
  requeue : Bool := false
  deriving Repr, DecidableEq

/-- Result of executing `BlockedDigestPort.runWake`. -/
inductive RunResult where
  /-- Quiet-on-empty (or empty recipient): no `pgmq` message was sent and the cursor was left unchanged. -/
  | quiet (cursor : Nat × Nat)
  /-- Emitted a `blocked_digest_wake` message to `targetInbox` and advanced `lung.steward_cursors`. -/
  | woken (wake : WakePayload) (nextCursor : Nat × Nat) (msgId : Option Nat)
  deriving Repr, DecidableEq

/-- Read `(at_us, msg_id)` from `lung.steward_cursors` for `(project_id, steward_identity_id)`.
Returns `(0, 0)` when no cursor row exists yet. -/
def readCursor (c : Conn) (projectId stewardIdentityId : String) : IO (Except Err (Nat × Nat)) := do
  match ← run c readCursorSql (readCursorVars projectId stewardIdentityId) with
  | .error e => pure (.error e)
  | .ok out => pure ((decodeCursorOut out).mapError .refused)

/-- Read `lung.outcomes` and `lung.snapshot` (exhausted items) for `poolQueue`. -/
def readQueueInputs (c : Conn) (poolQueue : String) :
    IO (Except Err (List Json × List ExhaustedRow)) := do
  match ← outcomes c poolQueue with
  | .error e => pure (.error e)
  | .ok outLines =>
    match ← snapshot c poolQueue with
    | .error e => pure (.error e)
    | .ok snapLines => pure (.ok (decodeQueueInputs outLines snapLines))

/-- Atomically enqueue `encodeWake w` to `targetInbox` via `lung.send` (`pgmq.send`) and advance
`lung.steward_cursors` to `nextCursor` in a single Postgres transaction. -/
def sendWakeAndAdvanceCursor (c : Conn) (cfg : Config) (w : WakePayload) (nextCursor : Nat × Nat) :
    IO (Except Err (Option Nat)) := do
  let vars := sendWakeVars cfg.projectId cfg.stewardIdentityId cfg.targetInbox w nextCursor
  match ← run c sendWakeSql vars with
  | .error e => pure (.error e)
  | .ok out => pure ((LungSpec.QueueCli.readMsg out).mapError .refused)

/-- Read cursor + queue state, run `LungSpec.BlockedDigestWake.planWake`, and (when non-quiet)
atomically enqueue `blocked_digest_wake` and advance `lung.steward_cursors`. -/
def runWake (c : Conn) (cfg : Config) (plans : List LungSpec.Requeue.Plan := []) :
    IO (Except Err RunResult) := do
  match ← readCursor c cfg.projectId cfg.stewardIdentityId with
  | .error e => pure (.error e)
  | .ok cursor =>
    match ← readQueueInputs c cfg.poolQueue with
    | .error e => pure (.error e)
    | .ok (lines, exhausted) =>
      match planWake cfg.recipient cursor lines exhausted cfg.requeue plans with
      | none => pure (.ok (.quiet cursor))
      | some (wake, nextCursor) =>
        match ← sendWakeAndAdvanceCursor c cfg wake nextCursor with
        | .error e => pure (.error e)
        | .ok msgId => pure (.ok (.woken wake nextCursor msgId))

end Lung.BlockedDigestPort
