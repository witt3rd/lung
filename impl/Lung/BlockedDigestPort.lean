import LeanJson.Compat
import LungSpec.BlockedDigestWake
import LungSpec.BlockDigest
import LungSpec.QueueCli
import Lung.PoolQueue
/-! # Lung.BlockedDigestPort: thin Postgres/pgmq I/O port executing `LungSpec.BlockedDigestWake` (I-19)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) driving `LungSpec.BlockedDigestWake`:
* `Config`, `RunResult`: re-exported from `LungSpec.BlockedDigestWake`.
* `readCursor`: binds `Lung.PoolQueue.run` to `BlockedDigestWake.readCursorM`.
* `readQueueInputs`: binds `Lung.PoolQueue.outcomes` and `Lung.PoolQueue.snapshot` to `BlockedDigestWake.readQueueInputsM`.
* `sendWakeAndAdvanceCursor`: binds `Lung.PoolQueue.run` to `BlockedDigestWake.sendWakeAndAdvanceCursorM`.
* `runWake`: binds `Lung.PoolQueue.{run, outcomes, snapshot}` to `BlockedDigestWake.runWakeM`.

Decides nothing: every cursor comparison, decode, SQL/variable builder, digest, wake decision, idempotency key,
JSON encoding, and monadic orchestration lives in `LungSpec.BlockedDigestWake`, `LungSpec.BlockDigest`, and
`LungSpec.QueueCli`.
-/
namespace Lung.BlockedDigestPort

open LeanJson.Compat Lung.PoolQueue LungSpec.BlockedDigestWake LungSpec.BlockDigest

/-- Runtime configuration for one blocked-digest wake check. -/
abbrev Config := LungSpec.BlockedDigestWake.Config

/-- Result of executing `BlockedDigestPort.runWake`. -/
abbrev RunResult := LungSpec.BlockedDigestWake.RunResult

/-- Read `(at_us, msg_id)` from `lung.steward_cursors` for `(project_id, steward_identity_id)`.
Returns `(0, 0)` when no cursor row exists yet. -/
def readCursor (c : Conn) (projectId stewardIdentityId : String) : IO (Except Err (Nat × Nat)) :=
  readCursorM (run c) projectId stewardIdentityId

/-- Read `lung.outcomes` and `lung.snapshot` (exhausted items) for `poolQueue`. -/
def readQueueInputs (c : Conn) (poolQueue : String) :
    IO (Except Err (List Json × List ExhaustedRow)) :=
  readQueueInputsM (outcomes c) (snapshot c) poolQueue

/-- Atomically enqueue `encodeWake w` to `targetInbox` via `lung.send` (`pgmq.send`) and advance
`lung.steward_cursors` to `nextCursor` in a single Postgres transaction. -/
def sendWakeAndAdvanceCursor (c : Conn) (cfg : Config) (w : WakePayload) (nextCursor : Nat × Nat) :
    IO (Except Err (Option Nat)) :=
  sendWakeAndAdvanceCursorM (run c) cfg w nextCursor

/-- Read cursor + queue state, run `LungSpec.BlockedDigestWake.planWake`, and (when non-quiet)
atomically enqueue `blocked_digest_wake` and advance `lung.steward_cursors`. -/
def runWake (c : Conn) (cfg : Config) (plans : List LungSpec.Requeue.Plan := []) :
    IO (Except Err RunResult) :=
  runWakeM (run c) (outcomes c) (snapshot c) cfg plans

end Lung.BlockedDigestPort
