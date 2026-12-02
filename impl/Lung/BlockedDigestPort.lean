import LeanJson.Compat
import LungSpec.BlockedDigestWake
import LungSpec.BlockDigest
import LungSpec.QueueCli
import Lung.PoolQueue
/-! # Lung.BlockedDigestPort: thin Postgres/pgmq I/O port executing `LungSpec.BlockedDigestWake` (I-19)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) driving `LungSpec.BlockedDigestWake`:
* `readCursor`: reads `(last_seen_outcome_at, last_seen_outcome_msg_id)` for `(project_id, steward_identity_id)`
  from `lung.steward_cursors` (returning `(0, 0)` when no cursor row exists yet).
* `readQueueInputs`: reads `lung.outcomes` and `lung.snapshot` for the target pool queue (`outcomes`, `snapshot`),
  returning raw `Json` outcome lines and decoded `LungSpec.BlockDigest.ExhaustedRow` snapshot items.
* `sendWakeAndAdvanceCursor`: atomically enqueues `blocked_digest_wake` (`BlockedDigestWake.encodeWake`)
  to `targetInbox` via `lung.send` (which calls `pgmq.send`) and upserts `lung.steward_cursors` with
  `nextCursor` in a single `psql` transaction (`BEGIN; ... COMMIT;`) using parameterised `-v` variables
  (never spliced into SQL).
* `run`: wires `readCursor`, `readQueueInputs`, `LungSpec.BlockedDigestWake.planWake`, and
  `sendWakeAndAdvanceCursor`.

Unwired (`PoolQueue.lean`, `StewardRun.lean`, and `Steward.lean` do not import this module yet; wiring and
deletion of the legacy `CURSORFILE`/timer habit follow in the wiring wave per decision 0081).
Decides nothing: every cursor comparison, digest, wake decision, idempotency key, and JSON encoding lives in
`LungSpec.BlockedDigestWake` and `LungSpec.BlockDigest`.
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

/-- Result of executing `BlockedDigestPort.run`. -/
inductive RunResult where
  /-- Quiet-on-empty (or empty recipient): no `pgmq` message was sent and the cursor was left unchanged. -/
  | quiet (cursor : Nat × Nat)
  /-- Emitted a `blocked_digest_wake` message to `targetInbox` and advanced `lung.steward_cursors`. -/
  | woken (wake : WakePayload) (nextCursor : Nat × Nat) (msgId : Option Nat)
  deriving Repr, DecidableEq

/-- Read `(at_us, msg_id)` from `lung.steward_cursors` for `(project_id, steward_identity_id)`.
Returns `(0, 0)` when no cursor row exists yet. -/
def readCursor (c : Conn) (projectId stewardIdentityId : String) : IO (Except Err (Nat × Nat)) := do
  let sql :=
    "select json_build_object(" ++
    "'at_us', greatest(0, (extract(epoch from last_seen_outcome_at) * 1000000)::bigint), " ++
    "'msg_id', greatest(0, last_seen_outcome_msg_id)" ++
    ")::text " ++
    "from lung.steward_cursors " ++
    "where project_id = :'project_id'::uuid and steward_identity_id = :'steward_id'::uuid"
  match ← run c sql [("project_id", projectId), ("steward_id", stewardIdentityId)] with
  | .error e => pure (.error e)
  | .ok out =>
    match (LungSpec.QueueCli.rows out).head? with
    | none => pure (.ok (0, 0))
    | some line =>
      match Json.parse line with
      | .error msg => pure (.error (.refused s!"invalid cursor json: {msg}"))
      | .ok j =>
        let atUs := (j.getObjValAs? Nat "at_us").toOption.getD 0
        let msgId := (j.getObjValAs? Nat "msg_id").toOption.getD 0
        pure (.ok (atUs, msgId))

/-- Read `lung.outcomes` and `lung.snapshot` (exhausted items) for `poolQueue`. -/
def readQueueInputs (c : Conn) (poolQueue : String) :
    IO (Except Err (List Json × List ExhaustedRow)) := do
  match ← outcomes c poolQueue with
  | .error e => pure (.error e)
  | .ok outLines =>
    match ← snapshot c poolQueue with
    | .error e => pure (.error e)
    | .ok snapLines =>
      let outcomeJsons := outLines.map ofLine
      let exhausted := exhaustedRows (snapLines.map ofLine)
      pure (.ok (outcomeJsons, exhausted))

/-- Atomically enqueue `encodeWake w` to `targetInbox` via `lung.send` (`pgmq.send`) and advance
`lung.steward_cursors` to `nextCursor` in a single Postgres transaction. -/
def sendWakeAndAdvanceCursor (c : Conn) (cfg : Config) (w : WakePayload) (nextCursor : Nat × Nat) :
    IO (Except Err (Option Nat)) := do
  let body := (encodeWake w).compress
  let sql :=
    "begin;\n" ++
    "with sent as (\n" ++
    "  select lung.send(:'q', :'id', :'body'::jsonb, 0) as msg_id\n" ++
    "), cur as (\n" ++
    "  insert into lung.steward_cursors " ++
    "(project_id, steward_identity_id, last_seen_outcome_at, last_seen_outcome_msg_id, updated_at) " ++
    "values (:'project_id'::uuid, :'steward_id'::uuid, " ++
    "to_timestamp(:'at_us'::double precision / 1000000.0), :'msg_id'::bigint, now()) " ++
    "on conflict (project_id, steward_identity_id) do update set " ++
    "last_seen_outcome_at = excluded.last_seen_outcome_at, " ++
    "last_seen_outcome_msg_id = excluded.last_seen_outcome_msg_id, " ++
    "updated_at = now()\n" ++
    ")\n" ++
    "select coalesce(msg_id::text, '') from sent;\n" ++
    "commit;"
  let vars :=
    [ ("q", cfg.targetInbox)
    , ("id", w.idempotencyKey)
    , ("body", body)
    , ("project_id", cfg.projectId)
    , ("steward_id", cfg.stewardIdentityId)
    , ("at_us", toString nextCursor.1)
    , ("msg_id", toString nextCursor.2)
    ]
  match ← run c sql vars with
  | .error e => pure (.error e)
  | .ok out =>
    match (LungSpec.QueueCli.readMsg out).mapError LungSpec.QueueCli.Err.refused with
    | .error e => pure (.error e)
    | .ok msgId => pure (.ok msgId)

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
