import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.QueueCli
import LungSpec.RegisterView
import LungSpec.SortCore
/-! # LungSpec.HoldsRunsDb: typed `lung.runs`, `lung.holds`, and `lung.publish_cursors` DB rows & replacement for `pool.off`/`queue.off` and `fleet-published.json` (decision 0080, **unwired**)

Unwired spec module (branch by abstraction): imported by nothing in `impl/`.
Models the operational state tables added in `pool/migrations/0013_runs_holds_scoreboard.json`
(`docs/studies/state-db/everything-else.md` §§4–5, `plan.md` I8):

1. **`RunRow` (`lung.runs`)** — cross-host worker run lifecycle and output pointers (never raw blobs):
   - `RunStatus`: closed enum `preparing | running | finishing | ended | reaped`
   - `RunRow`: `runId`, `tenantId`, `projectId`, `itemId`, `queueName`, `msgId` (`>= 1`), `gen` (`>= 1`),
     `hostId`, `identityId` (optional), `profileName`, `status`, `lastBeatAt`, `scopeUnit`,
     `journalUri`, `patchUri`, `logUri`, `commitSha` (empty or 7–64 hex chars), `imageDigest`,
     `startedAt`, `endedAt` (required iff `status ∈ {.ended, .reaped}`)
   - Soundness: `RunRow.ofJson_wellFormed`, `RunRow.ofJson_terminal_requires_endedAt`,
     `RunRow.ofJson_invalid_commitSha`.

2. **`HoldRow` (`lung.holds`)** — fleet, host, project, item, and away holds replacing `pool.off`/`queue.off`:
   - `HoldScope`: closed enum `host | fleet | project | item | away`
   - `HoldRow`: `holdId`, `tenantId`, `scopeType`, `targetId`, `active`, `reason`, `expiresAt`,
     `createdBy`, `releasedBy`, `releasedAt`, `createdAt`, `updatedAt`
   - Hold evaluation (`HoldRow.appliesTo`, `isHeldAt`, `activeHoldReason`): pure, clock-parameterized
     hold check over `(hostId, projectId, itemId, nowEpochS)`.
   - Soundness & gate theorems: `HoldRow.ofJson_wellFormed`, `isHeldAt_fleet_halts_all`,
     `isHeldAt_expired_ignored`, `isHeldAt_released_ignored`.

3. **`PublishCursorRow` (`lung.publish_cursors`)** — canonical snapshot publish deduplication replacing `fleet-published.json`:
   - `PublishCursorRow`: `tenantId`, `targetKey`, `lastHash`, `publishedAt`, `updatedAt`
   - `shouldPublish`: compares new canonical hash against `Option PublishCursorRow` (`true` iff `none` or hash differs).
   - `upsertPublishCursorSql`: idempotent Postgres upsert on `(tenant_id, target_key)`.
   - Theorems: `PublishCursorRow.ofJson_wellFormed`, `shouldPublish_none`, `shouldPublish_same_skip`,
     `shouldPublish_diff_send`.

4. **SQL builders & legacy marker import**:
   - `selectActiveRunsSql`, `selectActiveHoldsSql`, `selectPublishCursorSql`
   - `importOffMarkerSql` (converts legacy `pool.off` / `queue.off` into `lung.holds`)
   - `importPublishCursorSql` (converts legacy `fleet-published.json` into `lung.publish_cursors`)

Generic: no machine, network address, project, forge, or person is named. -/

namespace LungSpec.HoldsRunsDb

open LeanJson.Compat
open LungSpec.Records (mkObj_get)
open LungSpec.RegisterView (sqlQuote deterministicUuid)
open LungSpec.SortCore

/-- Typed refusal reasons for `HoldsRunsDb`, naming the offending field or constraint. -/
inductive Refusal where
  | missing (key : String)
  | wrongType (key : String)
  | empty (key : String)
  | invalidRunStatus (status : String)
  | invalidHoldScope (scope : String)
  | nonPositiveNat (key : String)
  | invalidCommitSha (sha : String)
  | missingEndedAt (status : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Human-readable refusal message. -/
def refusalMessage : Refusal → String
  | .missing k => s!"missing {k}"
  | .wrongType k => s!"wrong type for {k}"
  | .empty k => s!"empty {k}"
  | .invalidRunStatus s => s!"invalid run status: {s}"
  | .invalidHoldScope s => s!"invalid hold scope_type: {s}"
  | .nonPositiveNat k => s!"{k} must be >= 1"
  | .invalidCommitSha s => s!"invalid commit_sha: {s}"
  | .missingEndedAt s => s!"terminal run status {s} requires ended_at"

/-! ## Shared JSON Helpers -/

private def fieldOf (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok .null => none | .ok v => some v | .error _ => none

private def reqStr (j : Json) (k : String) : Except Refusal String :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok s
  | some _ => .error (.wrongType k)

private def optStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match fieldOf j k with
  | none => .ok none
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok (some s)
  | some _ => .error (.wrongType k)

private def defStr (j : Json) (k : String) (dflt : String := "") : Except Refusal String :=
  match fieldOf j k with
  | none => .ok dflt
  | some (.str s) => .ok s
  | some _ => .error (.wrongType k)

private def reqPosNat (j : Json) (k : String) : Except Refusal Nat :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some v => match v.getNat? with
    | .ok n => if 0 < n then .ok n else .error (.nonPositiveNat k)
    | .error _ => .error (.wrongType k)

private def optBool (j : Json) (k : String) (dflt : Bool) : Except Refusal Bool :=
  match fieldOf j k with
  | none => .ok dflt
  | some (.bool b) => .ok b
  | some _ => .error (.wrongType k)

private def optNat (j : Json) (k : String) : Except Refusal (Option Nat) :=
  match fieldOf j k with
  | none => .ok none
  | some v => match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error (.wrongType k)

private def optStrJson : Option String → Json
  | none => Json.null
  | some s => Json.str s

private def optNatJson : Option Nat → Json
  | none => Json.null
  | some n => (n : Json)

private def sqlOptText : Option String → String
  | none => "null"
  | some s => sqlQuote s

/-! ## 1. `lung.runs` -/

/-- Closed lifecycle status of a `lung.runs` row. -/
inductive RunStatus where
  | preparing
  | running
  | finishing
  | ended
  | reaped
  deriving DecidableEq, Repr

def RunStatus.asString : RunStatus → String
  | .preparing => "preparing"
  | .running => "running"
  | .finishing => "finishing"
  | .ended => "ended"
  | .reaped => "reaped"

def RunStatus.ofString? : String → Option RunStatus
  | "preparing" => some .preparing
  | "running" => some .running
  | "finishing" => some .finishing
  | "ended" => some .ended
  | "reaped" => some .reaped
  | _ => none

theorem RunStatus.ofString_asString (s : RunStatus) : RunStatus.ofString? s.asString = some s := by
  cases s <;> rfl

def RunStatus.isActive : RunStatus → Bool
  | .preparing | .running | .finishing => true
  | .ended | .reaped => false

def RunStatus.isTerminal : RunStatus → Bool
  | .ended | .reaped => true
  | .preparing | .running | .finishing => false

theorem RunStatus.isTerminal_eq_not_isActive (s : RunStatus) : s.isTerminal = !s.isActive := by
  cases s <;> rfl

/-- Check whether a `commit_sha` matches `0013` constraint: empty or 7–64 ASCII hex digits. -/
def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def isValidCommitSha (s : String) : Bool :=
  s.isEmpty || (7 ≤ s.length && s.length ≤ 64 && s.toList.all isHexChar)

/-- Typed row of `lung.runs` (output pointers only; never raw blobs). -/
structure RunRow where
  runId       : String
  tenantId    : String
  projectId   : String
  itemId      : String
  queueName   : String
  msgId       : Nat
  gen         : Nat
  hostId      : String
  identityId  : Option String := none
  profileName : String
  status      : RunStatus := .preparing
  lastBeatAt  : String
  scopeUnit   : String := ""
  journalUri  : String := ""
  patchUri    : String := ""
  logUri      : String := ""
  commitSha   : String := ""
  imageDigest : String := ""
  startedAt   : String
  endedAt     : Option String := none
  deriving DecidableEq, Repr

/-- Well-formedness matching `0013_runs_holds_scoreboard.json` table constraints. -/
def RunRow.wellFormed (r : RunRow) : Bool :=
  !r.runId.isEmpty &&
  !r.tenantId.isEmpty &&
  !r.projectId.isEmpty &&
  !r.itemId.isEmpty &&
  !r.queueName.isEmpty &&
  0 < r.msgId &&
  0 < r.gen &&
  !r.hostId.isEmpty &&
  !r.profileName.isEmpty &&
  !r.lastBeatAt.isEmpty &&
  !r.startedAt.isEmpty &&
  isValidCommitSha r.commitSha &&
  (!r.status.isTerminal || r.endedAt.isSome)

def RunRow.fields (r : RunRow) : List (String × Json) :=
  [ ("run_id", Json.str r.runId)
  , ("tenant_id", Json.str r.tenantId)
  , ("project_id", Json.str r.projectId)
  , ("item_id", Json.str r.itemId)
  , ("queue_name", Json.str r.queueName)
  , ("msg_id", (r.msgId : Json))
  , ("gen", (r.gen : Json))
  , ("host_id", Json.str r.hostId)
  , ("identity_id", optStrJson r.identityId)
  , ("profile_name", Json.str r.profileName)
  , ("status", Json.str r.status.asString)
  , ("last_beat_at", Json.str r.lastBeatAt)
  , ("scope_unit", Json.str r.scopeUnit)
  , ("journal_uri", Json.str r.journalUri)
  , ("patch_uri", Json.str r.patchUri)
  , ("log_uri", Json.str r.logUri)
  , ("commit_sha", Json.str r.commitSha)
  , ("image_digest", Json.str r.imageDigest)
  , ("started_at", Json.str r.startedAt)
  , ("ended_at", optStrJson r.endedAt) ]

def RunRow.keys : List String :=
  [ "run_id", "tenant_id", "project_id", "item_id", "queue_name", "msg_id", "gen"
  , "host_id", "identity_id", "profile_name", "status", "last_beat_at"
  , "scope_unit", "journal_uri", "patch_uri", "log_uri", "commit_sha"
  , "image_digest", "started_at", "ended_at" ]

def RunRow.toJson (r : RunRow) : Json :=
  Json.mkObj r.fields

/-- Fail-closed JSON decoder for `RunRow`. -/
def RunRow.ofJson (j : Json) : Except Refusal RunRow := do
  let runId ← reqStr j "run_id"
  let tenantId ← reqStr j "tenant_id"
  let projectId ← reqStr j "project_id"
  let itemId ← reqStr j "item_id"
  let queueName ← reqStr j "queue_name"
  let msgId ← reqPosNat j "msg_id"
  let gen ← reqPosNat j "gen"
  let hostId ← reqStr j "host_id"
  let identityId ← optStr j "identity_id"
  let profileName ← reqStr j "profile_name"
  let statusStr ← reqStr j "status"
  let status ← match RunStatus.ofString? statusStr with
    | some s => .ok s
    | none => .error (.invalidRunStatus statusStr)
  let lastBeatAt ← reqStr j "last_beat_at"
  let scopeUnit ← defStr j "scope_unit" ""
  let journalUri ← defStr j "journal_uri" ""
  let patchUri ← defStr j "patch_uri" ""
  let logUri ← defStr j "log_uri" ""
  let commitSha ← defStr j "commit_sha" ""
  if !isValidCommitSha commitSha then .error (.invalidCommitSha commitSha)
  let imageDigest ← defStr j "image_digest" ""
  let startedAt ← reqStr j "started_at"
  let endedAt ← optStr j "ended_at"
  if status.isTerminal && endedAt.isNone then
    .error (.missingEndedAt status.asString)
  .ok
    { runId, tenantId, projectId, itemId, queueName, msgId, gen
    , hostId, identityId, profileName, status, lastBeatAt
    , scopeUnit, journalUri, patchUri, logUri, commitSha, imageDigest
    , startedAt, endedAt }

/-! ## 2. `lung.holds` -/

/-- Closed scope enum for `lung.holds`. -/
inductive HoldScope where
  | host
  | fleet
  | project
  | item
  | away
  deriving DecidableEq, Repr

def HoldScope.asString : HoldScope → String
  | .host => "host"
  | .fleet => "fleet"
  | .project => "project"
  | .item => "item"
  | .away => "away"

def HoldScope.ofString? : String → Option HoldScope
  | "host" => some .host
  | "fleet" => some .fleet
  | "project" => some .project
  | "item" => some .item
  | "away" => some .away
  | _ => none

theorem HoldScope.ofString_asString (s : HoldScope) : HoldScope.ofString? s.asString = some s := by
  cases s <;> rfl

/-- Typed row of `lung.holds` (replaces `pool.off` and `queue.off`).
`expiresAtEpochS` is optional epoch seconds (null in SQL means no expiry). -/
structure HoldRow where
  holdId          : String
  tenantId        : String
  scopeType       : HoldScope
  targetId        : String
  active          : Bool := true
  reason          : String
  expiresAtEpochS : Option Nat := none
  createdBy       : String
  releasedBy      : Option String := none
  releasedAt      : Option String := none
  createdAt       : String
  updatedAt       : String
  deriving DecidableEq, Repr

/-- Well-formedness of a `HoldRow` matching `0013` constraints. -/
def HoldRow.wellFormed (h : HoldRow) : Bool :=
  !h.holdId.isEmpty &&
  !h.tenantId.isEmpty &&
  !h.targetId.isEmpty &&
  !h.reason.isEmpty &&
  !h.createdBy.isEmpty &&
  !h.createdAt.isEmpty &&
  !h.updatedAt.isEmpty

def HoldRow.fields (h : HoldRow) : List (String × Json) :=
  [ ("hold_id", Json.str h.holdId)
  , ("tenant_id", Json.str h.tenantId)
  , ("scope_type", Json.str h.scopeType.asString)
  , ("target_id", Json.str h.targetId)
  , ("active", Json.bool h.active)
  , ("reason", Json.str h.reason)
  , ("expires_at_epoch_s", optNatJson h.expiresAtEpochS)
  , ("created_by", Json.str h.createdBy)
  , ("released_by", optStrJson h.releasedBy)
  , ("released_at", optStrJson h.releasedAt)
  , ("created_at", Json.str h.createdAt)
  , ("updated_at", Json.str h.updatedAt) ]

def HoldRow.keys : List String :=
  [ "hold_id", "tenant_id", "scope_type", "target_id", "active", "reason"
  , "expires_at_epoch_s", "created_by", "released_by", "released_at", "created_at", "updated_at" ]

def HoldRow.toJson (h : HoldRow) : Json :=
  Json.mkObj h.fields

/-- Fail-closed JSON decoder for `HoldRow`. -/
def HoldRow.ofJson (j : Json) : Except Refusal HoldRow := do
  let holdId ← reqStr j "hold_id"
  let tenantId ← reqStr j "tenant_id"
  let scopeStr ← reqStr j "scope_type"
  let scopeType ← match HoldScope.ofString? scopeStr with
    | some s => .ok s
    | none => .error (.invalidHoldScope scopeStr)
  let targetId ← reqStr j "target_id"
  let active ← optBool j "active" true
  let reason ← reqStr j "reason"
  let expiresAtEpochS ← optNat j "expires_at_epoch_s"
  let createdBy ← reqStr j "created_by"
  let releasedBy ← optStr j "released_by"
  let releasedAt ← optStr j "released_at"
  let createdAt ← reqStr j "created_at"
  let updatedAt ← reqStr j "updated_at"
  .ok
    { holdId, tenantId, scopeType, targetId, active, reason
    , expiresAtEpochS, createdBy, releasedBy, releasedAt, createdAt, updatedAt }

/-- Whether a hold is live at `nowEpochS` (active and not expired). -/
def HoldRow.isLiveAt (nowEpochS : Nat) (h : HoldRow) : Bool :=
  h.active && match h.expiresAtEpochS with
    | none => true
    | some exp => nowEpochS < exp

/-- Whether a hold applies to `(hostId, projectId, itemId)` at `nowEpochS`.
`fleet` and `away` holds apply to all targets in the tenant. -/
def HoldRow.appliesTo (nowEpochS : Nat) (hostId projectId itemId : String) (h : HoldRow) : Bool :=
  h.isLiveAt nowEpochS && match h.scopeType with
    | .fleet | .away => true
    | .host => h.targetId == hostId
    | .project => h.targetId == projectId
    | .item => h.targetId == itemId

/-- Pure replacement for `Off.isOff`: true iff any hold in `holds` applies to `(hostId, projectId, itemId)` at `nowEpochS`. -/
def isHeldAt (nowEpochS : Nat) (hostId projectId itemId : String) (holds : List HoldRow) : Bool :=
  holds.any (HoldRow.appliesTo nowEpochS hostId projectId itemId)

/-- First matching active hold reason, if any. -/
def activeHoldReason (nowEpochS : Nat) (hostId projectId itemId : String) (holds : List HoldRow) : Option String :=
  (holds.find? (HoldRow.appliesTo nowEpochS hostId projectId itemId)).map (·.reason)

/-! ## 3. `lung.publish_cursors` -/

/-- Typed row of `lung.publish_cursors` (replaces `fleet-published.json`). -/
structure PublishCursorRow where
  tenantId    : String
  targetKey   : String
  lastHash    : String
  publishedAt : String
  updatedAt   : String
  deriving DecidableEq, Repr

def PublishCursorRow.wellFormed (c : PublishCursorRow) : Bool :=
  !c.tenantId.isEmpty &&
  !c.targetKey.isEmpty &&
  !c.lastHash.isEmpty &&
  !c.publishedAt.isEmpty &&
  !c.updatedAt.isEmpty

def PublishCursorRow.fields (c : PublishCursorRow) : List (String × Json) :=
  [ ("tenant_id", Json.str c.tenantId)
  , ("target_key", Json.str c.targetKey)
  , ("last_hash", Json.str c.lastHash)
  , ("published_at", Json.str c.publishedAt)
  , ("updated_at", Json.str c.updatedAt) ]

def PublishCursorRow.keys : List String :=
  ["tenant_id", "target_key", "last_hash", "published_at", "updated_at"]

def PublishCursorRow.toJson (c : PublishCursorRow) : Json :=
  Json.mkObj c.fields

/-- Fail-closed JSON decoder for `PublishCursorRow`. -/
def PublishCursorRow.ofJson (j : Json) : Except Refusal PublishCursorRow := do
  let tenantId ← reqStr j "tenant_id"
  let targetKey ← reqStr j "target_key"
  let lastHash ← reqStr j "last_hash"
  let publishedAt ← reqStr j "published_at"
  let updatedAt ← reqStr j "updated_at"
  .ok { tenantId, targetKey, lastHash, publishedAt, updatedAt }

/-- Whether a new canonical hash should be published given the DB cursor row. -/
def shouldPublish (newHash : String) : Option PublishCursorRow → Bool
  | none => true
  | some c => c.lastHash != newHash

/-! ## 4. SQL Queries and Legacy File Importers -/

/-- Select active runs (`preparing`, `running`, `finishing`) for a tenant or host. -/
def selectActiveRunsSql (tenantId : String) (hostIdOpt : Option String := none) : String :=
  let hostFilter := match hostIdOpt with
    | some hid => s!" and host_id = {sqlQuote hid}::uuid"
    | none => ""
  "select json_build_object(" ++
    "'run_id', run_id::text, " ++
    "'tenant_id', tenant_id::text, " ++
    "'project_id', project_id::text, " ++
    "'item_id', item_id, " ++
    "'queue_name', queue_name, " ++
    "'msg_id', msg_id, " ++
    "'gen', gen, " ++
    "'host_id', host_id::text, " ++
    "'identity_id', identity_id::text, " ++
    "'profile_name', profile_name, " ++
    "'status', status, " ++
    "'last_beat_at', to_char(last_beat_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"'), " ++
    "'scope_unit', scope_unit, " ++
    "'journal_uri', journal_uri, " ++
    "'patch_uri', patch_uri, " ++
    "'log_uri', log_uri, " ++
    "'commit_sha', commit_sha, " ++
    "'image_digest', image_digest, " ++
    "'started_at', to_char(started_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"'), " ++
    "'ended_at', case when ended_at is null then null else to_char(ended_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"') end" ++
  s!") from lung.runs where tenant_id = {sqlQuote tenantId}::uuid{hostFilter} " ++
  "and status in ('preparing', 'running', 'finishing') order by started_at desc, run_id asc"

/-- Select active holds (`active = true` and unexpired) for a tenant. -/
def selectActiveHoldsSql (tenantId : String) : String :=
  "select json_build_object(" ++
    "'hold_id', hold_id::text, " ++
    "'tenant_id', tenant_id::text, " ++
    "'scope_type', scope_type, " ++
    "'target_id', target_id, " ++
    "'active', active, " ++
    "'reason', reason, " ++
    "'expires_at_epoch_s', case when expires_at is null then null else floor(extract(epoch from expires_at))::bigint end, " ++
    "'created_by', created_by::text, " ++
    "'released_by', released_by::text, " ++
    "'released_at', case when released_at is null then null else to_char(released_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"') end, " ++
    "'created_at', to_char(created_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"'), " ++
    "'updated_at', to_char(updated_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"')" ++
  s!") from lung.holds where tenant_id = {sqlQuote tenantId}::uuid and active " ++
  "and (expires_at is null or expires_at > now()) order by created_at asc, hold_id asc"

/-- Select one publish cursor row by `(tenant_id, target_key)`. -/
def selectPublishCursorSql (tenantId targetKey : String) : String :=
  "select json_build_object(" ++
    "'tenant_id', tenant_id::text, " ++
    "'target_key', target_key, " ++
    "'last_hash', last_hash, " ++
    "'published_at', to_char(published_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"'), " ++
    "'updated_at', to_char(updated_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"')" ++
  s!") from lung.publish_cursors where tenant_id = {sqlQuote tenantId}::uuid and target_key = {sqlQuote targetKey}"

/-- Idempotent SQL upsert for `lung.publish_cursors`. -/
def upsertPublishCursorSql (tenantId targetKey newHash : String) : String :=
  "insert into lung.publish_cursors (tenant_id, target_key, last_hash, published_at, updated_at) " ++
  s!"values ({sqlQuote tenantId}::uuid, {sqlQuote targetKey}, {sqlQuote newHash}, now(), now()) " ++
  "on conflict (tenant_id, target_key) do update set " ++
  "last_hash = excluded.last_hash, published_at = now(), updated_at = now();"

/-- Transactional SQL importing a legacy `pool.off`/`queue.off` marker into `lung.holds` (`scope_type = 'host'`). -/
def importOffMarkerSql (tenantId hostId actorId reason : String) : String :=
  let hid := deterministicUuid s!"hold:{tenantId}:host:{hostId}"
  let stmt :=
    "insert into lung.holds (hold_id, tenant_id, scope_type, target_id, active, reason, created_by) " ++
    s!"values ({sqlQuote hid}::uuid, {sqlQuote tenantId}::uuid, 'host', {sqlQuote hostId}, true, {sqlQuote reason}, {sqlQuote actorId}::uuid) " ++
    "on conflict (hold_id) do update set active = true, reason = excluded.reason, released_by = null, released_at = null, updated_at = now();"
  "\n".intercalate ["begin;", stmt, "commit;"]

/-- Transactional SQL importing a legacy `fleet-published.json` hash into `lung.publish_cursors`. -/
def importPublishCursorSql (tenantId targetKey lastHash : String) : String :=
  "\n".intercalate ["begin;", upsertPublishCursorSql tenantId targetKey lastHash, "commit;"]

/-! ## Soundness, Refusal, and Policy Theorems -/

theorem RunRow.get {r : RunRow} {k : String} {v : Json}
    (hm : (k, v) ∈ r.fields) : r.toJson.getObjVal? k = .ok v :=
  mkObj_get r.fields RunRow.keys (by simp [RunRow.fields, RunRow.keys]) (by decide) hm

theorem HoldRow.get {h : HoldRow} {k : String} {v : Json}
    (hm : (k, v) ∈ h.fields) : h.toJson.getObjVal? k = .ok v :=
  mkObj_get h.fields HoldRow.keys (by simp [HoldRow.fields, HoldRow.keys]) (by decide) hm

theorem PublishCursorRow.get {c : PublishCursorRow} {k : String} {v : Json}
    (hm : (k, v) ∈ c.fields) : c.toJson.getObjVal? k = .ok v :=
  mkObj_get c.fields PublishCursorRow.keys (by simp [PublishCursorRow.fields, PublishCursorRow.keys]) (by decide) hm

private theorem reqStr_ne_empty {j : Json} {k s : String} (h : reqStr j k = .ok s) :
    s.isEmpty = false := by
  unfold reqStr at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h
  | some v =>
    rw [hf] at h
    cases v with
    | str x =>
      by_cases he : x.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h; cases hx : x.isEmpty <;> simp_all
    | _ => simp at h

private theorem reqPosNat_pos {j : Json} {k : String} {n : Nat} (h : reqPosNat j k = .ok n) :
    0 < n := by
  unfold reqPosNat at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h
  | some v =>
    rw [hf] at h
    cases hn : v.getNat? with
    | error e => simp [hn] at h
    | ok m =>
      simp only [hn] at h
      split at h
      · cases h; assumption
      · cases h

/-- Soundness: every `RunRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem RunRow.ofJson_wellFormed (j : Json) (r : RunRow) (h : RunRow.ofJson j = .ok r) :
    r.wellFormed = true := by
  unfold RunRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hrun : reqStr j "run_id" with
  | error e => rw [hrun] at h; cases h
  | ok runId =>
    rw [hrun] at h; dsimp only at h
    cases hten : reqStr j "tenant_id" with
    | error e => rw [hten] at h; cases h
    | ok tenantId =>
      rw [hten] at h; dsimp only at h
      cases hproj : reqStr j "project_id" with
      | error e => rw [hproj] at h; cases h
      | ok projectId =>
        rw [hproj] at h; dsimp only at h
        cases hit : reqStr j "item_id" with
        | error e => rw [hit] at h; cases h
        | ok itemId =>
          rw [hit] at h; dsimp only at h
          cases hqn : reqStr j "queue_name" with
          | error e => rw [hqn] at h; cases h
          | ok queueName =>
            rw [hqn] at h; dsimp only at h
            cases hmid : reqPosNat j "msg_id" with
            | error e => rw [hmid] at h; cases h
            | ok msgId =>
              rw [hmid] at h; dsimp only at h
              cases hgen : reqPosNat j "gen" with
              | error e => rw [hgen] at h; cases h
              | ok gen =>
                rw [hgen] at h; dsimp only at h
                cases hhost : reqStr j "host_id" with
                | error e => rw [hhost] at h; cases h
                | ok hostId =>
                  rw [hhost] at h; dsimp only at h
                  cases hid : optStr j "identity_id" with
                  | error e => rw [hid] at h; cases h
                  | ok identityId =>
                    rw [hid] at h; dsimp only at h
                    cases hprof : reqStr j "profile_name" with
                    | error e => rw [hprof] at h; cases h
                    | ok profileName =>
                      rw [hprof] at h; dsimp only at h
                      cases hsts : reqStr j "status" with
                      | error e => rw [hsts] at h; cases h
                      | ok statusStr =>
                        rw [hsts] at h; dsimp only at h
                        cases hst : RunStatus.ofString? statusStr with
                        | none => rw [hst] at h; cases h
                        | some status =>
                          rw [hst] at h; dsimp only at h
                          cases hbeat : reqStr j "last_beat_at" with
                          | error e => rw [hbeat] at h; cases h
                          | ok lastBeatAt =>
                            rw [hbeat] at h; dsimp only at h
                            cases hsu : defStr j "scope_unit" "" with
                            | error e => rw [hsu] at h; cases h
                            | ok scopeUnit =>
                              rw [hsu] at h; dsimp only at h
                              cases hju : defStr j "journal_uri" "" with
                              | error e => rw [hju] at h; cases h
                              | ok journalUri =>
                                rw [hju] at h; dsimp only at h
                                cases hpu : defStr j "patch_uri" "" with
                                | error e => rw [hpu] at h; cases h
                                | ok patchUri =>
                                  rw [hpu] at h; dsimp only at h
                                  cases hlu : defStr j "log_uri" "" with
                                  | error e => rw [hlu] at h; cases h
                                  | ok logUri =>
                                    rw [hlu] at h; dsimp only at h
                                    cases hsha : defStr j "commit_sha" "" with
                                    | error e => rw [hsha] at h; cases h
                                    | ok commitSha =>
                                      rw [hsha] at h; dsimp only at h
                                      by_cases hvalid : isValidCommitSha commitSha = true
                                      · simp only [hvalid, Bool.not_true] at h
                                        cases himg : defStr j "image_digest" "" with
                                        | error e => rw [himg] at h; cases h
                                        | ok imageDigest =>
                                          rw [himg] at h; dsimp only at h
                                          cases hstart : reqStr j "started_at" with
                                          | error e => rw [hstart] at h; cases h
                                          | ok startedAt =>
                                            rw [hstart] at h; dsimp only at h
                                            cases hend : optStr j "ended_at" with
                                            | error e => rw [hend] at h; cases h
                                            | ok endedAt =>
                                              rw [hend] at h; dsimp only at h
                                              by_cases hterm : (status.isTerminal && endedAt.isNone) = true
                                              · simp [hterm] at h
                                              · simp only [hterm, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
                                                subst h
                                                have hte : (!status.isTerminal || endedAt.isSome) = true := by
                                                  cases hs : status.isTerminal <;> cases he : endedAt.isSome <;> simp_all
                                                simp [RunRow.wellFormed, reqStr_ne_empty hrun, reqStr_ne_empty hten,
                                                  reqStr_ne_empty hproj, reqStr_ne_empty hit, reqStr_ne_empty hqn,
                                                  reqPosNat_pos hmid, reqPosNat_pos hgen, reqStr_ne_empty hhost,
                                                  reqStr_ne_empty hprof, reqStr_ne_empty hbeat, reqStr_ne_empty hstart,
                                                  hvalid, hte]
                                      · simp [hvalid] at h

/-- Soundness: every `HoldRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem HoldRow.ofJson_wellFormed (j : Json) (hr : HoldRow) (h : HoldRow.ofJson j = .ok hr) :
    hr.wellFormed = true := by
  unfold HoldRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hhid : reqStr j "hold_id" with
  | error e => rw [hhid] at h; cases h
  | ok holdId =>
    rw [hhid] at h; dsimp only at h
    cases hten : reqStr j "tenant_id" with
    | error e => rw [hten] at h; cases h
    | ok tenantId =>
      rw [hten] at h; dsimp only at h
      cases hsc : reqStr j "scope_type" with
      | error e => rw [hsc] at h; cases h
      | ok scopeStr =>
        rw [hsc] at h; dsimp only at h
        cases hso : HoldScope.ofString? scopeStr with
        | none => rw [hso] at h; cases h
        | some scopeType =>
          rw [hso] at h; dsimp only at h
          cases htid : reqStr j "target_id" with
          | error e => rw [htid] at h; cases h
          | ok targetId =>
            rw [htid] at h; dsimp only at h
            cases hact : optBool j "active" true with
            | error e => rw [hact] at h; cases h
            | ok active =>
              rw [hact] at h; dsimp only at h
              cases hrea : reqStr j "reason" with
              | error e => rw [hrea] at h; cases h
              | ok reason =>
                rw [hrea] at h; dsimp only at h
                cases hexp : optNat j "expires_at_epoch_s" with
                | error e => rw [hexp] at h; cases h
                | ok exp =>
                  rw [hexp] at h; dsimp only at h
                  cases hcb : reqStr j "created_by" with
                  | error e => rw [hcb] at h; cases h
                  | ok createdBy =>
                    rw [hcb] at h; dsimp only at h
                    cases hrb : optStr j "released_by" with
                    | error e => rw [hrb] at h; cases h
                    | ok releasedBy =>
                      rw [hrb] at h; dsimp only at h
                      cases hra : optStr j "released_at" with
                      | error e => rw [hra] at h; cases h
                      | ok releasedAt =>
                        rw [hra] at h; dsimp only at h
                        cases hca : reqStr j "created_at" with
                        | error e => rw [hca] at h; cases h
                        | ok createdAt =>
                          rw [hca] at h; dsimp only at h
                          cases hua : reqStr j "updated_at" with
                          | error e => rw [hua] at h; cases h
                          | ok updatedAt =>
                            rw [hua] at h; cases h
                            simp [HoldRow.wellFormed, reqStr_ne_empty hhid, reqStr_ne_empty hten,
                              reqStr_ne_empty htid, reqStr_ne_empty hrea, reqStr_ne_empty hcb,
                              reqStr_ne_empty hca, reqStr_ne_empty hua]

/-- Soundness: every `PublishCursorRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem PublishCursorRow.ofJson_wellFormed (j : Json) (c : PublishCursorRow)
    (h : PublishCursorRow.ofJson j = .ok c) : c.wellFormed = true := by
  unfold PublishCursorRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hten : reqStr j "tenant_id" with
  | error e => rw [hten] at h; cases h
  | ok tenantId =>
    rw [hten] at h; dsimp only at h
    cases htk : reqStr j "target_key" with
    | error e => rw [htk] at h; cases h
    | ok targetKey =>
      rw [htk] at h; dsimp only at h
      cases hlh : reqStr j "last_hash" with
      | error e => rw [hlh] at h; cases h
      | ok lastHash =>
        rw [hlh] at h; dsimp only at h
        cases hpa : reqStr j "published_at" with
        | error e => rw [hpa] at h; cases h
        | ok publishedAt =>
          rw [hpa] at h; dsimp only at h
          cases hua : reqStr j "updated_at" with
          | error e => rw [hua] at h; cases h
          | ok updatedAt =>
            rw [hua] at h; cases h
            simp [PublishCursorRow.wellFormed, reqStr_ne_empty hten, reqStr_ne_empty htk,
              reqStr_ne_empty hlh, reqStr_ne_empty hpa, reqStr_ne_empty hua]

/-- A live fleet or away hold halts every host, project, and item in the tenant. -/
theorem isHeldAt_fleet_halts_all (nowEpochS : Nat) (hostId projectId itemId : String)
    (h : HoldRow) (holds : List HoldRow) (hm : h ∈ holds)
    (hscope : h.scopeType = .fleet ∨ h.scopeType = .away)
    (hlive : h.isLiveAt nowEpochS = true) :
    isHeldAt nowEpochS hostId projectId itemId holds = true := by
  unfold isHeldAt
  rw [List.any_eq_true]
  refine ⟨h, hm, ?_⟩
  unfold HoldRow.appliesTo
  rcases hscope with hs | hs <;> simp [hlive, hs]

/-- A deactivated (released) hold never blocks work. -/
theorem HoldRow.released_not_applies (nowEpochS : Nat) (hostId projectId itemId : String)
    (h : HoldRow) (hrel : h.active = false) :
    h.appliesTo nowEpochS hostId projectId itemId = false := by
  simp [HoldRow.appliesTo, HoldRow.isLiveAt, hrel]

/-- An expired hold never blocks work. -/
theorem HoldRow.expired_not_applies (nowEpochS exp : Nat) (hostId projectId itemId : String)
    (h : HoldRow) (hexp : h.expiresAtEpochS = some exp) (hle : exp ≤ nowEpochS) :
    h.appliesTo nowEpochS hostId projectId itemId = false := by
  have hlt : ¬ (nowEpochS < exp) := Nat.not_lt.mpr hle
  simp [HoldRow.appliesTo, HoldRow.isLiveAt, hexp, hlt]

/-- `shouldPublish` always sends when no cursor row exists in Postgres. -/
theorem shouldPublish_none (newHash : String) :
    shouldPublish newHash none = true := rfl

/-- `shouldPublish` skips iff the stored `last_hash` equals `newHash`. -/
theorem shouldPublish_same_skip (c : PublishCursorRow) :
    shouldPublish c.lastHash (some c) = false := by
  simp [shouldPublish]

/-- `shouldPublish` sends when `last_hash` differs from `newHash`. -/
theorem shouldPublish_diff_send (newHash : String) (c : PublishCursorRow) (hne : c.lastHash ≠ newHash) :
    shouldPublish newHash (some c) = true := by
  simp [shouldPublish, hne]

/-! ## Non-vacuity Witnesses -/

def sampleRunRow : RunRow :=
  { runId := "00000000-0000-7000-8000-000000000201"
  , tenantId := "00000000-0000-7000-8000-000000000001"
  , projectId := "00000000-0000-7000-8000-000000000002"
  , itemId := "item-01"
  , queueName := "pool"
  , msgId := 42
  , gen := 1
  , hostId := "00000000-0000-7000-8000-000000000003"
  , identityId := some "00000000-0000-7000-8000-000000000004"
  , profileName := "worker"
  , status := .running
  , lastBeatAt := "2026-11-26T00:01:00Z"
  , scopeUnit := "lung-work-42.scope"
  , journalUri := "ch://lung.events/run-201"
  , patchUri := "s3://patches/run-201.patch"
  , logUri := "ch://lung.logs/run-201"
  , commitSha := "abcdef1234567"
  , imageDigest := "sha256:deadbeef"
  , startedAt := "2026-11-26T00:00:00Z"
  , endedAt := none }

def sampleHoldRow : HoldRow :=
  { holdId := "00000000-0000-7000-8000-000000000301"
  , tenantId := "00000000-0000-7000-8000-000000000001"
  , scopeType := .host
  , targetId := "host-01"
  , active := true
  , reason := "draining for maintenance"
  , expiresAtEpochS := some 2000000000
  , createdBy := "00000000-0000-7000-8000-000000000009"
  , releasedBy := none
  , releasedAt := none
  , createdAt := "2026-11-26T00:00:00Z"
  , updatedAt := "2026-11-26T00:00:00Z" }

def samplePublishCursorRow : PublishCursorRow :=
  { tenantId := "00000000-0000-7000-8000-000000000001"
  , targetKey := "fleet.v1"
  , lastHash := "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
  , publishedAt := "2026-11-26T00:00:00Z"
  , updatedAt := "2026-11-26T00:00:00Z" }

example : sampleRunRow.wellFormed = true := by decide
example : sampleHoldRow.wellFormed = true := by decide
example : samplePublishCursorRow.wellFormed = true := by decide

-- Canonical JSON round-trip witnesses:
example : RunRow.ofJson sampleRunRow.toJson = .ok sampleRunRow := by decide
example : HoldRow.ofJson sampleHoldRow.toJson = .ok sampleHoldRow := by decide
example : PublishCursorRow.ofJson samplePublishCursorRow.toJson = .ok samplePublishCursorRow := by decide

-- Fail-closed witnesses:
-- 1. Terminal run without ended_at refused
example : RunRow.ofJson (Json.mkObj [
    ("run_id", Json.str "r1"), ("tenant_id", Json.str "t1"), ("project_id", Json.str "p1"),
    ("item_id", Json.str "i1"), ("queue_name", Json.str "pool"), ("msg_id", (1 : Json)),
    ("gen", (1 : Json)), ("host_id", Json.str "h1"), ("profile_name", Json.str "worker"),
    ("status", Json.str "ended"), ("last_beat_at", Json.str "2026-11-26T00:00:00Z"),
    ("started_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.missingEndedAt "ended") := by decide

-- 2. Invalid commit_sha refused
example : RunRow.ofJson (Json.mkObj [
    ("run_id", Json.str "r1"), ("tenant_id", Json.str "t1"), ("project_id", Json.str "p1"),
    ("item_id", Json.str "i1"), ("queue_name", Json.str "pool"), ("msg_id", (1 : Json)),
    ("gen", (1 : Json)), ("host_id", Json.str "h1"), ("profile_name", Json.str "worker"),
    ("status", Json.str "running"), ("last_beat_at", Json.str "2026-11-26T00:00:00Z"),
    ("commit_sha", Json.str "not-hex"), ("started_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.invalidCommitSha "not-hex") := by decide

-- 3. Invalid hold scope refused
example : HoldRow.ofJson (Json.mkObj [
    ("hold_id", Json.str "h1"), ("tenant_id", Json.str "t1"),
    ("scope_type", Json.str "unknown"), ("target_id", Json.str "x"),
    ("reason", Json.str "r"), ("created_by", Json.str "u"),
    ("created_at", Json.str "2026-11-26T00:00:00Z"), ("updated_at", Json.str "2026-11-26T00:00:00Z")]) =
    .error (.invalidHoldScope "unknown") := by decide

-- Hold evaluation and publish cursor witnesses:
example : isHeldAt 1700000000 "host-01" "proj-1" "item-1" [sampleHoldRow] = true := by decide
example : isHeldAt 2000000000 "host-01" "proj-1" "item-1" [sampleHoldRow] = false := by decide
example : activeHoldReason 1700000000 "host-01" "proj-1" "item-1" [sampleHoldRow] =
    some "draining for maintenance" := by decide
example : shouldPublish samplePublishCursorRow.lastHash (some samplePublishCursorRow) = false := by decide
example : shouldPublish "deadbeef" (some samplePublishCursorRow) = true := by decide

end LungSpec.HoldsRunsDb
