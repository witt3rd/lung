import LungSpec.HostProfileDb
import Lung.PoolQueue
/-! # Lung.HostProfileDb: typed Postgres reader/writer port for `lung.host_profiles` (decision 0080)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) implementing `LungSpec.HostProfileDb.Ports`:
* `readHosts`: queries `lung.host_profiles` (optional `host_id` filter) as JSON lines and decodes every row
  through `LungSpec.HostProfileDb.decodeHostsQueryResult` (fail-closed on unreachable DB, malformed rows, or raw secrets).
* `readHost`: loads a single host profile by `host_id` via `LungSpec.HostProfileDb.headHostResult`.
* `upsertHosts`: validates every `HostProfileRow` and prepares transactional, idempotent SQL via
  `LungSpec.HostProfileDb.prepareUpsertSql`, then executes it on `Conn`.
* `writeImportJson`: decodes a single `host.json` or multi-host JSON document via `decodeImportDoc` and upserts
  transactionally (failing closed before touching Postgres on invalid input). -/
namespace Lung.HostProfileDb
open Lung.PoolQueue

/-- Ports binding `LungSpec.HostProfileDb` to a Postgres connection (`Conn`). -/
abbrev ports (c : Conn) : LungSpec.HostProfileDb.Ports IO := Lung.PoolQueue.hostsPorts c

/-- Typed reader: read and decode host profiles from `lung.host_profiles` (all hosts if `none`, or one host if `some`). -/
def readHosts (c : Conn) (hostId : Option String := none) :
    IO (Except String (List LungSpec.HostProfileDb.HostProfileRow)) :=
  LungSpec.HostProfileDb.decodeHostsQueryResult <$> (ports c).queryHosts hostId

/-- Typed reader: load a single host profile by `host_id` (`.ok none` if not found; `.error` on unreachable DB or invalid row). -/
def readHost (c : Conn) (hostId : String) :
    IO (Except String (Option LungSpec.HostProfileDb.HostProfileRow)) :=
  LungSpec.HostProfileDb.headHostResult <$> readHosts c (some hostId)

/-- Typed writer: validate every `HostProfileRow` via `prepareUpsertSql` and upsert transactionally. -/
def upsertHosts (c : Conn) (rows : List LungSpec.HostProfileDb.HostProfileRow) : IO (Except String Unit) := do
  let sql ← match LungSpec.HostProfileDb.prepareUpsertSql rows with
    | .error msg => return .error msg
    | .ok s => pure s
  pure (((← run c sql []).map fun _ => ()).mapError (·.message))

/-- Typed writer: validate `host.json` or multi-host JSON and upsert transactionally into `lung.host_profiles`. -/
def writeImportJson (c : Conn) (rawJson : String) : IO (Except String Unit) := do
  match LungSpec.HostProfileDb.decodeImportDoc rawJson with
  | .error msg => pure (.error msg)
  | .ok rows => upsertHosts c rows

/-- Resolve the host id from `LUNG_HOST` (if set and non-empty), else `hostname -s`. -/
def resolveHostId : IO (Except String String) := do
  let envHost ← IO.getEnv "LUNG_HOST"
  let hostnameOut ← (LungSpec.HostProfileDb.hostnameArgs? envHost).mapM fun args =>
    try pure (← IO.Process.output args).stdout catch _ => pure ""
  pure (LungSpec.HostProfileDb.resolveHostIdOpt envHost hostnameOut)

/-- Load a host profile from Postgres `lung.host_profiles` using only the DB pointer
(`LUNG_POOL_HOST` / `PGHOST` etc.) and `LUNG_HOST` (or `hostname -s`), returning its runtime JSON.
Fails closed if the DB pointer is invalid, Postgres is unreachable, or the host row is missing. -/
def loadRuntimeProfileFromDb : IO (Except String LeanJson.Compat.Json) := do
  let conn ← match ← Lung.PoolQueue.connFromEnvOnly with
    | .error e => return .error e
    | .ok c => pure c
  let hostId ← match ← resolveHostId with
    | .error e => return .error e
    | .ok h => pure h
  LungSpec.HostProfileDb.runtimeJsonResult hostId <$> readHost conn hostId

end Lung.HostProfileDb
