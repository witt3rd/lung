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

private def execSql (c : Conn) (sql : String) : IO (Except String Unit) := do
  pure (((← run c sql []).map fun _ => ()).mapError (·.message))

private def runHostname (args : IO.Process.SpawnArgs) : IO String := do
  try pure (← IO.Process.output args).stdout catch _ => pure ""

/-- Typed writer: validate every `HostProfileRow` via `LungSpec.HostProfileDb.upsertHostsM` and upsert transactionally. -/
def upsertHosts (c : Conn) (rows : List LungSpec.HostProfileDb.HostProfileRow) : IO (Except String Unit) :=
  LungSpec.HostProfileDb.upsertHostsM (execSql c) rows

/-- Typed writer: validate `host.json` or multi-host JSON via `LungSpec.HostProfileDb.writeImportJsonM` and upsert transactionally. -/
def writeImportJson (c : Conn) (rawJson : String) : IO (Except String Unit) :=
  LungSpec.HostProfileDb.writeImportJsonM (execSql c) rawJson

/-- Resolve the host id via `LungSpec.HostProfileDb.resolveHostIdM` (`LUNG_HOST`, else `hostname -s`). -/
def resolveHostId : IO (Except String String) :=
  LungSpec.HostProfileDb.resolveHostIdM (fun k => IO.getEnv k) runHostname

/-- Load a host profile from Postgres `lung.host_profiles` via `LungSpec.HostProfileDb.loadRuntimeProfileFromDbM`. -/
def loadRuntimeProfileFromDb : IO (Except String LeanJson.Compat.Json) :=
  LungSpec.HostProfileDb.loadRuntimeProfileFromDbM Lung.PoolQueue.connFromEnvOnly resolveHostId readHost

end Lung.HostProfileDb
