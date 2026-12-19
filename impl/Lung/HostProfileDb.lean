import LungSpec.HostProfileDb
import Lung.PoolQueue
/-! # Lung.HostProfileDb: typed Postgres reader/writer port for `lung.host_profiles` (decision 0080)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) implementing `LungSpec.HostProfileDb.Ports`:
* `readHosts`: queries `lung.host_profiles` (optional `host_id` filter) as JSON lines and decodes every row
  through `LungSpec.HostProfileDb.readHostsM` (fail-closed on unreachable DB, malformed rows, or raw secrets).
* `readHost`: loads a single host profile by `host_id` via `LungSpec.HostProfileDb.readHostM`.
* `upsertHosts`: validates every `HostProfileRow` and prepares transactional, idempotent SQL via
  `LungSpec.HostProfileDb.upsertHostsWithM`, then executes it on `Conn`.
* `writeImportJson`: decodes a single `host.json` or multi-host JSON document via `writeImportJsonWithM` and upserts
  transactionally (failing closed before touching Postgres on invalid input). -/
namespace Lung.HostProfileDb
open Lung.PoolQueue

/-- Ports binding `LungSpec.HostProfileDb` to a Postgres connection (`Conn`). -/
abbrev ports (c : Conn) : LungSpec.HostProfileDb.Ports IO := Lung.PoolQueue.hostsPorts c

/-- Typed reader: read and decode host profiles from `lung.host_profiles` (all hosts if `none`, or one host if `some`). -/
abbrev readHosts (c : Conn) (hostId : Option String := none) :
    IO (Except String (List LungSpec.HostProfileDb.HostProfileRow)) :=
  LungSpec.HostProfileDb.readHostsM (ports c) hostId

/-- Typed reader: load a single host profile by `host_id` (`.ok none` if not found; `.error` on unreachable DB or invalid row). -/
abbrev readHost (c : Conn) (hostId : String) :
    IO (Except String (Option LungSpec.HostProfileDb.HostProfileRow)) :=
  LungSpec.HostProfileDb.readHostM (ports c) hostId

/-- Typed writer: validate every `HostProfileRow` via `LungSpec.HostProfileDb.upsertHostsWithM` and upsert transactionally. -/
abbrev upsertHosts (c : Conn) (rows : List LungSpec.HostProfileDb.HostProfileRow) : IO (Except String Unit) :=
  LungSpec.HostProfileDb.upsertHostsWithM (run c) rows

/-- Typed writer: validate `host.json` or multi-host JSON via `LungSpec.HostProfileDb.writeImportJsonWithM` and upsert transactionally. -/
abbrev writeImportJson (c : Conn) (rawJson : String) : IO (Except String Unit) :=
  LungSpec.HostProfileDb.writeImportJsonWithM (run c) rawJson

/-- Resolve the host id via `LungSpec.HostProfileDb.ioResolveHostId` (`LUNG_HOST`, else `hostname -s`). -/
abbrev resolveHostId : IO (Except String String) :=
  LungSpec.HostProfileDb.ioResolveHostId

/-- Load a host profile from Postgres `lung.host_profiles` via `LungSpec.HostProfileDb.ioLoadRuntimeProfileFromDb`. -/
abbrev loadRuntimeProfileFromDb : IO (Except String LeanJson.Compat.Json) :=
  LungSpec.HostProfileDb.ioLoadRuntimeProfileFromDb Lung.PoolQueue.connFromEnvOnly fun c =>
    { ports c with queryHosts := fun _ => do
        pure ((← run c LungSpec.HostProfileDb.runtimeProfileSql []).map LungSpec.QueueCli.rows) }

end Lung.HostProfileDb
