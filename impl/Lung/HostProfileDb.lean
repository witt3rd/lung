import LungSpec.HostProfileDb
import LungSpec.JsonBridge
import Lung.PoolQueue
/-! # Lung.HostProfileDb: typed Postgres reader/writer port for `lung.host_profiles` (decision 0080)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) implementing `LungSpec.HostProfileDb.Ports`:
* `readHosts`: queries `lung.host_profiles` (optional `host_id` filter) as JSON lines and decodes every row
  through `LungSpec.HostProfileDb.decodeDbRows` (fail-closed on unreachable DB, malformed rows, or raw secrets).
* `readHost`: loads a single host profile by `host_id` (returns `.ok none` if absent, `.error` if unreachable or invalid).
* `upsertHosts`: validates every `HostProfileRow` through `HostProfileRow.ofJson ∘ HostProfileRow.toJson` and executes
  the transactional, idempotent SQL produced by `LungSpec.HostProfileDb.importSql`.
* `writeImportJson`: decodes a single `host.json` or multi-host JSON document via `decodeImportDoc` and upserts
  transactionally (failing closed before touching Postgres on invalid input). -/
namespace Lung.HostProfileDb
open Lung.PoolQueue

/-- Ports binding `LungSpec.HostProfileDb` to a Postgres connection (`Conn`). -/
abbrev ports (c : Conn) : LungSpec.HostProfileDb.Ports IO := Lung.PoolQueue.hostsPorts c

/-- Typed reader: read and decode host profiles from `lung.host_profiles` (all hosts if `none`, or one host if `some`). -/
def readHosts (c : Conn) (hostId : Option String := none) :
    IO (Except String (List LungSpec.HostProfileDb.HostProfileRow)) := do
  match ← (ports c).queryHosts hostId with
  | .error e => pure (.error e.message)
  | .ok lines => pure (LungSpec.HostProfileDb.decodeDbRows lines)

/-- Typed reader: load a single host profile by `host_id` (`.ok none` if not found; `.error` on unreachable DB or invalid row). -/
def readHost (c : Conn) (hostId : String) :
    IO (Except String (Option LungSpec.HostProfileDb.HostProfileRow)) := do
  match ← readHosts c (some hostId) with
  | .error e => pure (.error e)
  | .ok rows => pure (.ok rows.head?)

/-- Typed writer: validate every `HostProfileRow` through `HostProfileRow.ofJson` and upsert transactionally. -/
def upsertHosts (c : Conn) (rows : List LungSpec.HostProfileDb.HostProfileRow) : IO (Except String Unit) := do
  if rows.isEmpty then
    return .error "no host profiles to upsert"
  for r in rows do
    if let .error msg := LungSpec.HostProfileDb.HostProfileRow.ofJson r.toJson then
      return .error (LungSpec.HostProfileDb.refusalMessage msg)
  match ← run c (LungSpec.HostProfileDb.importSql rows) [] with
  | .error e => pure (.error e.message)
  | .ok _ => pure (.ok ())

/-- Typed writer: validate `host.json` or multi-host JSON and upsert transactionally into `lung.host_profiles`. -/
def writeImportJson (c : Conn) (rawJson : String) : IO (Except String Unit) := do
  match LungSpec.HostProfileDb.decodeImportDoc rawJson with
  | .error msg => pure (.error msg)
  | .ok rows => upsertHosts c rows

/-- Resolve the host id from `LUNG_HOST` (if set and non-empty), else `hostname -s`. -/
def resolveHostId : IO (Except String String) := do
  let envHost ← IO.getEnv "LUNG_HOST"
  let hostnameOut ← match envHost with
    | some h => if !h.trimAscii.toString.isEmpty then pure "" else
      try pure (← IO.Process.output { cmd := "hostname", args := #["-s"] }).stdout catch _ => pure ""
    | none =>
      try pure (← IO.Process.output { cmd := "hostname", args := #["-s"] }).stdout catch _ => pure ""
  pure (LungSpec.HostProfileDb.resolveHostId envHost hostnameOut)

/-- Load a host profile from Postgres `lung.host_profiles` using only the DB pointer
(`LUNG_POOL_HOST` / `PGHOST` etc.) and `LUNG_HOST` (or `hostname -s`), returning its runtime JSON.
Fails closed if the DB pointer is invalid, Postgres is unreachable, or the host row is missing. -/
def loadRuntimeProfileFromDb : IO (Except String Lean.Json) := do
  let conn ← match ← Lung.PoolQueue.connFromEnvOnly with
    | .error e => return .error e
    | .ok c => pure c
  let hostId ← match ← resolveHostId with
    | .error e => return .error e
    | .ok h => pure h
  let res ← readHost conn hostId
  pure ((LungSpec.HostProfileDb.requireHostRow hostId res).map fun r =>
    LungSpec.JsonBridge.toLean r.toRuntimeJson)

end Lung.HostProfileDb
