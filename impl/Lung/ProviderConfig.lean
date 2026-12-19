import LungSpec.ProviderConfig
import Lung.PoolQueue
import Std.Time
/-! # Lung.ProviderConfig: typed Postgres reader/writer port for per-project `ProviderProfile` (decisions 0072, 0080)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) implementing `LungSpec.ProviderConfig.Ports`:
* `readProviders` / `readRoutes`: queries `lung.project_providers` and `lung.project_model_routes`
  (with optional `project_id` filter) as JSON lines; recovers project slug from the latest
  `lung.project_provider_history` payload when present.
* `writeImport`: executes the transactional, idempotent SQL produced by `LungSpec.ProviderConfig.importSql`
  after validating every project through `ProviderProfile.decode` and `Fleet.wellFormed`.
* Fails closed on invalid profile data (refused before touching the DB) or unreachable DB (exit 3). -/
namespace Lung.ProviderConfig
open Lung.PoolQueue

/-- Ports binding `LungSpec.ProviderConfig` to a Postgres connection (`Conn`). -/
abbrev ports (c : Conn) : LungSpec.ProviderConfig.Ports IO := Lung.PoolQueue.providerPorts c

/-- Typed reader: read and decode provider and route rows for a project (or all projects if `none`). -/
def readFromDb (c : Conn) (project : Option String) :
    IO (Except String (List LungSpec.ProviderConfig.DbProviderRow × List LungSpec.ProviderConfig.DbRouteRow)) :=
  LungSpec.ProviderConfig.readFromDbM (ports c) project

/-- Typed reader: load and reconstruct a project's `ProviderProfile` from Postgres.
Fails closed on unreachable DB (`.error`) or malformed DB rows; returns `.ok none` if no rows exist. -/
def readProjectProfile (c : Conn) (project : String) :
    IO (Except String (Option LungSpec.ProviderProfile.ProviderProfile)) :=
  LungSpec.ProviderConfig.readProjectProfileM (ports c) project

/-- Worker-only database projection, distinct from the administrative reader. -/
def readWorkerRouting (c : Conn) (host project : String) :
    IO (Except String (Option LungSpec.ProviderProfile.ProviderProfile)) := do
  match ← run c LungSpec.ProviderConfig.workerRoutingSql [] with
  | .error e => pure (.error e.message)
  | .ok raw => pure (LungSpec.ProviderConfig.workerRouting host project (LungSpec.QueueCli.rows raw))

/-- Typed writer: validate JSON through `ProviderProfile.decode` + `Fleet.wellFormed` and upsert transactionally. -/
def writeImportJson (c : Conn) (rawJson : String) (actor : String := "cli") : IO (Except String Unit) :=
  LungSpec.ProviderConfig.writeImportJsonM (ports c) rawJson actor

end Lung.ProviderConfig
