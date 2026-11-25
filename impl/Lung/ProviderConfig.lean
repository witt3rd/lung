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
    IO (Except String (List LungSpec.ProviderConfig.DbProviderRow × List LungSpec.ProviderConfig.DbRouteRow)) := do
  let p := ports c
  let pidOpt := project.map LungSpec.ProviderConfig.projectUuid
  match ← p.queryProviders pidOpt with
  | .error e => pure (.error e.message)
  | .ok pLines =>
    match ← p.queryRoutes pidOpt with
    | .error e => pure (.error e.message)
    | .ok rLines => pure (LungSpec.ProviderConfig.decodeDbRows pLines rLines)

/-- Typed reader: load and reconstruct a project's `ProviderProfile` from Postgres.
Fails closed on unreachable DB (`.error`) or malformed DB rows; returns `.ok none` if no rows exist. -/
def readProjectProfile (c : Conn) (project : String) :
    IO (Except String (Option LungSpec.ProviderProfile.ProviderProfile)) := do
  match ← readFromDb c (some project) with
  | .error e => pure (.error e)
  | .ok (ps, rs) => pure (LungSpec.ProviderConfig.rowsToProfile ps rs)

/-- Typed writer: validate JSON through `ProviderProfile.decode` + `Fleet.wellFormed` and upsert transactionally. -/
def writeImportJson (c : Conn) (rawJson : String) (actor : String := "cli") : IO (Except String Unit) := do
  match LungSpec.ProviderConfig.decodeImportDoc rawJson with
  | .error msg => pure (.error msg)
  | .ok doc =>
    match ← run c (LungSpec.ProviderConfig.importSql doc actor) [] with
    | .error e => pure (.error e.message)
    | .ok _ => pure (.ok ())

end Lung.ProviderConfig
