import LeanJson.Compat
import LungSpec.HoldsRunsDb
import Lung.PoolQueue
/-! # Lung.HoldsRunsDb: thin Postgres I/O port over `LungSpec.HoldsRunsDb` (decision 0080, **unwired**)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) bridging `LungSpec.HoldsRunsDb` to
`lung.runs`, `lung.holds`, and `lung.publish_cursors`:
* `readActiveRuns`: queries `lung.runs` (`selectActiveRunsSql`) and decodes every JSON line through
  `LungSpec.HoldsRunsDb.RunRow.ofJson` (fail-closed on unreachable DB, malformed JSON, or invalid row).
* `readActiveHolds`: queries `lung.holds` (`selectActiveHoldsSql`) and decodes every JSON line through
  `LungSpec.HoldsRunsDb.HoldRow.ofJson`.
* `readPublishCursor`: queries `lung.publish_cursors` (`selectPublishCursorSql`) and decodes at most one
  `PublishCursorRow` (`.ok none` if absent, `.error` on unreachable DB, malformed row, or multiple rows).
* `upsertPublishCursor`: executes `upsertPublishCursorSql` inside a transaction.
* `importOffMarker`: reads an optional legacy `pool.off` / `queue.off` marker file (if present, using its
  trimmed non-empty content as the hold reason, or a default reason when empty) and imports it into
  `lung.holds` via `importOffMarkerSql`.
* `importPublishCursor`: reads a legacy `fleet-published.json` file (extracting a canonical hash string
  or trimmed file content) and imports it into `lung.publish_cursors` via `importPublishCursorSql`.
-/
namespace Lung.HoldsRunsDb
open LeanJson.Compat Lung.PoolQueue LungSpec.HoldsRunsDb

private def parseAndDecode {α : Type} (decode : Json → Except Refusal α) (line : String) :
    Except String α := do
  let j ← Json.parse line
  (decode j).mapError refusalMessage

private def decodeRows {α : Type} (decode : Json → Except Refusal α) (lines : List String) :
    Except String (List α) :=
  lines.mapM (parseAndDecode decode)

private def validateNonEmpty (label value : String) : Except String Unit :=
  if value.isEmpty then .error s!"empty {label}" else .ok ()

/-- Typed reader: read and decode active runs (`preparing`, `running`, `finishing`) from `lung.runs`. -/
def readActiveRuns (c : Conn) (tenantId : String) (hostIdOpt : Option String := none) :
    IO (Except String (List RunRow)) := do
  if let .error e := validateNonEmpty "tenant_id" tenantId then
    return .error e
  if let some hid := hostIdOpt then
    if let .error e := validateNonEmpty "host_id" hid then
      return .error e
  match ← run c (selectActiveRunsSql tenantId hostIdOpt) [] with
  | .error e => pure (.error e.message)
  | .ok raw => pure (decodeRows RunRow.ofJson (LungSpec.QueueCli.rows raw))

/-- Typed reader: read and decode active unexpired holds from `lung.holds`. -/
def readActiveHolds (c : Conn) (tenantId : String) : IO (Except String (List HoldRow)) := do
  if let .error e := validateNonEmpty "tenant_id" tenantId then
    return .error e
  match ← run c (selectActiveHoldsSql tenantId) [] with
  | .error e => pure (.error e.message)
  | .ok raw => pure (decodeRows HoldRow.ofJson (LungSpec.QueueCli.rows raw))

/-- Typed reader: read at most one publish cursor from `lung.publish_cursors` by `(tenant_id, target_key)`. -/
def readPublishCursor (c : Conn) (tenantId targetKey : String) :
    IO (Except String (Option PublishCursorRow)) := do
  if let .error e := validateNonEmpty "tenant_id" tenantId then
    return .error e
  if let .error e := validateNonEmpty "target_key" targetKey then
    return .error e
  match ← run c (selectPublishCursorSql tenantId targetKey) [] with
  | .error e => pure (.error e.message)
  | .ok raw =>
    match LungSpec.QueueCli.rows raw with
    | [] => pure (.ok none)
    | [line] => pure (some <$> parseAndDecode PublishCursorRow.ofJson line)
    | _ => pure (.error "multiple publish_cursors rows for (tenant_id, target_key)")

/-- Typed writer: idempotently upsert a publish cursor row in `lung.publish_cursors`. -/
def upsertPublishCursor (c : Conn) (tenantId targetKey newHash : String) :
    IO (Except String Unit) := do
  if let .error e := validateNonEmpty "tenant_id" tenantId then
    return .error e
  if let .error e := validateNonEmpty "target_key" targetKey then
    return .error e
  if let .error e := validateNonEmpty "last_hash" newHash then
    return .error e
  let sql := "
".intercalate ["begin;", upsertPublishCursorSql tenantId targetKey newHash, "commit;"]
  match ← run c sql [] with
  | .error e => pure (.error e.message)
  | .ok _ => pure (.ok ())

/-- Typed importer: read a legacy `pool.off`/`queue.off` marker file and import it into `lung.holds` (`scope_type = 'host'`).
Returns `.ok false` if the marker file does not exist, `.ok true` if imported, or `.error` on invalid inputs/read failure/DB failure. -/
def importOffMarker (c : Conn) (tenantId hostId actorId markerPath : String)
    (defaultReason : String := "imported off marker") : IO (Except String Bool) := do
  if let .error e := validateNonEmpty "tenant_id" tenantId then
    return .error e
  if let .error e := validateNonEmpty "host_id" hostId then
    return .error e
  if let .error e := validateNonEmpty "actor_id" actorId then
    return .error e
  if let .error e := validateNonEmpty "default_reason" defaultReason then
    return .error e
  let fp := System.FilePath.mk markerPath
  if !(← fp.pathExists) then
    return .ok false
  let raw : Except String String ← try
    pure (.ok (← IO.FS.readFile fp))
  catch e =>
    pure (.error s!"cannot read off marker {markerPath}: {e}")
  match raw with
  | .error msg => pure (.error msg)
  | .ok text =>
    let trimmed := text.trimAscii.toString
    let reason := if trimmed.isEmpty then defaultReason else trimmed
    match ← run c (importOffMarkerSql tenantId hostId actorId reason) [] with
    | .error e => pure (.error e.message)
    | .ok _ => pure (.ok true)

/-- Typed importer: read a legacy `fleet-published.json` file (either a JSON object with `last_hash`/`hash`,
a JSON string, or raw non-empty text) and import it into `lung.publish_cursors`.
Returns `.ok false` if the file does not exist, `.ok true` if imported, or `.error` on invalid/empty/DB failure. -/
def importPublishCursor (c : Conn) (tenantId targetKey cursorPath : String) :
    IO (Except String Bool) := do
  if let .error e := validateNonEmpty "tenant_id" tenantId then
    return .error e
  if let .error e := validateNonEmpty "target_key" targetKey then
    return .error e
  let fp := System.FilePath.mk cursorPath
  if !(← fp.pathExists) then
    return .ok false
  let raw : Except String String ← try
    pure (.ok (← IO.FS.readFile fp))
  catch e =>
    pure (.error s!"cannot read publish cursor {cursorPath}: {e}")
  match raw with
  | .error msg => pure (.error msg)
  | .ok text =>
    let trimmed := text.trimAscii.toString
    if trimmed.isEmpty then
      return .error s!"empty publish cursor file {cursorPath}"
    let lastHash := match Json.parse trimmed with
      | .ok (.str s) => s.trimAscii.toString
      | .ok j =>
        match j.getObjValAs? String "last_hash" with
        | .ok s => s.trimAscii.toString
        | .error _ =>
          match j.getObjValAs? String "hash" with
          | .ok s => s.trimAscii.toString
          | .error _ => trimmed
      | .error _ => trimmed
    if lastHash.isEmpty then
      return .error s!"empty publish cursor hash in {cursorPath}"
    match ← run c (importPublishCursorSql tenantId targetKey lastHash) [] with
    | .error e => pure (.error e.message)
    | .ok _ => pure (.ok true)

end Lung.HoldsRunsDb
