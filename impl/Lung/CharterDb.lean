import LungSpec.Charter
import LungSpec.CharterDb
import Lung.PoolQueue
import Std.Time
/-! # Lung.CharterDb: typed Postgres reader/writer port for `lung.projects`/`lung.goals`/`lung.charters` (decision 0080)

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) implementing `LungSpec.CharterDb.Ports`:
* `readCharters`: queries `lung.projects`, `lung.goals`, and `lung.charters` as JSON lines and decodes every row
  through `LungSpec.CharterDb.decodeDbCharters` (fail-closed on unreachable DB, malformed rows, or duplicate slugs).
* `upsertCharters`: validates every `Charter` through `LungSpec.Charter.decode` / duplicate-project checks and
  executes the transactional, idempotent SQL produced by `LungSpec.CharterDb.importSql`.
* `importDir`: reads `*.json` files from a directory (`docs/charters`), validates via
  `LungSpec.CharterDb.decodeCharterFiles`, upserts transactionally, and returns the decoded `Charter` list. -/
namespace Lung.CharterDb
open Lung.PoolQueue

private def attempt {α : Type} (x : IO α) : IO (Option α) :=
  (do pure (some (← x))) <|> pure none

private def listCharterDir (dirPath : String) : IO (Option (List String)) := do
  let fp := System.FilePath.mk dirPath
  if !(← fp.isDir) then
    return none
  try
    let entries := ((← fp.readDir).qsort (·.fileName < ·.fileName)).toList
    pure (some (entries.map (·.fileName)))
  catch _ =>
    pure none

/-- Ports binding `LungSpec.CharterDb` to a Postgres connection (`Conn`). -/
def ports (c : Conn) : LungSpec.CharterDb.Ports IO where
  queryProjects := do
    pure ((← run c LungSpec.CharterDb.selectProjectsSql []).map LungSpec.QueueCli.rows)
  queryGoals := do
    pure ((← run c LungSpec.CharterDb.selectGoalsSql []).map LungSpec.QueueCli.rows)
  queryCharters := do
    pure ((← run c LungSpec.CharterDb.selectChartersSql []).map LungSpec.QueueCli.rows)
  listDir := listCharterDir
  readFile path := attempt (IO.FS.readFile path)
  execSql sql := run c sql []
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  out := IO.println
  errLine := IO.eprintln

/-- Typed reader: read and decode active project charters from Postgres (`lung.projects`, `lung.goals`, `lung.charters`). -/
def readCharters (c : Conn) : IO (Except String (List LungSpec.Charter.Charter)) := do
  let p := ports c
  match ← p.queryProjects with
  | .error e => pure (.error e.message)
  | .ok ps =>
    match ← p.queryGoals with
    | .error e => pure (.error e.message)
    | .ok gs =>
      match ← p.queryCharters with
      | .error e => pure (.error e.message)
      | .ok cs => pure (LungSpec.CharterDb.decodeDbCharters ps gs cs)

/-- Typed writer: validate charters (non-empty, distinct project slugs, unique goal ids) and upsert transactionally. -/
def upsertCharters (c : Conn) (cs : List LungSpec.Charter.Charter) : IO (Except String Unit) := do
  if cs.isEmpty then
    return .error "no charters to upsert"
  if let some dup := LungSpec.Charter.firstDup (cs.map (·.project)) then
    return .error (LungSpec.CharterDb.refusalMessage (.duplicateProject dup))
  for ch in cs do
    if ch.project.isEmpty then
      return .error "empty project"
    if ch.repoUrl.isEmpty then
      return .error "empty repoUrl"
    if ch.version == 0 then
      return .error (LungSpec.CharterDb.refusalMessage (.invalidVersion 0))
    if let some dupG := LungSpec.Charter.firstDup (ch.goals.map (·.id)) then
      return .error (LungSpec.CharterDb.refusalMessage (.duplicateGoal ch.project dupG))
  match ← (ports c).execSql (LungSpec.CharterDb.importSql cs) with
  | .error e => pure (.error e.message)
  | .ok _ => pure (.ok ())

/-- Typed importer: read `*.json` files from `dirPath`, validate via `decodeCharterFiles`, and upsert transactionally. -/
def importDir (c : Conn) (dirPath : String := "docs/charters") :
    IO (Except String (List LungSpec.Charter.Charter)) := do
  let p := ports c
  match ← p.listDir dirPath with
  | none => pure (.error s!"cannot read directory {dirPath}")
  | some names =>
    let files ← (names.filter LungSpec.CharterDb.isCharterFile).mapM fun n => do
      pure (n, ← p.readFile (dirPath ++ "/" ++ n))
    match LungSpec.CharterDb.decodeCharterFiles files with
    | .error msg => pure (.error msg)
    | .ok cs =>
      match ← p.execSql (LungSpec.CharterDb.importSql cs) with
      | .error e => pure (.error e.message)
      | .ok _ => pure (.ok cs)

end Lung.CharterDb
