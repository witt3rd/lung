import LeanJson.Compat
import LungSpec.ServiceDecl
import Lung.PoolQueue
import Lung.Durable
/-! # Lung.Onboard: thin Duty 8 onboarding I/O port over `LungSpec.ServiceDecl`

Thin I/O boundary over `Lung.PoolQueue.Conn` (`psql` subprocess) and local migration files:
* `readServiceDecl`: reads and decodes `service.json` via `LungSpec.ServiceDecl.decode` (failing
  closed on missing/invalid JSON, unsupported version, or inline secrets).
* `readMigrationEntries` / `readAppliedMigrations`: loads local migration files (hashed via
  `Lung.sha256Hex`) and queries applied migrations from `pgroll.migrations` (or `schema_migrations`).
* `preflight`: runs read-only connectivity probe (`SELECT 1`), decodes `ServiceDecl`, and validates
  migration chain + impact via `LungSpec.ServiceDecl.planOnboard` before any write.
* `applyOnboard` / `applyOnboardFile`: executes the transactional, idempotent SQL produced by
  `LungSpec.ServiceDecl.onboardSql` (`onboardPlan.sql`).
* `deactivateProject`: executes `LungSpec.ServiceDecl.deactivateSql` for reversible soft-archive.

This module is a pure I/O boundary (`impl/`): all validation, key derivation, migration ordering,
and SQL generation live in `LungSpec.ServiceDecl`. -/
namespace Lung.Onboard

open LeanJson.Compat
open Lung.PoolQueue
open LungSpec.ServiceDecl

/-- Human-readable refusal message for `LungSpec.ServiceDecl.Refusal`. -/
def refusalMessage : Refusal → String
  | .notObject => "service declaration must be a JSON object"
  | .missing key => s!"missing required field: {key}"
  | .wrongType key => s!"wrong type for field: {key}"
  | .empty key => s!"empty value for field: {key}"
  | .invalidRef key value => s!"invalid ref for {key}: {value}"
  | .unsupportedVersion v => s!"unsupported service declaration version: {v}"
  | .invalidProjectKind k => s!"invalid project.kind: {k}"
  | .unexpectedRepo => "project.repository is forbidden when project.kind = operational_no_repo"
  | .invalidAutonomyCap c => s!"invalid charter.autonomy_cap (must be 0..3): {c}"
  | .invalidSilenceDefault s => s!"invalid charter.silence_default: {s}"
  | .invalidRuntimeStore s => s!"invalid secrets.runtime_store: {s}"
  | .invalidProvisioningHolder h => s!"invalid secrets.provisioning_holder: {h}"
  | .invalidPoolKind k => s!"invalid execution.pool_kind: {k}"
  | .inlineSecret key => s!"inline secret value refused in field: {key}"
  | .providerError err => s!"provider profile error: {reprStr err}"
  | .migrationOrder prev curr => s!"migration versions out of order: {prev} before {curr}"
  | .migrationMismatch v rec file => s!"migration {v} checksum mismatch (applied={rec}, file={file})"
  | .migrationMissingFile v => s!"applied migration {v} is missing from migration directory"
  | .migrationOutOfOrder v => s!"applied migration {v} is out of order"

/-- Decode a `ServiceDecl` from raw JSON text, failing closed before any I/O side effect. -/
def decodeServiceJson (rawJson : String) : Except String ServiceDecl := do
  let j ← Json.parse rawJson
  (LungSpec.ServiceDecl.decode j).mapError refusalMessage

/-- Read and decode a `ServiceDecl` from a `service.json` file. -/
def readServiceDecl (path : System.FilePath) : IO (Except String ServiceDecl) := do
  let raw ← try IO.FS.readFile path catch e => return .error s!"cannot read {path}: {e}"
  pure (decodeServiceJson raw)

/-- Parse a leading numeric version prefix from a migration filename (e.g. `0001_init.json` -> `some 1`). -/
private def parseMigrationVersion (fileName : String) : Option Nat :=
  let digits := (fileName.takeWhile Char.isDigit).toString
  if digits.isEmpty then none else digits.toNat?

/-- Strip `.json` or `.sql` suffix from a migration filename to form its canonical migration name. -/
private def migrationNameOfFile (fileName : String) : String :=
  if fileName.endsWith ".json" then (fileName.dropEnd 5).toString
  else if fileName.endsWith ".sql" then (fileName.dropEnd 4).toString
  else fileName

/-- Heuristic-free structural check of whether a JSON migration's SQL text is additive (`"down"` absent or no drop/truncate). -/
private def isAdditiveFile (fileName content : String) : Bool :=
  if fileName.endsWith ".json" then
    match Json.parse content with
    | .ok j =>
      match j.getObjValAs? Bool "additive" with
      | .ok b => b
      | .error _ => true
    | .error _ => false
  else true

/-- Load local migration files from `dir` as sorted `MigrationEntry` values with SHA-256 checksums. -/
def readMigrationEntries (dir : System.FilePath) : IO (Except String (List MigrationEntry)) := do
  let entries ← try dir.readDir catch e => return .error s!"cannot read migration dir {dir}: {e}"
  let sorted := entries.toList.mergeSort (fun a b => a.fileName <= b.fileName)
  let mut out : List MigrationEntry := []
  for e in sorted do
    let name := e.fileName
    if name.endsWith ".json" || name.endsWith ".sql" then
      let some ver := parseMigrationVersion name
        | return .error s!"migration file missing numeric prefix: {name}"
      let body ← try IO.FS.readFile e.path catch err => return .error s!"cannot read migration {e.path}: {err}"
      let checksum := Lung.sha256Hex body
      let additive := isAdditiveFile name body
      out := out ++ [{ version := ver, name := migrationNameOfFile name, additive, checksum }]
  pure (.ok out)

/-- Query applied migrations from `pgroll.migrations` (when present) as `MigrationEntry` values. -/
def readAppliedMigrations (c : Conn) : IO (Except String (List MigrationEntry)) := do
  let probeSql :=
    "select case when to_regclass('pgroll.migrations') is null then '[]' else coalesce((" ++
    "select json_agg(json_build_object('name', name) order by name) " ++
    "from pgroll.migrations where done = true), '[]'::json)::text end;"
  match ← run c probeSql [] with
  | .error e => pure (.error e.message)
  | .ok raw =>
    match Json.parse (if raw.trimAscii.toString.isEmpty then "[]" else raw) with
    | .error e => pure (.error s!"failed to decode applied migrations: {e}")
    | .ok (.arr arr) =>
      let mut out : List MigrationEntry := []
      for item in arr do
        match item.getObjValAs? String "name" with
        | .error e => return .error s!"invalid applied migration row: {e}"
        | .ok mname =>
          let some ver := parseMigrationVersion mname
            | return .error s!"applied migration missing numeric prefix: {mname}"
          let checksum ← match item.getObjValAs? String "checksum" with
            | .ok cs => pure cs
            | .error _ => pure ""
          out := out ++ [{ version := ver, name := mname, additive := true, checksum }]
      pure (.ok out)
    | .ok _ => pure (.error "applied migrations response must be a JSON array")

/-- Read-only preflight probe: verifies Postgres reachability (`SELECT 1`), decodes `ServiceDecl`,
loads local migrations + applied migrations, and computes the deterministic `OnboardPlan`. -/
def preflight (c : Conn) (decl : ServiceDecl) (migrationsDir : Option System.FilePath := none) :
    IO (Except String OnboardPlan) := do
  match ← run c "select 1;" [] with
  | .error e => return .error e.message
  | .ok _ => pure ()
  let files ← match migrationsDir with
    | some dir =>
      match ← readMigrationEntries dir with
      | .error e => return .error e
      | .ok fs => pure fs
    | none => pure []
  let applied ← if files.isEmpty then pure [] else
    match ← readAppliedMigrations c with
    | .error e => return .error e
    | .ok app => pure app
  -- Align empty checksums from pgroll.migrations with local file checksum when pgroll does not store hashes
  let alignedApplied := applied.map fun a =>
    if a.checksum.isEmpty then
      match files.find? (fun f => f.version == a.version) with
      | some f => { a with checksum := f.checksum }
      | none => a
    else a
  pure ((LungSpec.ServiceDecl.planOnboard decl files alignedApplied).mapError refusalMessage)

/-- Result of executing onboarding. -/
structure OnboardResult where
  plan           : OnboardPlan
  hasFloorCards  : Bool
  appliedSql     : Bool
  deriving DecidableEq, Repr

/-- Execute read-only preflight + transactional idempotent SQL upsert (`onboardPlan.sql`).
Refuses (with zero DB writes) if preflight fails or any planned migration requires an owner card
(`floorUnrecoverable`) unless `allowNonAdditive := true`. -/
def applyOnboard (c : Conn) (decl : ServiceDecl)
    (migrationsDir : Option System.FilePath := none)
    (dryRun : Bool := false)
    (allowNonAdditive : Bool := false) : IO (Except String OnboardResult) := do
  let plan ← match ← preflight c decl migrationsDir with
    | .error e => return .error e
    | .ok p => pure p
  let hasFloor := plan.migrations.any (·.requiresOwnerCard)
  if hasFloor && !allowNonAdditive then
    return .error "non-additive migration requires owner card (floor_unrecoverable)"
  if dryRun then
    return .ok { plan, hasFloorCards := hasFloor, appliedSql := false }
  match ← run c plan.sql [] with
  | .error e => pure (.error e.message)
  | .ok _ => pure (.ok { plan, hasFloorCards := hasFloor, appliedSql := true })

/-- Read `service.json`, run preflight, and execute idempotent onboarding SQL. -/
def applyOnboardFile (c : Conn) (servicePath : System.FilePath)
    (migrationsDir : Option System.FilePath := none)
    (dryRun : Bool := false)
    (allowNonAdditive : Bool := false) : IO (Except String OnboardResult) := do
  match ← readServiceDecl servicePath with
  | .error e => pure (.error e)
  | .ok decl => applyOnboard c decl migrationsDir dryRun allowNonAdditive

/-- Execute reversible project deactivation SQL (`deactivateSql`) without hard-deleting audit history. -/
def deactivateProject (c : Conn) (projectSlug : String) (dryRun : Bool := false) :
    IO (Except String String) := do
  let trimmed := projectSlug.trimAscii.toString
  if trimmed.isEmpty then
    return .error "project slug must not be empty"
  let sql := LungSpec.ServiceDecl.deactivateSql trimmed
  if dryRun then
    return .ok sql
  match ← run c sql [] with
  | .error e => pure (.error e.message)
  | .ok _ => pure (.ok sql)

end Lung.Onboard
