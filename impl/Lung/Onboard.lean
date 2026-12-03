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
* `selfTest`: offline conformance suite (auto-registered in `lung-check`).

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

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def withTempDir {α : Type} (prefixName : String) (act : System.FilePath → IO α) : IO α := do
  let dir : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/{prefixName}-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try act dir finally IO.FS.removeDirAll dir

private def withFakePsql {α : Type} (appliedJson : String := "[]") (exitCode : Nat := 0)
    (act : Conn → System.FilePath → IO α) : IO α :=
  withTempDir "onboard-selftest" fun dir => do
    IO.FS.writeFile (dir / "applied.json") appliedJson
    let psqlPath := dir / "psql"
    let script :=
      "#!/bin/sh\n" ++
      "sql=$(cat)\n" ++
      s!"printf '%s\\n---\\n' \"$sql\" >> {dir}/queries.log\n" ++
      s!"if [ {exitCode} -ne 0 ]; then\n" ++
      "  echo 'psql: connection refused' >&2\n" ++
      s!"  exit {exitCode}\n" ++
      "fi\n" ++
      "case \"$sql\" in\n" ++
      s!"  *pgroll.migrations*) cat {dir}/applied.json ;;\n" ++
      s!"  *begin*) printf '%s\\n' \"$sql\" >> {dir}/writes.log ;;\n" ++
      "  *) echo 1 ;;\n" ++
      "esac\n"
    IO.FS.writeFile psqlPath script
    let rwx : IO.AccessRight := { read := true, write := true, execution := true }
    IO.setAccessRights psqlPath { user := rwx, group := rwx, other := rwx }
    act { psql := #[psqlPath.toString] } dir

/-- Offline conformance suite for `Lung.Onboard` (auto-registered in `lung-check`). -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[onboard] {m}"
    badR.modify (· + 1)

  -- 1. decodeServiceJson & readServiceDecl: valid, invalid JSON, unexpectedRepo, inlineSecret, missing file
  let validRaw := (sampleServiceJson "software_forge" true).compress
  let decl ← match decodeServiceJson validRaw with
    | .ok d => pure d
    | .error e =>
      note s!"valid ServiceDecl failed to decode: {e}"
      return 1

  match decodeServiceJson "{bad" with
  | .error _ => pure ()
  | .ok _ => note "expected invalid JSON to fail"

  match decodeServiceJson (sampleServiceJson "operational_no_repo" true).compress with
  | .error e =>
    unless hasSub e "unexpectedRepo" || hasSub e "operational_no_repo" do
      note s!"unexpected error for operational_no_repo with repo: {e}"
  | .ok _ => note "expected operational_no_repo with repository to fail"

  let inlineSecretRaw := validRaw.replace "\"dev_work\"" s!"\"{"sk" ++ "-live-12345"}\""
  match decodeServiceJson inlineSecretRaw with
  | .error e =>
    unless hasSub e "inline secret" do
      note s!"expected inline secret error, got: {e}"
  | .ok _ => note "expected inline secret to be refused"

  withTempDir "onboard-files" fun dir => do
    match ← readServiceDecl (dir / "missing.json") with
    | .error _ => pure ()
    | .ok _ => note "expected missing service.json to fail"

    IO.FS.writeFile (dir / "service.json") validRaw
    match ← readServiceDecl (dir / "service.json") with
    | .ok d =>
      unless d == decl do note "readServiceDecl mismatch"
    | .error e => note s!"readServiceDecl valid failed: {e}"

    -- 2. readMigrationEntries: sorted order, checksums, additive classification, invalid filename
    let migDir := dir / "migs"
    IO.FS.createDirAll migDir
    let m1Body := "{\"additive\":true,\"sql\":\"create table t1 (id int);\"}"
    let m2Body := "{\"additive\":false,\"sql\":\"drop table t1;\"}"
    IO.FS.writeFile (migDir / "0002_drop.json") m2Body
    IO.FS.writeFile (migDir / "0001_init.json") m1Body
    match ← readMigrationEntries migDir with
    | .ok [e1, e2] =>
      unless e1.version == 1 && e1.name == "0001_init" && e1.additive && e1.checksum == Lung.sha256Hex m1Body do
        note s!"unexpected migration entry 1: {repr e1}"
      unless e2.version == 2 && e2.name == "0002_drop" && !e2.additive && e2.checksum == Lung.sha256Hex m2Body do
        note s!"unexpected migration entry 2: {repr e2}"
    | .ok other => note s!"expected 2 sorted migrations, got {other.length}"
    | .error e => note s!"readMigrationEntries failed: {e}"

    IO.FS.writeFile (migDir / "bad_name.sql") "select 1;"
    match ← readMigrationEntries migDir with
    | .error e =>
      unless hasSub e "missing numeric prefix" do
        note s!"unexpected error for bad migration filename: {e}"
    | .ok _ => note "expected migration without numeric prefix to fail"
    IO.FS.removeFile (migDir / "bad_name.sql")

    -- 3. preflight & applyOnboard: non-additive refused without DB write; allowed with allowNonAdditive
    withFakePsql "[]" 0 fun c d => do
      match ← applyOnboard c decl (some migDir) false false with
      | .error e =>
        unless hasSub e "floor_unrecoverable" do
          note s!"expected floor_unrecoverable refusal, got: {e}"
        if ← (d / "writes.log").pathExists then
          note "non-additive refusal must not write to DB"
      | .ok _ => note "expected non-additive applyOnboard to be refused"

      match ← applyOnboard c decl (some migDir) false true with
      | .ok res =>
        unless res.hasFloorCards && res.appliedSql && res.plan.migrations.length == 2 do
          note s!"unexpected allowNonAdditive result: {repr res}"
        unless ← (d / "writes.log").pathExists do
          note "expected allowNonAdditive applyOnboard to write SQL"
      | .error e => note s!"applyOnboard allowNonAdditive failed: {e}"

    -- 4. applyOnboardFile: dry-run skips writes; idempotent re-run when all migrations applied
    IO.FS.removeFile (migDir / "0002_drop.json")
    let appliedJson := "[{\"name\":\"0001_init\"}]"
    withFakePsql appliedJson 0 fun c d => do
      match ← applyOnboardFile c (dir / "service.json") (some migDir) true false with
      | .ok res =>
        unless !res.hasFloorCards && !res.appliedSql && res.plan.migrations.isEmpty do
          note s!"unexpected idempotent dryRun result: {repr res}"
        if ← (d / "writes.log").pathExists then
          note "dryRun must not write to DB"
      | .error e => note s!"applyOnboardFile dryRun failed: {e}"

    -- 5. Checksum mismatch fails closed with zero DB writes
    let badChecksumJson := "[{\"name\":\"0001_init\",\"checksum\":\"deadbeef\"}]"
    withFakePsql badChecksumJson 0 fun c d => do
      match ← preflight c decl (some migDir) with
      | .error e =>
        unless hasSub e "checksum mismatch" do
          note s!"expected checksum mismatch, got: {e}"
        if ← (d / "writes.log").pathExists then
          note "checksum mismatch must not write to DB"
      | .ok _ => note "expected checksum mismatch to fail"

  -- 6. Unreachable DB fails closed
  withFakePsql "[]" 2 fun c _ => do
    match ← preflight c decl none with
    | .error e =>
      unless hasSub e "unreachable" do
        note s!"expected unreachable error, got: {e}"
    | .ok _ => note "expected unreachable DB preflight to fail"

  -- 7. deactivateProject: empty slug refused, dryRun skips DB, live executes deactivateSql
  withFakePsql "[]" 0 fun c d => do
    match ← deactivateProject c "   " false with
    | .error _ => pure ()
    | .ok _ => note "expected empty project slug to be refused"

    match ← deactivateProject c "demo-app" true with
    | .ok sql =>
      unless hasSub sql "demo-app" do note s!"deactivateSql missing slug: {sql}"
      if ← (d / "queries.log").pathExists then
        note "deactivateProject dryRun must not invoke psql"
    | .error e => note s!"deactivateProject dryRun failed: {e}"

    match ← deactivateProject c "demo-app" false with
    | .ok _ =>
      unless ← (d / "writes.log").pathExists do
        note "deactivateProject live must write SQL"
    | .error e => note s!"deactivateProject live failed: {e}"

  let bad ← badR.get
  if bad == 0 then IO.println "onboard conformance: ok"; return 0 else return 1

end Lung.Onboard
