import LeanJson.Compat
import LungSpec.StewardOnboardWake
import LungSpec.ServiceDecl
import Lung.Onboard
import Lung.PoolQueue

/-! # Lung.OnboardPort: thin Duty 8 steward wake I/O port over `LungSpec.StewardOnboardWake` (I-07, Duty 8)

Thin I/O boundary driving `LungSpec.StewardOnboardWake`:
* `loadOnboardInputs`: reads `service.json`, local migrations (`Lung.Onboard.readMigrationEntries`),
  applied migrations (`Lung.Onboard.readAppliedMigrations`), and DB connectivity preflight (`SELECT 1`),
  assembling `LungSpec.StewardOnboardWake.OnboardInputs` (failing closed into `preflightOk := false` or
  `serviceJson := .null` when files/DB are missing or unreadable).
* `execEffect` / `execEffects`: executes `List OnboardEffect` returned by
  `LungSpec.StewardOnboardWake.stepOnboardWake`:
  - `logDryRun`: logs structured JSON dry-run summary without touching DB or migrations.
  - `applyOnboardSql`: executes `plan.sql` transactionally via `Lung.PoolQueue.run`.
  - `applyAdditiveMigration`: records/applies an additive migration step via injectable callback
    (defaulting to an idempotent `pgroll.migrations` record upsert over `PoolQueue.Conn`).
  - `applyDeactivateSql`: executes `deactivateSql` transactionally via `Lung.PoolQueue.run`.
  - `askOwner`: persists a deduplicated 7-part `lung.asks` card via `writeAsk`.
  - `refuse`: fails closed and returns the refusal reason without executing any mutation.
* `runWake`: plans via `LungSpec.StewardOnboardWake.stepOnboardWake` and executes via `execEffects`.
* `selfTest`: offline conformance suite over fake `psql`, real temp `service.json` & migration dirs,
  exercising shadow dry-run, live additive onboard, `floor_credential`, `floor_unrecoverable`,
  inline-secret refusal, and `deactivate` (auto-discovered by `lung-check`).

Decides nothing: every floor check, `ServiceDecl` validation, migration planning, `.shadow` vs `.live`
branching, and 7-part ask construction lives in `LungSpec.StewardOnboardWake` and `LungSpec.ServiceDecl`.
-/
namespace Lung.OnboardPort

open LeanJson.Compat
open Lung.PoolQueue
open LungSpec.StewardOnboardWake

private def dryRunSummaryJson (s : OnboardDryRunSummary) : Json :=
  Json.mkObj
    [ ("project_slug", .str s.projectSlug)
    , ("action", .str s.action.toName)
    , ("project_id", .str s.projectId)
    , ("wake_key", .str s.wakeKey)
    , ("additive_migration_count", toJson s.additiveMigrationCount)
    , ("non_additive_migration_count", toJson s.nonAdditiveMigrationCount)
    , ("sql", .str s.sql) ]

/-- Executable port callbacks for executing `OnboardEffect`s (injectable for offline tests). -/
structure ExecPorts where
  logDryRun : OnboardDryRunSummary → IO Unit := fun s => IO.println (dryRunSummaryJson s).compress
  applyOnboardSql : LungSpec.ServiceDecl.OnboardPlan → IO (Except String Unit)
  applyAdditiveMigration : Nat → String → String → IO (Except String Unit)
  applyDeactivateSql : String → String → IO (Except String Unit)
  writeAsk : LungSpec.StewardAskPersist.AskPersistRow → IO (Except String Unit) := fun _ => pure (.ok ())

/-- Parameterised SQL for recording an applied additive migration idempotently when `pgroll.migrations` exists. -/
private def recordAdditiveMigrationSql : String :=
  "do $$ begin " ++
  "if to_regclass('pgroll.migrations') is not null then " ++
  "insert into pgroll.migrations (schema, name, migration, done) " ++
  "values ('lung', :'mig_name', json_build_object('checksum', :'mig_checksum', 'version', :'mig_version'::int)::jsonb, true) " ++
  "on conflict do nothing; " ++
  "end if; end $$;"

/-- Default live `ExecPorts` backed by `Lung.PoolQueue.Conn`. -/
def defaultPorts (c : Conn)
    (writeAsk : LungSpec.StewardAskPersist.AskPersistRow → IO (Except String Unit) := fun _ => pure (.ok ()))
    (logDryRun : OnboardDryRunSummary → IO Unit := fun s => IO.println (dryRunSummaryJson s).compress) :
    ExecPorts where
  logDryRun := logDryRun
  applyOnboardSql := fun plan => do
    match ← run c plan.sql [] with
    | .ok _ => pure (.ok ())
    | .error e => pure (.error e.message)
  applyAdditiveMigration := fun version name checksum => do
    match ← run c recordAdditiveMigrationSql
        [("mig_name", name), ("mig_checksum", checksum), ("mig_version", toString version)] with
    | .ok _ => pure (.ok ())
    | .error e => pure (.error e.message)
  applyDeactivateSql := fun _ sql => do
    match ← run c sql [] with
    | .ok _ => pure (.ok ())
    | .error e => pure (.error e.message)
  writeAsk := writeAsk

/-- Load `service.json`, local/applied migrations, and DB connectivity preflight into `OnboardInputs`.
Does not mutate DB or filesystem state. -/
def loadOnboardInputs (c : Conn)
    (mode : LungSpec.StewardWakes.Mode)
    (askCtx : LungSpec.StewardAskPersist.AskContext)
    (existingAsks : List LungSpec.StewardAskPersist.ExistingAsk)
    (servicePath : System.FilePath)
    (migrationsDir : Option System.FilePath := none)
    (requiresProvisioning : Bool := false)
    (isProd : Bool := false) : IO OnboardInputs := do
  let serviceJson ←
    try
      let raw ← IO.FS.readFile servicePath
      match Json.parse raw with
      | .ok j => pure j
      | .error _ => pure .null
    catch _ => pure .null
  let (localMigrations, localErr) ← match migrationsDir with
    | none => pure ([], none)
    | some dir =>
      match ← Lung.Onboard.readMigrationEntries dir with
      | .ok ms => pure (ms, none)
      | .error e => pure ([], some e)
  let (probeOk, probeErr) ← match ← run c "select 1;" [] with
    | .ok _ => pure (true, none)
    | .error e => pure (false, some s!"database unreachable: {e.message}")
  let (appliedMigrations, appErr) ←
    if !probeOk || localMigrations.isEmpty then pure ([], none)
    else
      match ← Lung.Onboard.readAppliedMigrations c with
      | .ok ms => pure (ms, none)
      | .error e => pure ([], some e)
  let preflightErr := localErr <|> probeErr <|> appErr
  pure
    { mode
      askCtx
      existingAsks
      serviceJson
      localMigrations
      appliedMigrations := LungSpec.ServiceDecl.alignAppliedChecksums localMigrations appliedMigrations
      preflightOk := preflightErr.isNone
      preflightError := preflightErr
      requiresProvisioning
      isProd }

/-- Execute one `OnboardEffect` through `ports`. -/
def execEffect (ports : ExecPorts) : OnboardEffect → IO (Except String Unit)
  | .logDryRun summary => do ports.logDryRun summary; pure (.ok ())
  | .applyOnboardSql plan => ports.applyOnboardSql plan
  | .applyAdditiveMigration v n c => ports.applyAdditiveMigration v n c
  | .applyDeactivateSql slug sql => ports.applyDeactivateSql slug sql
  | .askOwner row => ports.writeAsk row
  | .refuse reason => pure (.error reason)

/-- Execute a planned `List OnboardEffect` in order, stopping on the first error or refusal. -/
def execEffects (ports : ExecPorts) (effs : List OnboardEffect) : IO (Except String Unit) := do
  for eff in effs do
    match ← execEffect ports eff with
    | .ok () => pure ()
    | .error e => return .error e
  pure (.ok ())

/-- Plan and execute a Duty 8 `OnboardWake` via `LungSpec.StewardOnboardWake.stepOnboardWake`. -/
def runWake (ports : ExecPorts) (w : OnboardWake) (inp : OnboardInputs) :
    IO (List OnboardEffect × Except String Unit) := do
  let effs := stepOnboardWake w inp
  let res ← execEffects ports effs
  pure (effs, res)

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def withTempDir {α : Type} (tag : String) (act : System.FilePath → IO α) : IO α := do
  let dir : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/{tag}-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try act dir finally IO.FS.removeDirAll dir

private def withFakePsql {α : Type} (appliedJson : String := "[]") (exitCode : Nat := 0)
    (act : Conn → System.FilePath → IO α) : IO α :=
  withTempDir "onboard-port-psql" fun dir => do
    IO.FS.writeFile (dir / "applied.json") appliedJson
    let psqlPath := dir / "psql"
    let script :=
      "#!/bin/sh\n" ++
      "sql=$(cat)\n" ++
      s!"printf '%s\\n' \"$@\" >> {dir}/args.log\n" ++
      s!"printf '%s\\n---\\n' \"$sql\" >> {dir}/queries.log\n" ++
      s!"if [ {exitCode} -ne 0 ]; then\n" ++
      "  echo 'psql: connection refused' >&2\n" ++
      s!"  exit {exitCode}\n" ++
      "fi\n" ++
      "case \"$sql\" in\n" ++
      s!"  *pgroll.migrations*select*) cat {dir}/applied.json ;;\n" ++
      s!"  *pgroll.migrations*insert*|*begin*) printf '%s\\n' \"$sql\" >> {dir}/writes.log ;;\n" ++
      "  *) echo 1 ;;\n" ++
      "esac\n"
    IO.FS.writeFile psqlPath script
    let rwx : IO.AccessRight := { read := true, write := true, execution := true }
    IO.setAccessRights psqlPath { user := rwx, group := rwx, other := rwx }
    act { psql := #[psqlPath.toString] } dir

/-- Offline conformance suite for `Lung.OnboardPort` (auto-registered in `lung-check`). -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[onboard-port] {m}"
    badR.modify (· + 1)

  let askCtx : LungSpec.StewardAskPersist.AskContext :=
    { tenantId := "11111111-1111-4111-8111-111111111111"
      projectId := "22222222-2222-4222-8222-222222222222"
      stewardIdentityId := "33333333-3333-4333-8333-333333333333"
      wakeId := "wake-onboard-1" }
  let sampleWake (act : OnboardAction := .onboard) : OnboardWake :=
    { steward := "steward:demo-app"
      projectId := "22222222-2222-4222-8222-222222222222"
      wakeId := "wake-onboard-1"
      projectSlug := "demo-app"
      action := act
      atSec := 1000 }

  withTempDir "onboard-port-files" fun dir => do
    let validRaw := (LungSpec.ServiceDecl.sampleServiceJson "operational_no_repo" false).compress
    IO.FS.writeFile (dir / "service.json") validRaw
    let migDir := dir / "migs"
    IO.FS.createDirAll migDir
    let m1Body := "{\"additive\":true,\"sql\":\"create table t1 (id int);\"}"
    IO.FS.writeFile (migDir / "0001_init.json") m1Body

    -- 1. Shadow dry-run: loads inputs, logs summary, performs zero DB mutations
    withFakePsql "[]" 0 fun c d => do
      let inp ← loadOnboardInputs c .shadow askCtx [] (dir / "service.json") (some migDir)
      let dryR ← IO.mkRef ([] : List OnboardDryRunSummary)
      let ports := defaultPorts c (logDryRun := fun s => dryR.modify (· ++ [s]))
      let (_, res) ← runWake ports (sampleWake .onboard) inp
      match res with
      | .error e => note s!"shadow runWake failed: {e}"
      | .ok () =>
        unless (← dryR.get).length == 1 do note "shadow mode expected 1 dry-run summary"
        if ← (d / "writes.log").pathExists then note "shadow mode wrote SQL to DB"

    -- 2. Live dev/staging additive onboard: executes onboardSql + applyAdditiveMigration
    withFakePsql "[]" 0 fun c d => do
      let inp ← loadOnboardInputs c .live askCtx [] (dir / "service.json") (some migDir)
      let ports := defaultPorts c
      let (effs, res) ← runWake ports (sampleWake .onboard) inp
      match res with
      | .error e => note s!"live additive runWake failed: {e}"
      | .ok () =>
        unless effs.length == 2 do note s!"expected 2 effects (onboard + 1 additive mig), got {effs.length}"
        let writes ← if ← (d / "writes.log").pathExists then IO.FS.readFile (d / "writes.log") else pure ""
        unless hasSub writes "insert into lung.tenants" && hasSub writes "pgroll.migrations" do
          note s!"live additive writes missing expected SQL: {writes}"

    -- 3. floor_credential (requiresProvisioning = true): writes askOwner, zero DB mutations
    withFakePsql "[]" 0 fun c d => do
      let inp ← loadOnboardInputs c .live askCtx [] (dir / "service.json") (some migDir) (requiresProvisioning := true)
      let asksR ← IO.mkRef ([] : List LungSpec.StewardAskPersist.AskPersistRow)
      let ports := defaultPorts c (writeAsk := fun r => do asksR.modify (· ++ [r]); pure (.ok ()))
      let (_, res) ← runWake ports (sampleWake .onboard) inp
      match res with
      | .error e => note s!"floor_credential runWake failed: {e}"
      | .ok () =>
        let asks ← asksR.get
        unless asks.length == 1 && asks.head?.map (·.reasonCode) == some "floor_credential" do
          note s!"expected 1 floor_credential ask, got {repr asks}"
        if ← (d / "writes.log").pathExists then note "floor_credential wrote SQL to DB"

    -- 4. floor_unrecoverable (non-additive migration): writes askOwner, zero DB mutations
    let m2Body := "{\"additive\":false,\"sql\":\"drop table t1;\"}"
    IO.FS.writeFile (migDir / "0002_drop.json") m2Body
    withFakePsql "[]" 0 fun c d => do
      let inp ← loadOnboardInputs c .live askCtx [] (dir / "service.json") (some migDir)
      let asksR ← IO.mkRef ([] : List LungSpec.StewardAskPersist.AskPersistRow)
      let ports := defaultPorts c (writeAsk := fun r => do asksR.modify (· ++ [r]); pure (.ok ()))
      let (_, res) ← runWake ports (sampleWake .onboard) inp
      match res with
      | .error e => note s!"floor_unrecoverable runWake failed: {e}"
      | .ok () =>
        let asks ← asksR.get
        unless asks.length == 1 && asks.head?.map (·.reasonCode) == some "floor_unrecoverable" do
          note s!"expected 1 floor_unrecoverable ask, got {repr asks}"
        if ← (d / "writes.log").pathExists then note "floor_unrecoverable wrote SQL to DB"

    -- 5. Inline secret refusal: fails closed with zero DB mutations
    let secretRaw := validRaw.replace "\"dev_work\"" s!"\"{"sk" ++ "-live-12345"}\""
    IO.FS.writeFile (dir / "secret_service.json") secretRaw
    withFakePsql "[]" 0 fun c d => do
      let inp ← loadOnboardInputs c .live askCtx [] (dir / "secret_service.json") none
      let ports := defaultPorts c
      let (_, res) ← runWake ports (sampleWake .onboard) inp
      match res with
      | .error e =>
        unless hasSub e "inline secret" do note s!"expected inline secret refusal, got: {e}"
        if ← (d / "writes.log").pathExists then note "inline secret refusal wrote SQL to DB"
      | .ok () => note "expected inline secret to fail closed"

    -- 6. Live non-prod deactivate: executes deactivateSql
    withFakePsql "[]" 0 fun c d => do
      let inp ← loadOnboardInputs c .live askCtx [] (dir / "service.json") none
      let ports := defaultPorts c
      let (_, res) ← runWake ports (sampleWake .deactivate) inp
      match res with
      | .error e => note s!"live deactivate failed: {e}"
      | .ok () =>
        let writes ← if ← (d / "writes.log").pathExists then IO.FS.readFile (d / "writes.log") else pure ""
        unless hasSub writes "status = 'archived'" do note s!"deactivate SQL missing: {writes}"

    -- 7. Live prod onboard & prod deactivate escalate to askOwner with zero DB mutations
    withFakePsql "[]" 0 fun c d => do
      let migAddDir := dir / "migs_add"
      IO.FS.createDirAll migAddDir
      IO.FS.writeFile (migAddDir / "0001_init.json") m1Body
      let inpOnb ← loadOnboardInputs c .live askCtx [] (dir / "service.json") (some migAddDir) (isProd := true)
      let asksR ← IO.mkRef ([] : List LungSpec.StewardAskPersist.AskPersistRow)
      let ports := defaultPorts c (writeAsk := fun r => do asksR.modify (· ++ [r]); pure (.ok ()))
      let (_, resOnb) ← runWake ports (sampleWake .onboard) inpOnb
      match resOnb with
      | .error e => note s!"prod onboard runWake failed: {e}"
      | .ok () =>
        let asks ← asksR.get
        unless asks.length == 1 && asks.head?.map (·.reasonCode) == some "prod_onboard" do
          note s!"expected 1 prod_onboard ask, got {repr asks}"
      let inpDeact ← loadOnboardInputs c .live askCtx [] (dir / "service.json") none (isProd := true)
      let (_, resDeact) ← runWake ports (sampleWake .deactivate) inpDeact
      match resDeact with
      | .error e => note s!"prod deactivate runWake failed: {e}"
      | .ok () =>
        let asks ← asksR.get
        unless asks.length == 2 && asks.getLast?.map (·.reasonCode) == some "deactivate_prod" do
          note s!"expected deactivate_prod ask, got {repr asks}"
      if ← (d / "writes.log").pathExists then note "prod onboard/deactivate wrote SQL to DB"

    -- 8. DB unreachable preflight failure & wake JSON roundtrip fail closed with zero DB mutations
    withFakePsql "[]" 2 fun c d => do
      let migAddDir := dir / "migs_add"
      let inp ← loadOnboardInputs c .live askCtx [] (dir / "service.json") (some migAddDir)
      if inp.preflightOk then note "expected preflightOk = false when psql exits 2"
      let ports := defaultPorts c
      let wake := sampleWake .onboard
      unless decodeWake? (encodeWake wake) == some wake && isOnboardWake (encodeWake wake) do
        note "OnboardWake encodeWake/decodeWake? roundtrip failed"
      let (_, res) ← runWake ports wake inp
      match res with
      | .error e =>
        unless hasSub e "database unreachable" do note s!"expected database unreachable refusal, got: {e}"
        if ← (d / "writes.log").pathExists then note "db-unreachable refusal wrote SQL to DB"
      | .ok () => note "expected db-unreachable preflight to fail closed"

    -- 9. Duplicate open ask in existingAsks deduplicates cleanly without writing asks or DB mutations
    withFakePsql "[]" 0 fun c d => do
      let wake := sampleWake .onboard
      let tkey := provisioningThreadKey askCtx.projectId wake.projectSlug wake.wakeId
      let existing : List LungSpec.StewardAskPersist.ExistingAsk :=
        [{ askId := "existing-1", threadKey := tkey, status := .open }]
      let inp ← loadOnboardInputs c .live askCtx existing (dir / "service.json") none (requiresProvisioning := true)
      let asksR ← IO.mkRef ([] : List LungSpec.StewardAskPersist.AskPersistRow)
      let ports := defaultPorts c (writeAsk := fun r => do asksR.modify (· ++ [r]); pure (.ok ()))
      let (effs, res) ← runWake ports wake inp
      match res with
      | .error e => note s!"dedup runWake failed: {e}"
      | .ok () =>
        unless effs.isEmpty && (← asksR.get).isEmpty do
          note s!"expected deduplicated empty effects/asks, got effs={repr effs}"
        if ← (d / "writes.log").pathExists then note "dedup runWake wrote SQL to DB"

  let bad ← badR.get
  IO.println s!"onboard-port: {if bad == 0 then "ok" else s!"{bad} FAILED"}"
  pure (if bad == 0 then 0 else 1)

end Lung.OnboardPort
