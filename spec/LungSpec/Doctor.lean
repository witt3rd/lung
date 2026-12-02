import LeanJson.Compat
import LungSpec.QueueCli
/-! # LungSpec.Doctor: golden-path preflight diagnostic (`lung-queue doctor [--json]`)

Pure specification for `lung-queue doctor [--json]`:
checks the seven operational prerequisites of a lung deployment over a single typed DB snapshot + local credential/docker probes,
and produces typed check results with exact remediation hints.

The seven checks:
1. `db_connectivity` (`DB connectivity`): `SELECT current_user, current_database()` succeeds.
2. `pgroll_migrations` (`pgroll migrations`): `pgroll.migrations` exists and all required migrations (`0001_plan_init`..`0013_runs_holds_scoreboard`, or expected set) are `done = true`.
3. `role_grants` (`role grants`): `lung` schema exists, `lung` core functions (`send`, `claim`, `renew`, `finish`, `snapshot`, `outcomes`) exist, and the caller (`current_user`) has `EXECUTE` privilege on them (`has_function_privilege`).
4. `required_queues` (`required queues`): `pgmq.meta` exists and both `pool` and `inbox_owner` queues exist.
5. `host_profiles` (`host_profiles`): `lung.host_profiles` exists and has at least one row (plus optional `LUNG_HOST` / local hostname match check).
6. `provider_credentials` (`provider credentials`): `lung.project_providers` has configured provider bindings and/or local provider credential environment/OAuth login is present (never reading or echoing secret values).
7. `docker_images` (`docker images`): on hosts with Docker available, verifies and pulls pinned PG images from `pool/PGIMAGE` and `pool/PGIMAGE.plain`.

Design rules:
* Code decides; no prose heuristics, no regex over human-readable logs.
* Never echoes or logs raw secret values (only reports which env var / OAuth file / DB ref is present or missing).
* Generic: no machine, network address, project, person, or vendor is hardcoded.
* Uses `LeanJson.Compat` (never `Lean.Data.Json`).

Proved (each beside a non-vacuity witness):
* `evaluate_all_ok`: when all seven probe inputs satisfy their preconditions, `evaluate` produces `ok = true`, `failCount = 0`, and `exitCode = 0`.
* `evaluate_fail_exits_nonzero`: if `dbReachable = true` and any check has `status = .fail`, `evaluate` produces `ok = false` and `exitCode = 1`.
* `evaluate_db_down_exits_three`: when `dbReachable = false`, `evaluate` marks `ok = false` and `exitCode = 3` (`QueueCli.exitUnreachable`).
* `evaluate_checks_length`: `evaluate` always returns all 7 named checks in deterministic order. -/
namespace LungSpec.Doctor
open LeanJson.Compat

/-- Outcome of a single diagnostic check. -/
inductive CheckStatus where
  | pass
  | warn
  | fail
  deriving DecidableEq, Repr

def CheckStatus.word : CheckStatus → String
  | .pass => "pass"
  | .warn => "warn"
  | .fail => "fail"

/-- A single diagnostic check result with an exact remediation hint when not passing. -/
structure CheckResult where
  name        : String
  status      : CheckStatus
  detail      : String
  remediation : Option String := none
  deriving DecidableEq, Repr

/-- Full diagnostic report. -/
structure Report where
  ok          : Bool
  checks      : List CheckResult
  passCount   : Nat
  warnCount   : Nat
  failCount   : Nat
  deriving DecidableEq, Repr

/-- Required `pgroll` migrations (from `pool/migrations/`). -/
def requiredMigrations : List String :=
  [ "0001_plan_init"
  , "0002_host_profiles"
  , "0003_outcome_indexes"
  , "0004_incidents_lineage"
  , "0005_projects"
  , "0006_fractal_scopes"
  , "0007_steward_reports_narrative"
  , "0008_key_results"
  , "0009_scope_rollup_contains"
  , "0010_work_deliverables_unique_sha"
  , "0011_limits_allowances"
  , "0012_identities_profiles"
  , "0013_runs_holds_scoreboard" ]

/-- Required `pgmq` queues. -/
def requiredQueues : List String :=
  ["pool", "inbox_owner"]

/-- Required `lung.*` queue functions for role grants. -/
def requiredFunctions : List String :=
  [ "lung.send(text,text,jsonb,integer)"
  , "lung.claim(text,text,integer)"
  , "lung.renew(text,bigint,integer,integer)"
  , "lung.finish(text,bigint,integer,jsonb)"
  , "lung.snapshot(text)"
  , "lung.outcomes(text)" ]

/-- Local Docker image preflight status for pinned images (`pool/PGIMAGE`, `pool/PGIMAGE.plain`). -/
structure DockerImageProbe where
  dockerAvailable    : Bool := false
  expectedImages     : List String := []
  missingImages      : List String := []
  pulledImages       : List String := []
  pullFailures       : List String := []
  deriving DecidableEq, Repr

/-- Typed probe inputs gathered by the boundary (`Lung.PoolQueue`). -/
structure ProbeData where
  dbReachable        : Bool
  dbError            : Option String := none
  currentUser        : String := ""
  currentDb          : String := ""
  pgrollSchemaExists : Bool := false
  appliedMigrations  : List String := []
  pendingMigrations  : List String := []
  lungSchemaExists   : Bool := false
  missingFunctions   : List String := []
  ungrantedFunctions : List String := []
  pgmqMetaExists     : Bool := false
  existingQueues     : List String := []
  hostProfilesExists : Bool := false
  hostProfileCount   : Nat := 0
  hostProfileIds     : List String := []
  currentHostId      : Option String := none
  providersTableExists : Bool := false
  providerCount      : Nat := 0
  providerCredRefs   : List (String × String) := []   -- (credential_source, credential_ref)
  hasLungApiKey      : Bool := false
  hasOpenRouterKey   : Bool := false
  hasCopilotLogin    : Bool := false
  dockerImages       : DockerImageProbe := {}
  deriving DecidableEq, Repr

/-- Typed DB snapshot decoded from the single SQL probe query. -/
def decodeDbSnapshot (raw : String) (credEnv : Bool × Bool × Bool) (hostId : Option String)
    (dockerImages : DockerImageProbe := {}) : Except String ProbeData := do
  let j ← Json.parse raw
  let currentUser ← j.getObjValAs? String "current_user"
  let currentDb ← j.getObjValAs? String "current_db"
  let pgrollSchemaExists ← j.getObjValAs? Bool "pgroll_schema_exists"
  let appliedMigrations ← match j.getObjVal? "applied_migrations" with
    | .ok (.arr a) => a.toList.mapM (·.getStr?)
    | .ok .null | .error _ => .ok []
    | .ok _ => .error "applied_migrations must be an array"
  let pendingMigrations ← match j.getObjVal? "pending_migrations" with
    | .ok (.arr a) => a.toList.mapM (·.getStr?)
    | .ok .null | .error _ => .ok []
    | .ok _ => .error "pending_migrations must be an array"
  let lungSchemaExists ← j.getObjValAs? Bool "lung_schema_exists"
  let missingFunctions ← match j.getObjVal? "missing_functions" with
    | .ok (.arr a) => a.toList.mapM (·.getStr?)
    | .ok .null | .error _ => .ok []
    | .ok _ => .error "missing_functions must be an array"
  let ungrantedFunctions ← match j.getObjVal? "ungranted_functions" with
    | .ok (.arr a) => a.toList.mapM (·.getStr?)
    | .ok .null | .error _ => .ok []
    | .ok _ => .error "ungranted_functions must be an array"
  let pgmqMetaExists ← j.getObjValAs? Bool "pgmq_meta_exists"
  let existingQueues ← match j.getObjVal? "existing_queues" with
    | .ok (.arr a) => a.toList.mapM (·.getStr?)
    | .ok .null | .error _ => .ok []
    | .ok _ => .error "existing_queues must be an array"
  let hostProfilesExists ← j.getObjValAs? Bool "host_profiles_exists"
  let hostProfileCount ← j.getObjValAs? Nat "host_profile_count"
  let hostProfileIds ← match j.getObjVal? "host_profile_ids" with
    | .ok (.arr a) => a.toList.mapM (·.getStr?)
    | .ok .null | .error _ => .ok []
    | .ok _ => .error "host_profile_ids must be an array"
  let providersTableExists ← j.getObjValAs? Bool "providers_table_exists"
  let providerCount ← j.getObjValAs? Nat "provider_count"
  let providerCredRefs ← match j.getObjVal? "provider_creds" with
    | .ok (.arr a) => a.toList.mapM fun item => do
      let src ← item.getObjValAs? String "credential_source"
      let ref ← item.getObjValAs? String "credential_ref"
      pure (src, ref)
    | .ok .null | .error _ => .ok []
    | .ok _ => .error "provider_creds must be an array"
  pure {
    dbReachable := true
    currentUser, currentDb
    pgrollSchemaExists, appliedMigrations, pendingMigrations
    lungSchemaExists, missingFunctions, ungrantedFunctions
    pgmqMetaExists, existingQueues
    hostProfilesExists, hostProfileCount, hostProfileIds
    currentHostId := hostId
    providersTableExists, providerCount, providerCredRefs
    hasLungApiKey := credEnv.1
    hasOpenRouterKey := credEnv.2.1
    hasCopilotLogin := credEnv.2.2
    dockerImages
  }

/-- Single read-only SQL query returning all DB-side diagnostic facts as one JSON object. -/
def probeSql : String :=
  "select json_build_object(" ++
    "'current_user', current_user, " ++
    "'current_db', current_database(), " ++
    "'pgroll_schema_exists', exists(select 1 from information_schema.schemata where schema_name = 'pgroll'), " ++
    "'applied_migrations', case when to_regclass('pgroll.migrations') is not null then coalesce((select json_agg(name order by name) from pgroll.migrations where done = true), '[]'::json) else '[]'::json end, " ++
    "'pending_migrations', case when to_regclass('pgroll.migrations') is not null then coalesce((select json_agg(name order by name) from pgroll.migrations where done = false), '[]'::json) else '[]'::json end, " ++
    "'lung_schema_exists', exists(select 1 from information_schema.schemata where schema_name = 'lung'), " ++
    "'missing_functions', coalesce((select json_agg(f.sig order by f.sig) from (values " ++
      "('lung.send(text,text,jsonb,integer)'), " ++
      "('lung.claim(text,text,integer)'), " ++
      "('lung.renew(text,bigint,integer,integer)'), " ++
      "('lung.finish(text,bigint,integer,jsonb)'), " ++
      "('lung.snapshot(text)'), " ++
      "('lung.outcomes(text)')" ++
    ") as f(sig) where to_regprocedure(f.sig) is null), '[]'::json), " ++
    "'ungranted_functions', coalesce((select json_agg(f.sig order by f.sig) from (values " ++
      "('lung.send(text,text,jsonb,integer)'), " ++
      "('lung.claim(text,text,integer)'), " ++
      "('lung.renew(text,bigint,integer,integer)'), " ++
      "('lung.finish(text,bigint,integer,jsonb)'), " ++
      "('lung.snapshot(text)'), " ++
      "('lung.outcomes(text)')" ++
    ") as f(sig) where to_regprocedure(f.sig) is not null and not has_function_privilege(current_user, to_regprocedure(f.sig), 'EXECUTE')), '[]'::json), " ++
    "'pgmq_meta_exists', to_regclass('pgmq.meta') is not null, " ++
    "'existing_queues', case when to_regclass('pgmq.meta') is not null then coalesce((select json_agg(queue_name order by queue_name) from pgmq.meta where queue_name in ('pool', 'inbox_owner')), '[]'::json) else '[]'::json end, " ++
    "'host_profiles_exists', to_regclass('lung.host_profiles') is not null, " ++
    "'host_profile_count', case when to_regclass('lung.host_profiles') is not null then (select count(*)::int from lung.host_profiles) else 0 end, " ++
    "'host_profile_ids', case when to_regclass('lung.host_profiles') is not null then coalesce((select json_agg(host_id order by host_id) from lung.host_profiles), '[]'::json) else '[]'::json end, " ++
    "'providers_table_exists', to_regclass('lung.project_providers') is not null, " ++
    "'provider_count', case when to_regclass('lung.project_providers') is not null then (select count(*)::int from lung.project_providers) else 0 end, " ++
    "'provider_creds', case when to_regclass('lung.project_providers') is not null then coalesce((select json_agg(json_build_object('credential_source', credential_source, 'credential_ref', credential_ref) order by project_id, priority) from lung.project_providers), '[]'::json) else '[]'::json end" ++
  ")::text"

def checkDbConnectivity (p : ProbeData) : CheckResult :=
  if p.dbReachable then
    { name := "db_connectivity"
    , status := .pass
    , detail := s!"connected as {p.currentUser} to {p.currentDb}" }
  else
    let errDetail := match p.dbError with
      | some e => e
      | none => "connection failed"
    { name := "db_connectivity"
    , status := .fail
    , detail := errDetail
    , remediation := some "Verify PGHOST/PGPORT/PGDATABASE/PGUSER (or LUNG_POOL_HOST/LUNG_POOL_PORT/LUNG_POOL_DB/LUNG_POOL_USER) and PGPASSFILE/PGPASSWORD, then test with: lung-queue ping" }

def checkPgrollMigrations (p : ProbeData) : CheckResult :=
  if !p.dbReachable then
    { name := "pgroll_migrations"
    , status := .fail
    , detail := "skipped (database unreachable)"
    , remediation := some "Restore database connectivity first, then run: pgroll init --pgroll-schema pgroll && pgroll migrate pool/migrations --pgroll-schema pgroll --schema lung --complete" }
  else if !p.pgrollSchemaExists then
    { name := "pgroll_migrations"
    , status := .fail
    , detail := "pgroll.migrations not initialized"
    , remediation := some "Initialize pgroll and apply migrations: pgroll init --postgres-url \"$PG_URL\" --pgroll-schema pgroll && pgroll migrate pool/migrations --postgres-url \"$PG_URL\" --pgroll-schema pgroll --schema lung --complete" }
  else if !p.pendingMigrations.isEmpty then
    let pending := ", ".intercalate p.pendingMigrations
    { name := "pgroll_migrations"
    , status := .fail
    , detail := s!"uncompleted migrations: {pending}"
    , remediation := some "Complete or roll back active pgroll migrations: pgroll complete --postgres-url \"$PG_URL\" --pgroll-schema pgroll" }
  else
    let missing := requiredMigrations.filter (fun m => !(p.appliedMigrations.contains m))
    if missing.isEmpty then
      { name := "pgroll_migrations"
      , status := .pass
      , detail := s!"{p.appliedMigrations.length} applied (" ++ ", ".intercalate requiredMigrations ++ ")" }
    else
      let missingStr := ", ".intercalate missing
      { name := "pgroll_migrations"
      , status := .fail
      , detail := s!"missing migrations: {missingStr}"
      , remediation := some "Apply pending migrations: pgroll migrate pool/migrations --postgres-url \"$PG_URL\" --pgroll-schema pgroll --schema lung --complete" }

def checkRoleGrants (p : ProbeData) : CheckResult :=
  if !p.dbReachable then
    { name := "role_grants"
    , status := .fail
    , detail := "skipped (database unreachable)"
    , remediation := some "Restore database connectivity, then apply: psql -f pool/sql/lung.sql && psql -f pool/sql/grants.sql" }
  else if !p.lungSchemaExists then
    { name := "role_grants"
    , status := .fail
    , detail := "schema lung does not exist"
    , remediation := some "Apply queue layer and grants as admin: psql -f pool/sql/pgmq.sql && psql -f pool/sql/lung.sql && psql -f pool/sql/grants.sql" }
  else if !p.missingFunctions.isEmpty then
    { name := "role_grants"
    , status := .fail
    , detail := "missing lung functions: " ++ ", ".intercalate p.missingFunctions
    , remediation := some "Apply queue layer functions and grants as admin: psql -f pool/sql/lung.sql && psql -f pool/sql/grants.sql" }
  else if !p.ungrantedFunctions.isEmpty then
    { name := "role_grants"
    , status := .fail
    , detail := s!"role {p.currentUser} lacks EXECUTE on: " ++ ", ".intercalate p.ungrantedFunctions
    , remediation := some s!"Grant lung_host (or execute privileges) to {p.currentUser}: psql -f pool/sql/grants.sql && psql -c \"grant lung_host to {p.currentUser};\"" }
  else
    { name := "role_grants"
    , status := .pass
    , detail := s!"role {p.currentUser} has EXECUTE on all {requiredFunctions.length} required lung.* functions" }

def checkRequiredQueues (p : ProbeData) : CheckResult :=
  if !p.dbReachable then
    { name := "required_queues"
    , status := .fail
    , detail := "skipped (database unreachable)"
    , remediation := some "Restore database connectivity, then open required queues: lung-queue open pool && lung-queue open inbox_owner" }
  else if !p.pgmqMetaExists then
    { name := "required_queues"
    , status := .fail
    , detail := "pgmq.meta does not exist"
    , remediation := some "Install pgmq and queue functions, then open queues: psql -f pool/sql/pgmq.sql && psql -f pool/sql/lung.sql && lung-queue open pool && lung-queue open inbox_owner" }
  else
    let missing := requiredQueues.filter (fun q => !(p.existingQueues.contains q))
    if missing.isEmpty then
      { name := "required_queues"
      , status := .pass
      , detail := "queues present: " ++ ", ".intercalate requiredQueues }
    else
      let cmds := " && ".intercalate (missing.map fun q => s!"lung-queue open {q}")
      { name := "required_queues"
      , status := .fail
      , detail := "missing queues: " ++ ", ".intercalate missing
      , remediation := some s!"Create missing queue(s): {cmds}" }

def checkHostProfiles (p : ProbeData) : CheckResult :=
  if !p.dbReachable then
    { name := "host_profiles"
    , status := .fail
    , detail := "skipped (database unreachable)"
    , remediation := some "Restore database connectivity, then import host profile(s): lung-queue hosts import host.json" }
  else if !p.hostProfilesExists then
    { name := "host_profiles"
    , status := .fail
    , detail := "table lung.host_profiles does not exist"
    , remediation := some "Apply migration 0002_host_profiles via pgroll, then import: lung-queue hosts import host.json" }
  else if p.hostProfileCount == 0 then
    { name := "host_profiles"
    , status := .fail
    , detail := "lung.host_profiles has 0 rows"
    , remediation := some "Import at least one host profile: lung-queue hosts import host.json" }
  else
    match p.currentHostId with
    | some hid =>
      if p.hostProfileIds.contains hid then
        { name := "host_profiles"
        , status := .pass
        , detail := s!"{p.hostProfileCount} host profile(s) configured (includes current host {hid})" }
      else
        { name := "host_profiles"
        , status := .warn
        , detail := s!"{p.hostProfileCount} host profile(s) configured, but current host '{hid}' is not in lung.host_profiles"
        , remediation := some s!"Add/import profile for host '{hid}' or set LUNG_HOST: lung-queue hosts import host.json" }
    | none =>
      { name := "host_profiles"
      , status := .pass
      , detail := s!"{p.hostProfileCount} host profile(s) configured (" ++ ", ".intercalate p.hostProfileIds ++ ")" }

def checkProviderCredentials (p : ProbeData) : CheckResult :=
  let hasLocalEnv := p.hasLungApiKey || p.hasOpenRouterKey || p.hasCopilotLogin
  let localSources : List String :=
    (if p.hasLungApiKey then ["LUNG_API_KEY"] else []) ++
    (if p.hasOpenRouterKey then ["OPENROUTER_API_KEY"] else []) ++
    (if p.hasCopilotLogin then ["copilot-oauth"] else [])
  if !p.dbReachable then
    if hasLocalEnv then
      { name := "provider_credentials"
      , status := .warn
      , detail := "local credential source(s) present (" ++ ", ".intercalate localSources ++ "); DB provider bindings unchecked (database unreachable)"
      , remediation := some "Restore database connectivity to verify lung.project_providers" }
    else
      { name := "provider_credentials"
      , status := .fail
      , detail := "database unreachable and no local provider credentials found (LUNG_API_KEY, OPENROUTER_API_KEY, or copilot OAuth login)"
      , remediation := some "Set OPENROUTER_API_KEY / LUNG_API_KEY (via secret manager, e.g. doppler run -- ...) or run: lung-agent auth login" }
  else if !p.providersTableExists then
    { name := "provider_credentials"
    , status := .fail
    , detail := "table lung.project_providers does not exist"
    , remediation := some "Apply migration 0001_plan_init via pgroll, then import providers: lung-queue providers import providers.json" }
  else if p.providerCount == 0 && !hasLocalEnv then
    { name := "provider_credentials"
    , status := .fail
    , detail := "no rows in lung.project_providers and no local provider credentials (LUNG_API_KEY, OPENROUTER_API_KEY, or copilot OAuth login)"
    , remediation := some "Import project provider config: lung-queue providers import providers.json, and ensure secret scope (OPENROUTER_API_KEY / LUNG_API_KEY) or OAuth login (lung-agent auth login) is configured" }
  else if p.providerCount == 0 && hasLocalEnv then
    { name := "provider_credentials"
    , status := .warn
    , detail := "local credential(s) present (" ++ ", ".intercalate localSources ++ "), but lung.project_providers has 0 rows"
    , remediation := some "Import per-project provider config: lung-queue providers import providers.json" }
  else
    -- DB providers exist; verify local credentials if any scope/login bindings exist or warn if none locally
    let refs := p.providerCredRefs.map (fun (s, r) => s!"{s}:{r}")
    let needsLogin := p.providerCredRefs.any (fun (s, _) => s == "login")
    let needsScope := p.providerCredRefs.any (fun (s, _) => s == "scope")
    if needsLogin && !p.hasCopilotLogin && !p.hasLungApiKey && !p.hasOpenRouterKey then
      { name := "provider_credentials"
      , status := .warn
      , detail := s!"{p.providerCount} DB provider(s) (" ++ ", ".intercalate refs ++ "), but no local OAuth login or API key env detected in this shell"
      , remediation := some "Run under secret scope (doppler run -- ...) or authenticate OAuth: lung-agent auth login" }
    else if needsScope && !p.hasLungApiKey && !p.hasOpenRouterKey && !p.hasCopilotLogin then
      { name := "provider_credentials"
      , status := .warn
      , detail := s!"{p.providerCount} DB provider(s) (" ++ ", ".intercalate refs ++ "), but LUNG_API_KEY/OPENROUTER_API_KEY not set in current environment"
      , remediation := some "Run worker/CLI via configured secret scope launcher (e.g. doppler run -p fleet -c dev_work -- ...)" }
    else
      let localNote := if localSources.isEmpty then "broker/DB-ref" else ", ".intercalate localSources
      { name := "provider_credentials"
      , status := .pass
      , detail := s!"{p.providerCount} DB provider(s) (" ++ ", ".intercalate refs ++ s!"); local env: {localNote}" }

def checkDockerImages (p : ProbeData) : CheckResult :=
  let d := p.dockerImages
  if d.expectedImages.isEmpty then
    { name := "docker_images"
    , status := .pass
    , detail := "no pinned PG images configured" }
  else if !d.dockerAvailable then
    { name := "docker_images"
    , status := .warn
    , detail := "docker daemon not available (skipped pinned image check)"
    , remediation := some "On docker hosts, ensure docker is running and pull pinned images from pool/PGIMAGE and pool/PGIMAGE.plain" }
  else if !d.pullFailures.isEmpty then
    let failed := ", ".intercalate d.pullFailures
    { name := "docker_images"
    , status := .fail
    , detail := s!"missing pinned image(s) failed to pull: {failed}"
    , remediation := some "Verify registry/network access on this docker host and run: docker pull <image> for pool/PGIMAGE and pool/PGIMAGE.plain" }
  else if !d.pulledImages.isEmpty then
    let pulled := ", ".intercalate d.pulledImages
    { name := "docker_images"
    , status := .pass
    , detail := s!"all {d.expectedImages.length} pinned image(s) present (pulled missing: {pulled})" }
  else if !d.missingImages.isEmpty then
    let missing := ", ".intercalate d.missingImages
    { name := "docker_images"
    , status := .fail
    , detail := s!"missing pinned image(s): {missing}"
    , remediation := some "Pull missing pinned images from pool/PGIMAGE and pool/PGIMAGE.plain" }
  else
    { name := "docker_images"
    , status := .pass
    , detail := s!"all {d.expectedImages.length} pinned image(s) present" }

/-- Evaluate all seven golden-path checks in fixed order. -/
def evaluate (p : ProbeData) : Report :=
  let checks :=
    [ checkDbConnectivity p
    , checkPgrollMigrations p
    , checkRoleGrants p
    , checkRequiredQueues p
    , checkHostProfiles p
    , checkProviderCredentials p
    , checkDockerImages p ]
  let passCount := (checks.filter (·.status == .pass)).length
  let warnCount := (checks.filter (·.status == .warn)).length
  let failCount := (checks.filter (·.status == .fail)).length
  { ok := failCount == 0
  , checks
  , passCount
  , warnCount
  , failCount }

/-- Exit code for a `Report`: 0 when `ok = true`, 3 when DB unreachable, else 1. -/
def Report.exitCode (p : ProbeData) (r : Report) : Nat :=
  if !p.dbReachable then QueueCli.exitUnreachable
  else if r.ok then QueueCli.exitOk
  else 1

private def optStrJson : Option String → Json
  | none => Json.null
  | some s => Json.str s

private def checkToJson (c : CheckResult) : Json :=
  Json.mkObj
    [ ("name", Json.str c.name)
    , ("status", Json.str c.status.word)
    , ("detail", Json.str c.detail)
    , ("remediation", optStrJson c.remediation) ]

/-- Render `Report` as deterministic compact JSON. -/
def renderJson (r : Report) : String :=
  let obj := Json.mkObj
    [ ("ok", Json.bool r.ok)
    , ("pass_count", toJson r.passCount)
    , ("warn_count", toJson r.warnCount)
    , ("fail_count", toJson r.failCount)
    , ("checks", Json.arr (r.checks.map checkToJson).toArray) ]
  obj.compress

/-- Render `Report` as human-readable diagnostic output with exact remediation hints. -/
def renderHuman (r : Report) : String :=
  let badge : CheckStatus → String
    | .pass => "[PASS]"
    | .warn => "[WARN]"
    | .fail => "[FAIL]"
  let lines := r.checks.flatMap fun c =>
    let head := s!"{badge c.status} {c.name}: {c.detail}"
    match c.remediation with
    | some rem => [head, s!"       fix: {rem}"]
    | none => [head]
  let summary := s!"doctor: {r.passCount} passed, {r.warnCount} warnings, {r.failCount} failed (ok={r.ok})"
  "
".intercalate (["# Lung Doctor"] ++ lines ++ [summary])

/-! ## Pure Docker-image probe logic and program over ports -/

/-- Relative paths of the pinned Postgres image files inside a repository root. -/
def pinnedImageFiles : List String :=
  ["pool/PGIMAGE", "pool/PGIMAGE.plain"]

/-- Paths to check for pinned Postgres image files under `repoRoot` (defaulting to `.`). -/
def pinnedImagePaths (repoRoot : Option String) : List String :=
  let root := (QueueCli.nonEmpty repoRoot).getD "."
  pinnedImageFiles.map fun rel => s!"{root}/{rel}"

/-- Parse trimmed, non-empty image names from the contents of pinned image files. -/
def expectedImagesOfContents (contents : List (Option String)) : List String :=
  contents.filterMap fun opt =>
    opt.bind fun txt => QueueCli.nonEmpty (some txt.trimAscii.toString)

/-- Pure classification of inspected/pulled image outcomes into a `DockerImageProbe` (for `expectedImages` non-empty, docker available). -/
def classifyDockerImages (expectedImages : List String)
    (inspectOk : String → Bool) (pullOk : String → Bool) : DockerImageProbe :=
  let rec loop (rest : List String)
      (missing pulled pullFailures : List String) : DockerImageProbe :=
    match rest with
    | [] =>
      { dockerAvailable := true
      , expectedImages
      , missingImages := missing
      , pulledImages := pulled
      , pullFailures }
    | img :: tail =>
      if inspectOk img then
        loop tail missing pulled pullFailures
      else if pullOk img then
        loop tail (missing ++ [img]) (pulled ++ [img]) pullFailures
      else
        loop tail (missing ++ [img]) pulled (pullFailures ++ [img])
  loop expectedImages [] [] []

/-- Probe Docker daemon availability, inspect each expected image, and pull missing ones via ports. -/
def probeDockerImagesM {m : Type → Type} [Monad m]
    (readMaybeFile : String → m (Option String))
    (dockerInfoOk : m Bool)
    (dockerInspectOk : String → m Bool)
    (dockerPullOk : String → m Bool)
    (repoRoot : Option String) : m DockerImageProbe := do
  let contents ← (pinnedImagePaths repoRoot).mapM readMaybeFile
  let expectedImages := expectedImagesOfContents contents
  if expectedImages.isEmpty then
    return { expectedImages := [] }
  if !(← dockerInfoOk) then
    return { dockerAvailable := false, expectedImages }
  let rec loop (rest : List String)
      (missing pulled pullFailures : List String) : m (List String × List String × List String) := do
    match rest with
    | [] => pure (missing, pulled, pullFailures)
    | img :: tail =>
      if ← dockerInspectOk img then
        loop tail missing pulled pullFailures
      else if ← dockerPullOk img then
        loop tail (missing ++ [img]) (pulled ++ [img]) pullFailures
      else
        loop tail (missing ++ [img]) pulled (pullFailures ++ [img])
  let (missingImages, pulledImages, pullFailures) ← loop expectedImages [] [] []
  pure { dockerAvailable := true, expectedImages, missingImages, pulledImages, pullFailures }

structure Ports (m : Type → Type) where
  probeDb          : m (Except QueueCli.Err String)
  readCredEnv      : m (Bool × Bool × Bool)   -- (LUNG_API_KEY set, OPENROUTER_API_KEY set, copilot login exists)
  readHostId       : m (Option String)
  readMaybeFile    : String → m (Option String)
  dockerInfoOk     : m Bool
  dockerInspectOk  : String → m Bool
  dockerPullOk     : String → m Bool
  repoRoot         : m (Option String)
  out              : String → m Unit
  errLine          : String → m Unit

def runDoctor {m : Type → Type} [Monad m] (p : Ports m) (asJson : Bool) : m Nat := do
  let credEnv ← p.readCredEnv
  let hostId ← p.readHostId
  let repoRoot ← p.repoRoot
  let dockerImages ← probeDockerImagesM p.readMaybeFile p.dockerInfoOk p.dockerInspectOk p.dockerPullOk repoRoot
  let probe ← match ← p.probeDb with
    | .error (.unreachable msg) =>
      pure { dbReachable := false
           , dbError := some msg
           , currentHostId := hostId
           , hasLungApiKey := credEnv.1
           , hasOpenRouterKey := credEnv.2.1
           , hasCopilotLogin := credEnv.2.2
           , dockerImages : ProbeData }
    | .error (.refused msg) =>
      pure { dbReachable := false
           , dbError := some msg
           , currentHostId := hostId
           , hasLungApiKey := credEnv.1
           , hasOpenRouterKey := credEnv.2.1
           , hasCopilotLogin := credEnv.2.2
           , dockerImages : ProbeData }
    | .ok raw =>
      match decodeDbSnapshot raw credEnv hostId dockerImages with
      | .ok pd => pure pd
      | .error msg =>
        pure { dbReachable := false
             , dbError := some s!"invalid diagnostic snapshot: {msg}"
             , currentHostId := hostId
             , hasLungApiKey := credEnv.1
             , hasOpenRouterKey := credEnv.2.1
             , hasCopilotLogin := credEnv.2.2
             , dockerImages : ProbeData }
  let report := evaluate probe
  if asJson then
    p.out (renderJson report)
  else
    p.out (renderHuman report)
  pure (report.exitCode probe)

/-! ## Theorems and Non-Vacuity Witnesses -/

/-- `evaluate` always produces all 7 checks in fixed order. -/
theorem evaluate_checks_length (p : ProbeData) :
    (evaluate p).checks.length = 7 := by
  simp [evaluate]

/-- When all 7 checks pass (or warn), `ok = true`, `failCount = 0`, and `exitCode = 0`. -/
theorem evaluate_all_ok (p : ProbeData)
    (hdb : p.dbReachable = true)
    (hmig : (checkPgrollMigrations p).status ≠ .fail)
    (hgrant : (checkRoleGrants p).status ≠ .fail)
    (hq : (checkRequiredQueues p).status ≠ .fail)
    (hhp : (checkHostProfiles p).status ≠ .fail)
    (hprov : (checkProviderCredentials p).status ≠ .fail)
    (hdoc : (checkDockerImages p).status ≠ .fail) :
    (evaluate p).ok = true ∧ (evaluate p).failCount = 0 ∧ (evaluate p).exitCode p = 0 := by
  have h1 : (checkDbConnectivity p).status = .pass := by simp [checkDbConnectivity, hdb]
  simp only [evaluate, List.filter_cons]
  have hf1 : ((checkDbConnectivity p).status == .fail) = false := by simp [h1]
  have hf2 : ((checkPgrollMigrations p).status == .fail) = false := by cases h : (checkPgrollMigrations p).status <;> simp_all
  have hf3 : ((checkRoleGrants p).status == .fail) = false := by cases h : (checkRoleGrants p).status <;> simp_all
  have hf4 : ((checkRequiredQueues p).status == .fail) = false := by cases h : (checkRequiredQueues p).status <;> simp_all
  have hf5 : ((checkHostProfiles p).status == .fail) = false := by cases h : (checkHostProfiles p).status <;> simp_all
  have hf6 : ((checkProviderCredentials p).status == .fail) = false := by cases h : (checkProviderCredentials p).status <;> simp_all
  have hf7 : ((checkDockerImages p).status == .fail) = false := by cases h : (checkDockerImages p).status <;> simp_all
  simp [hf1, hf2, hf3, hf4, hf5, hf6, hf7, Report.exitCode, hdb, QueueCli.exitOk]

/-- If `dbReachable = true` and any check fails, `evaluate` produces `ok = false` and `exitCode = 1`. -/
theorem evaluate_fail_exits_nonzero (p : ProbeData) (hdb : p.dbReachable = true)
    (c : CheckResult) (hc : c ∈ (evaluate p).checks) (hfail : c.status = .fail) :
    (evaluate p).ok = false ∧ (evaluate p).exitCode p = 1 := by
  have hmem : c ∈ (evaluate p).checks.filter (·.status == .fail) :=
    List.mem_filter.mpr ⟨hc, by simp [hfail]⟩
  have hpos : 0 < ((evaluate p).checks.filter (·.status == .fail)).length :=
    List.length_pos_of_mem hmem
  have hfc : (evaluate p).failCount = ((evaluate p).checks.filter (·.status == .fail)).length := rfl
  have hok : (evaluate p).ok = false := by
    change ((evaluate p).failCount == 0) = false
    rw [hfc]
    exact beq_false_of_ne (Nat.ne_of_gt hpos)
  refine ⟨hok, ?_⟩
  simp [Report.exitCode, hdb, hok]

/-- Whenever DB connectivity fails, `evaluate` marks `ok = false` and `exitCode = 3`. -/
theorem evaluate_db_down_exits_three (p : ProbeData) (hdown : p.dbReachable = false) :
    (evaluate p).ok = false ∧ (evaluate p).exitCode p = QueueCli.exitUnreachable := by
  have h1 : (checkDbConnectivity p).status = .fail := by simp [checkDbConnectivity, hdown]
  simp [evaluate, h1, Report.exitCode, hdown]

/-- Non-vacuity witness: healthy deployment passes all 6 checks with exit 0. -/
def sampleHealthyProbe : ProbeData :=
  { dbReachable := true
  , currentUser := "h_worker01"
  , currentDb := "lung"
  , pgrollSchemaExists := true
  , appliedMigrations := requiredMigrations
  , pendingMigrations := []
  , lungSchemaExists := true
  , missingFunctions := []
  , ungrantedFunctions := []
  , pgmqMetaExists := true
  , existingQueues := requiredQueues
  , hostProfilesExists := true
  , hostProfileCount := 1
  , hostProfileIds := ["worker-01"]
  , currentHostId := some "worker-01"
  , providersTableExists := true
  , providerCount := 1
  , providerCredRefs := [("scope", "openrouter-dev-work")]
  , hasLungApiKey := false
  , hasOpenRouterKey := true
  , hasCopilotLogin := false
  , dockerImages :=
    { dockerAvailable := true
    , expectedImages := ["ghcr.io/pgmq/pg17-pgmq:v1.13.1@sha256:94138", "pgvector/pgvector:pg16"] } }

example : (evaluate sampleHealthyProbe).ok = true := by decide +kernel
example : (evaluate sampleHealthyProbe).failCount = 0 := by decide +kernel
example : (evaluate sampleHealthyProbe).exitCode sampleHealthyProbe = 0 := by decide +kernel

/-- Non-vacuity witness: missing `inbox_owner` and missing `pgroll` fail with exact remediation hints. -/
def sampleBrokenProbe : ProbeData :=
  { dbReachable := true
  , currentUser := "h_worker01"
  , currentDb := "lung"
  , pgrollSchemaExists := false
  , lungSchemaExists := true
  , pgmqMetaExists := true
  , existingQueues := ["pool"]
  , hostProfilesExists := true
  , hostProfileCount := 0
  , providersTableExists := true
  , providerCount := 0 }

example : (evaluate sampleBrokenProbe).ok = false := by decide +kernel
example : (evaluate sampleBrokenProbe).failCount = 4 := by decide +kernel
example : (evaluate sampleBrokenProbe).exitCode sampleBrokenProbe = 1 := by decide +kernel

/-- Non-vacuity witness: pull failure in `docker_images` causes `evaluate` to fail with exit 1. -/
def sampleDockerPullFailProbe : ProbeData :=
  { sampleHealthyProbe with
    dockerImages :=
      { dockerAvailable := true
      , expectedImages := ["pgvector/pgvector:pg16"]
      , missingImages := ["pgvector/pgvector:pg16"]
      , pullFailures := ["pgvector/pgvector:pg16"] } }

example : (evaluate sampleDockerPullFailProbe).ok = false := by decide +kernel
example : (evaluate sampleDockerPullFailProbe).failCount = 1 := by decide +kernel
example : (evaluate sampleDockerPullFailProbe).exitCode sampleDockerPullFailProbe = 1 := by decide +kernel

/-- Non-vacuity witness: unreachable DB exits 3. -/
example : (evaluate { dbReachable := false, dbError := some "connection refused" }).exitCode { dbReachable := false, dbError := some "connection refused" } = 3 := by decide +kernel

/-- `pinnedImagePaths` defaults to `.` when `repoRoot` is `none` or empty. -/
theorem pinnedImagePaths_default :
    pinnedImagePaths none = ["./pool/PGIMAGE", "./pool/PGIMAGE.plain"] ∧
    pinnedImagePaths (some "") = ["./pool/PGIMAGE", "./pool/PGIMAGE.plain"] := by
  decide

/-- `classifyDockerImages` records missing, pulled, and failed-pull images cleanly. -/
theorem classifyDockerImages_records_outcomes :
    classifyDockerImages ["img-a", "img-b", "img-c"]
      (fun img => img == "img-a")
      (fun img => img == "img-b") =
    { dockerAvailable := true
    , expectedImages := ["img-a", "img-b", "img-c"]
    , missingImages := ["img-b", "img-c"]
    , pulledImages := ["img-b"]
    , pullFailures := ["img-c"] } := by
  decide

/-- `expectedImagesOfContents` drops `none` entries. -/
theorem expectedImagesOfContents_nil :
    expectedImagesOfContents [none, none] = [] := by
  rfl

end LungSpec.Doctor
