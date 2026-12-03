import LeanJson.Compat
import Lung.Onboard
import Lung.PoolQueue
import Lung.CloudProbe
import Lung.BroadcastClient
/-! # `lung-onboard`: CLI wrapper over `Lung.Onboard` (Duty 8 onboarding), `Lung.CloudProbe` (I-15 S0), and `Lung.BroadcastClient` (I-15 S0/S6)

Subcommands:
* `lung-onboard preflight <service.json> [--migrations <dir>] [--profile <host.json>] [--json]`
* `lung-onboard apply <service.json> [--migrations <dir>] [--dry-run] [--allow-non-additive] [--profile <host.json>] [--json]`
* `lung-onboard deactivate <project_slug> [--dry-run] [--profile <host.json>] [--json]`
* `lung-onboard cloud-probe <config.json> [--json]`
* `lung-onboard broadcast-register <config.json> [--json]`

Exit codes: `0` on success (`cloud-probe` ready, `broadcast-register` registered/already-registered),
`1` on `cloud-probe` target failure (`ready = false`),
`2` on usage error, invalid declaration/migration/probe-config/broadcast-config, or database/HTTP refusal/unreachable.
All validation, key derivation, migration ordering, SQL generation, probe decoding/formatting, and broadcast
planning live in `LungSpec.ServiceDecl`, `LungSpec.CloudProbe`, and `LungSpec.BroadcastConfig`. -/
namespace Lung.OnboardMain

open LeanJson.Compat
open Lung.Onboard
open Lung.CloudProbe
open Lung.BroadcastClient
open LungSpec.ServiceDecl
open LungSpec.CloudProbe
open LungSpec.BroadcastConfig

/-- Parsed CLI command for `lung-onboard`. -/
inductive Command where
  | help
  | preflight (servicePath : String) (migrationsDir : Option String) (profilePath : Option String) (asJson : Bool)
  | apply (servicePath : String) (migrationsDir : Option String) (dryRun : Bool) (allowNonAdditive : Bool)
      (profilePath : Option String) (asJson : Bool)
  | deactivate (projectSlug : String) (dryRun : Bool) (profilePath : Option String) (asJson : Bool)
  | cloudProbe (configPath : String) (asJson : Bool)
  | broadcastRegister (configPath : String) (asJson : Bool)
  deriving DecidableEq, Repr

/-- Usage text for `lung-onboard`. -/
def usageText : String :=
  String.intercalate "\n"
    [ "usage:"
    , "  lung-onboard preflight <service.json> [--migrations <dir>] [--profile <host.json>] [--json]"
    , "  lung-onboard apply <service.json> [--migrations <dir>] [--dry-run] [--allow-non-additive] [--profile <host.json>] [--json]"
    , "  lung-onboard deactivate <project_slug> [--dry-run] [--profile <host.json>] [--json]"
    , "  lung-onboard cloud-probe <config.json> [--json]"
    , "  lung-onboard broadcast-register <config.json> [--json]"
    , "  lung-onboard --help" ]

private structure CommonOpts where
  migrationsDir    : Option String := none
  profilePath      : Option String := none
  dryRun           : Bool := false
  allowNonAdditive : Bool := false
  asJson           : Bool := false
  positional       : List String := []

private def parseFlags (allowDryRun allowNonAdd allowMigrations : Bool) : List String → Except String CommonOpts
  | [] => .ok {}
  | "--migrations" :: dir :: rest => do
    if !allowMigrations then
      .error "unexpected flag: --migrations"
    else
      let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
      .ok { o with migrationsDir := some dir }
  | ["--migrations"] => .error "missing value for --migrations"
  | "--profile" :: prof :: rest => do
    let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
    .ok { o with profilePath := some prof }
  | ["--profile"] => .error "missing value for --profile"
  | "--dry-run" :: rest => do
    if !allowDryRun then
      .error "unexpected flag: --dry-run"
    else
      let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
      .ok { o with dryRun := true }
  | "--allow-non-additive" :: rest => do
    if !allowNonAdd then
      .error "unexpected flag: --allow-non-additive"
    else
      let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
      .ok { o with allowNonAdditive := true }
  | "--json" :: rest => do
    let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
    .ok { o with asJson := true }
  | arg :: rest => do
    if arg.startsWith "-" then
      .error s!"unknown flag: {arg}"
    else
      let o ← parseFlags allowDryRun allowNonAdd allowMigrations rest
      .ok { o with positional := arg :: o.positional }

/-- Parse CLI arguments into a `Command`. -/
def parseArgs : List String → Except String Command
  | [] => .error usageText
  | ["--help"] | ["-h"] | ["help"] => .ok .help
  | "preflight" :: rest => do
    let o ← parseFlags false false true rest
    match o.positional with
    | [path] => .ok (.preflight path o.migrationsDir o.profilePath o.asJson)
    | [] => .error "preflight requires <service.json>"
    | _ => .error "preflight accepts exactly one <service.json> argument"
  | "apply" :: rest => do
    let o ← parseFlags true true true rest
    match o.positional with
    | [path] => .ok (.apply path o.migrationsDir o.dryRun o.allowNonAdditive o.profilePath o.asJson)
    | [] => .error "apply requires <service.json>"
    | _ => .error "apply accepts exactly one <service.json> argument"
  | "deactivate" :: rest => do
    let o ← parseFlags true false false rest
    match o.positional with
    | [slug] => .ok (.deactivate slug o.dryRun o.profilePath o.asJson)
    | [] => .error "deactivate requires <project_slug>"
    | _ => .error "deactivate accepts exactly one <project_slug> argument"
  | "cloud-probe" :: rest => do
    let o ← parseFlags false false false rest
    if o.profilePath.isSome then
      .error "unexpected flag: --profile"
    else
      match o.positional with
      | [path] => .ok (.cloudProbe path o.asJson)
      | [] => .error "cloud-probe requires <config.json>"
      | _ => .error "cloud-probe accepts exactly one <config.json> argument"
  | "broadcast-register" :: rest => do
    let o ← parseFlags false false false rest
    if o.profilePath.isSome then
      .error "unexpected flag: --profile"
    else
      match o.positional with
      | [path] => .ok (.broadcastRegister path o.asJson)
      | [] => .error "broadcast-register requires <config.json>"
      | _ => .error "broadcast-register accepts exactly one <config.json> argument"
  | cmd :: _ => .error s!"unknown subcommand: {cmd}\n{usageText}"

private def keysToJson (k : OnboardKeys) : Json :=
  Json.mkObj
    [ ("tenant_id", Json.str k.tenantId)
    , ("organisation_id", Json.str k.organisationId)
    , ("portfolio_id", Json.str k.portfolioId)
    , ("project_id", Json.str k.projectId)
    , ("charter_id", Json.str k.charterId)
    , ("steward_id", Json.str k.stewardId)
    , ("wake_key", Json.str k.wakeKey) ]

private def impactToJson : MigrationImpact → Json
  | .additiveStep ver name checksum =>
    Json.mkObj
      [ ("kind", Json.str "additive")
      , ("version", (ver : Json))
      , ("name", Json.str name)
      , ("checksum", Json.str checksum)
      , ("requires_owner_card", Json.bool false) ]
  | .floorUnrecoverable ver name checksum =>
    Json.mkObj
      [ ("kind", Json.str "floor_unrecoverable")
      , ("version", (ver : Json))
      , ("name", Json.str name)
      , ("checksum", Json.str checksum)
      , ("requires_owner_card", Json.bool true) ]

private def planToJson (p : OnboardPlan) : Json :=
  Json.mkObj
    [ ("keys", keysToJson p.keys)
    , ("migrations", Json.arr (p.migrations.map impactToJson).toArray)
    , ("sql", Json.str p.sql) ]

private def resolveConn (profilePath : Option String) : IO (Except String Lung.PoolQueue.Conn) :=
  match profilePath with
  | some p => Lung.PoolQueue.connFromProfile p
  | none => Lung.PoolQueue.connFromHost

private def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"lung-onboard: {msg}"
  pure 2

private def renderPreflight (plan : OnboardPlan) (asJson : Bool) : IO Unit := do
  if asJson then
    IO.println (planToJson plan).compress
  else
    IO.println s!"preflight: ok (project_id={plan.keys.projectId}, migrations={plan.migrations.length}, wake_key={plan.keys.wakeKey})"

private def renderApply (res : OnboardResult) (asJson : Bool) : IO Unit := do
  if asJson then
    let j := Json.mkObj
      [ ("applied_sql", Json.bool res.appliedSql)
      , ("has_floor_cards", Json.bool res.hasFloorCards)
      , ("plan", planToJson res.plan) ]
    IO.println j.compress
  else
    let mode := if res.appliedSql then "applied" else "dry-run"
    IO.println s!"apply: {mode} (project_id={res.plan.keys.projectId}, migrations={res.plan.migrations.length}, floor_cards={res.hasFloorCards})"

private def renderDeactivate (slug sql : String) (dryRun asJson : Bool) : IO Unit := do
  if asJson then
    let j := Json.mkObj
      [ ("project_slug", Json.str slug)
      , ("dry_run", Json.bool dryRun)
      , ("sql", Json.str sql) ]
    IO.println j.compress
  else
    let mode := if dryRun then "dry-run" else "deactivated"
    IO.println s!"deactivate: {mode} ({slug})"

private def readCloudProbeConfig (path : String) : IO (Except String CloudProbeConfig) := do
  try
    let raw ← IO.FS.readFile path
    match Json.parse raw with
    | .error e => pure (.error s!"invalid JSON in {path}: {e}")
    | .ok j => pure (LungSpec.CloudProbe.decodeConfig j)
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

private def renderCloudProbe (sum : ProbeSummary) (asJson : Bool) : IO Unit := do
  if asJson then
    IO.println sum.toJson.compress
  else
    for r in sum.results do
      IO.println s!"cloud-probe {r.target.toString}: {r.status.label} (read_only={r.readOnly}, detail={r.detail})"
    IO.println s!"cloud-probe: ready={sum.ready} (ok={sum.okCount}, failed={sum.failCount})"

private def reqBcStr (obj : Json) (key : String) : Except String String :=
  match obj.getObjValAs? String key with
  | .ok s => .ok s
  | .error _ => .error s!"missing or invalid string field '{key}'"

private def optBcStr (obj : Json) (key : String) (default : String) : Except String String :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok .null => .ok default
  | .ok v =>
    match v.getStr? with
    | .ok s => .ok s
    | .error _ => .error s!"invalid string field '{key}'"

private def optBcStr? (obj : Json) (key : String) : Except String (Option String) :=
  match obj.getObjVal? key with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok v =>
    match v.getStr? with
    | .ok s => .ok (some s)
    | .error _ => .error s!"invalid string field '{key}'"

private def optBcBool (obj : Json) (key : String) (default : Bool) : Except String Bool :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok v =>
    match v.getBool? with
    | .ok b => .ok b
    | .error _ => .error s!"invalid boolean field '{key}'"

private def optBcNat (obj : Json) (key : String) (default : Nat) : Except String Nat :=
  match obj.getObjVal? key with
  | .error _ => .ok default
  | .ok v =>
    match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error s!"invalid integer field '{key}'"

private def decodeTargetConfig (kindStr : String) (cfgJ : Json) : Except String TargetConfig := do
  match DestinationKind.ofString? kindStr with
  | none => .error s!"unknown destination type '{kindStr}'"
  | some .clickhouse =>
    let ep ← reqBcStr cfgJ "endpoint"
    let db ← reqBcStr cfgJ "database"
    let tbl ← reqBcStr cfgJ "table"
    let usr ← reqBcStr cfgJ "user"
    let sref ← reqBcStr cfgJ "secret_ref"
    let tls ← optBcBool cfgJ "tls" true
    .ok (.clickhouse ep db tbl usr sref tls)
  | some .s3 =>
    let ep ← reqBcStr cfgJ "endpoint"
    let bkt ← reqBcStr cfgJ "bucket"
    let pfx ← match cfgJ.getObjVal? "prefix" with
      | .ok _ => reqBcStr cfgJ "prefix"
      | .error _ => reqBcStr cfgJ "prefix_path"
    let reg ← reqBcStr cfgJ "region"
    let ak ← reqBcStr cfgJ "access_key_ref"
    let sk ← reqBcStr cfgJ "secret_key_ref"
    .ok (.s3 ep bkt pfx reg ak sk)
  | some .otlp =>
    let ep ← reqBcStr cfgJ "endpoint"
    let aref ← reqBcStr cfgJ "auth_header_ref"
    .ok (.otlp ep aref)

private def decodePrivacyMode (s : String) : Except String PrivacyMode :=
  match s with
  | "full" => .ok .full
  | "metadata_only" => .ok .metadataOnly
  | other => .error s!"invalid privacy_mode '{other}' (expected full or metadata_only)"

private def decodeBroadcastConfig (j : Json) : Except String BroadcastConfig := do
  let name ← reqBcStr j "name"
  let apiEndpoint ← reqBcStr j "api_endpoint"
  let workspaceId ← reqBcStr j "workspace_id"
  let managementKeyRef ← reqBcStr j "management_key_ref"
  let kindStr ← match j.getObjVal? "type" with
    | .ok _ => reqBcStr j "type"
    | .error _ => reqBcStr j "kind"
  let cfgJ ← match j.getObjVal? "config" with
    | .ok v => .ok v
    | .error _ => .error "missing object field 'config'"
  let target ← decodeTargetConfig kindStr cfgJ
  let keyFilter ← optBcStr? j "api_key_filter"
  let samplingRatePermille ← optBcNat j "sampling_rate_permille" 1000
  let privStr ← optBcStr j "privacy_mode" "full"
  let privacyMode ← decodePrivacyMode privStr
  .ok { name, apiEndpoint, workspaceId, managementKeyRef, target, keyFilter, samplingRatePermille, privacyMode }

private def readBroadcastConfig (path : String) : IO (Except String BroadcastConfig) := do
  try
    let raw ← IO.FS.readFile path
    match Json.parse raw with
    | .error e => pure (.error s!"invalid JSON in {path}: {e}")
    | .ok j => pure (decodeBroadcastConfig j)
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

private def destinationToJson (d : ExistingDestination) : Json :=
  let (ep, k1, k2) := d.targetKey
  Json.mkObj
    [ ("id", Json.str d.id)
    , ("name", Json.str d.name)
    , ("type", Json.str d.kind.toString)
    , ("active", Json.bool d.active)
    , ("target_key", Json.arr #[Json.str ep, Json.str k1, Json.str k2]) ]

private def renderBroadcastRegister (out : RegisterOutcome) (asJson : Bool) : IO Unit := do
  let (statusStr, dest) := match out with
    | .alreadyRegistered d => ("already_registered", d)
    | .created d => ("created", d)
  if asJson then
    let j := Json.mkObj
      [ ("status", Json.str statusStr)
      , ("destination", destinationToJson dest) ]
    IO.println j.compress
  else
    IO.println s!"broadcast-register: {statusStr} (id={dest.id}, name={dest.name}, type={dest.kind.toString})"

/-- Execute the `lung-onboard` CLI entrypoint. -/
def main (args : List String) : IO UInt32 := do
  let cmd ← match parseArgs args with
    | .ok c => pure c
    | .error msg => return (← fail msg)
  match cmd with
  | .help =>
    IO.println usageText
    pure 0
  | .preflight servicePath migrationsDir profilePath asJson =>
    let decl ← match ← readServiceDecl servicePath with
      | .ok d => pure d
      | .error e => return (← fail e)
    let conn ← match ← resolveConn profilePath with
      | .ok c => pure c
      | .error e => return (← fail e)
    match ← preflight conn decl (migrationsDir.map System.FilePath.mk) with
    | .ok plan =>
      renderPreflight plan asJson
      pure 0
    | .error e => fail e
  | .apply servicePath migrationsDir dryRun allowNonAdditive profilePath asJson =>
    let conn ← match ← resolveConn profilePath with
      | .ok c => pure c
      | .error e => return (← fail e)
    match ← applyOnboardFile conn servicePath (migrationsDir.map System.FilePath.mk) dryRun allowNonAdditive with
    | .ok res =>
      renderApply res asJson
      pure 0
    | .error e => fail e
  | .deactivate projectSlug dryRun profilePath asJson =>
    let conn ← match ← resolveConn profilePath with
      | .ok c => pure c
      | .error e => return (← fail e)
    match ← deactivateProject conn projectSlug dryRun with
    | .ok sql =>
      renderDeactivate projectSlug sql dryRun asJson
      pure 0
    | .error e => fail e
  | .cloudProbe configPath asJson =>
    let cfg ← match ← readCloudProbeConfig configPath with
      | .ok c => pure c
      | .error e => return (← fail e)
    let psqlCmd := (← IO.getEnv "LUNG_POOL_PSQL").getD "psql"
    let p := Lung.CloudProbe.port { psqlCmd }
    match ← p.probeAll cfg with
    | .error ref => fail ref.message
    | .ok sum =>
      renderCloudProbe sum asJson
      pure (if sum.ready then 0 else 1)
  | .broadcastRegister configPath asJson =>
    let cfg ← match ← readBroadcastConfig configPath with
      | .ok c => pure c
      | .error e => return (← fail e)
    match ← Lung.BroadcastClient.register cfg with
    | .error err => fail err.message
    | .ok out =>
      renderBroadcastRegister out asJson
      pure 0

end Lung.OnboardMain
