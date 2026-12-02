import LeanJson.Compat
import Lung.Onboard
import Lung.PoolQueue
/-! # `lung-onboard`: CLI wrapper over `Lung.Onboard` (Duty 8 onboarding)

Subcommands:
* `lung-onboard preflight <service.json> [--migrations <dir>] [--profile <host.json>] [--json]`
* `lung-onboard apply <service.json> [--migrations <dir>] [--dry-run] [--allow-non-additive] [--profile <host.json>] [--json]`
* `lung-onboard deactivate <project_slug> [--dry-run] [--profile <host.json>] [--json]`

Exit codes: `0` on success, `2` on usage error, invalid declaration/migration, or database refusal/unreachable.
All validation, key derivation, migration ordering, and SQL generation live in `LungSpec.ServiceDecl` via `Lung.Onboard`. -/
namespace Lung.OnboardMain

open LeanJson.Compat
open Lung.Onboard
open LungSpec.ServiceDecl

/-- Parsed CLI command for `lung-onboard`. -/
inductive Command where
  | help
  | preflight (servicePath : String) (migrationsDir : Option String) (profilePath : Option String) (asJson : Bool)
  | apply (servicePath : String) (migrationsDir : Option String) (dryRun : Bool) (allowNonAdditive : Bool)
      (profilePath : Option String) (asJson : Bool)
  | deactivate (projectSlug : String) (dryRun : Bool) (profilePath : Option String) (asJson : Bool)
  deriving DecidableEq, Repr

/-- Usage text for `lung-onboard`. -/
def usageText : String :=
  String.intercalate "\n"
    [ "usage:"
    , "  lung-onboard preflight <service.json> [--migrations <dir>] [--profile <host.json>] [--json]"
    , "  lung-onboard apply <service.json> [--migrations <dir>] [--dry-run] [--allow-non-additive] [--profile <host.json>] [--json]"
    , "  lung-onboard deactivate <project_slug> [--dry-run] [--profile <host.json>] [--json]"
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

end Lung.OnboardMain
