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

export LungSpec.ServiceDecl (Command usageText parseArgs)

private def resolveConn (profilePath : Option String) : IO (Except String Lung.PoolQueue.Conn) :=
  match profilePath with
  | some p => Lung.PoolQueue.connFromProfile p
  | none => Lung.PoolQueue.connFromHost

private def fail (msg : String) : IO UInt32 := do
  IO.eprintln s!"lung-onboard: {msg}"
  pure 2

private def renderPreflight (plan : OnboardPlan) (asJson : Bool) : IO Unit := do
  if asJson then
    IO.println plan.toJson.compress
  else
    IO.println (renderPreflightText plan)

private def renderApply (res : OnboardResult) (asJson : Bool) : IO Unit := do
  if asJson then
    IO.println (renderApplyJson res.plan res.hasFloorCards res.appliedSql).compress
  else
    IO.println (renderApplyText res.plan res.hasFloorCards res.appliedSql)

private def renderDeactivate (slug sql : String) (dryRun asJson : Bool) : IO Unit := do
  if asJson then
    IO.println (renderDeactivateJson slug sql dryRun).compress
  else
    IO.println (renderDeactivateText slug dryRun)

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
    for line in renderCloudProbeText sum do
      IO.println line

private def readBroadcastConfig (path : String) : IO (Except String BroadcastConfig) := do
  try
    let raw ← IO.FS.readFile path
    match Json.parse raw with
    | .error e => pure (.error s!"invalid JSON in {path}: {e}")
    | .ok j => pure (LungSpec.BroadcastConfig.decodeConfig j)
  catch e =>
    pure (.error s!"cannot read {path}: {e}")

private def renderBroadcastRegister (out : RegisterOutcome) (asJson : Bool) : IO Unit := do
  let (statusStr, dest) := match out with
    | .alreadyRegistered d => ("already_registered", d)
    | .created d => ("created", d)
  if asJson then
    IO.println (renderRegisterOutcomeJson statusStr dest).compress
  else
    IO.println (renderRegisterOutcomeText statusStr dest)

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
