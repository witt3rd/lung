import LeanJson.Compat
import LungSpec.TelemetryMigrate
import LungSpec.QueueConn
import LungSpec.ServeRun
import Lung.Durable
import Lung.SinkClickHouse
/-! # `Lung.TelemetryMigrate`: `lung-telemetry migrate [PROFILE.json] [--dry-run] [--adopt N]` (decision 0070; the second half of `LungSpec.TelemetryMigrate`)

A BOUNDARY: it reads the host profile, the migration directory and the named credential variable, sends each statement as one HTTP request to the store (`Lung.SinkClickHouse.Transport`) and records a migration in `schema_migrations` only after the server accepted all its statements. It decides NOTHING: the plan, the refusals (a different credential than the shipper's, never in `agent_env`), the statements, the actions and every printed line are `LungSpec.TelemetryMigrate`'s. The digest is `Lung.sha256Hex`. A failed request stops the run at once and says which migration. No number of ours: the request deadline is the profile's `telemetry.migrate.timeout_ms` (harm: a hung connection holding the command). -/
namespace Lung.TelemetryMigrate
open LeanJson.Compat LungSpec LungSpec.TelemetryMigrate

abbrev M := ExceptT Failure IO

private def readOpt (p : String) : IO (Option String) :=
  (do pure (some (← IO.FS.readFile p))) <|> pure none

/-- One request: the statement is the body, its parameters ride in the URL, the credential only in the header. -/
private def send (tr : Lung.SinkClickHouse.Transport) (c : Cfg) (pw : String) (extra : List (String × String)) (sql : String) :
    IO (Except String String) := do
  try pure (.ok (← tr "POST" (requestUrl c extra) (Lung.SinkClickHouse.authHeaders c.user pw) "text/plain" sql c.timeoutMs.toUInt32))
  catch e => pure (.error (toString e))

private def lift {α : Type} (r : Except Failure α) : M α := ExceptT.mk (pure r)

private def run (tr : Lung.SinkClickHouse.Transport) (args : List String) : M Unit := do
  let cli ← lift (match parseCli args with | some c => .ok c | none => .error .usage)
  let envProf ← IO.getEnv "LUNG_HOST_PROFILE"
  let path := cli.profile.getD (QueueConn.profilePathOf envProf (ServeRun.homeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")))
  let some prof := (← readOpt path).bind (fun t => (Json.parse t).toOption) | throw .noProfile
  let c ← lift (Cfg.ofProfile prof)
  let pw ← lift ((TelemetryShip.credOf c.passwordEnv (← IO.getEnv c.passwordEnv)).mapError fun _ => .unsetEnv c.passwordEnv)
  let ask (extra : List (String × String)) (sql : String) : M String := do
    match ← send tr c pw extra sql with
    | .ok s => pure s
    | .error e => throw (.server e)
  let entries ← (do
    let es ← (System.FilePath.mk c.dir).readDir
    es.toList.mapM fun e => do pure (e.fileName, ← IO.FS.readFile e.path)) <|> throw (.profile (.badValue "telemetry.migrate.migrations_dir"))
  let files ← lift (loadFiles Lung.sha256Hex entries)
  let exists_ := tableExists (← ask [] existsSql)
  unless exists_ || cli.dryRun do
    for s in ensureSql do discard <| ask [] s
  let applied ← if exists_ || !cli.dryRun then lift (appliedOfRows (← ask [] readSql)) else pure []
  let as ← lift (actions files applied cli.adopt)
  if cli.dryRun then
    for l in report as do IO.println l
    return
  for a in as do
    unless a.adopt do
      for s in a.statements do
        match ← send tr c pw [] s with
        | .ok _ => pure ()
        | .error e => throw (.rejected a.mig.number e)
    discard <| ask (recordParams a.mig) recordSql
    IO.println a.line
  if as.isEmpty then IO.println "up to date"

/-- Entry point of `lung-telemetry migrate`: 0, or the failure's one line on stderr and its code. -/
def mainWith (tr : Lung.SinkClickHouse.Transport) (args : List String) : IO UInt32 := do
  match ← (run tr args).run with
  | .ok () => pure 0
  | .error f => do IO.eprintln f.message; pure f.code

end Lung.TelemetryMigrate
