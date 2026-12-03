import LeanJson.Compat
import Std.Time
import LungSpec.TelemetryBackup
import LungSpec.QueueConn
import LungSpec.ServeRun
import Lung.SinkClickHouse
/-! # `Lung.TelemetryBackup`: `lung-telemetry backup` — ClickHouse backup boundary (Telemetry P0)

A BOUNDARY over `LungSpec.TelemetryBackup`:
* Reads the host profile (`[PROFILE.json]` or `$LUNG_HOST_PROFILE` / `$LUNG_HOME/host.json`), `telemetry.backup` (`Cfg.ofProfile`), and the named credential variable (`password_env`).
* Either runs `BACKUP DATABASE` (`backupSql`, `backupUrl`) or queries `system.backups` (`statusSql`, `statusUrl`) via `SinkClickHouse.Transport` (`authHeaders`).
* Decodes the `JSONEachRow` status response with `TelemetryBackup.readLatestStatus`, prints a compact JSON summary, and exits 0 on success/in-progress, 2 on profile/CLI/credential refusal, or 3 on store/backup failure.
* Decides nothing: profile parsing, path validation, SQL planning, URL construction, and status decoding live in `LungSpec.TelemetryBackup`. -/
namespace Lung.TelemetryBackup
open LeanJson.Compat LungSpec LungSpec.TelemetryBackup

private def nowS : IO Nat := do
  pure ((← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat / 1000)

private def readOpt (p : String) : IO (Option String) :=
  (do pure (some (← IO.FS.readFile p))) <|> pure none


/-- Run `lung-telemetry backup` against a given `SinkClickHouse.Transport`. -/
def mainWith (tr : Lung.SinkClickHouse.Transport) (args : List String) : IO UInt32 := do
  let some cli := parseCli args | do
    IO.eprintln usage
    return 2
  let envProf ← IO.getEnv "LUNG_HOST_PROFILE"
  let path := cli.profile.getD (QueueConn.profilePathOf envProf (ServeRun.homeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")))
  let some prof := (← readOpt path).bind (fun t => (Json.parse t).toOption) | do
    IO.eprintln "lung-telemetry: host profile is missing or not valid JSON"
    return 2
  let cfg ← match Cfg.ofProfile prof with
    | .error r => do IO.eprintln r.message; return 2
    | .ok none => return 0
    | .ok (some c) => pure c
  let pw ← match TelemetryShip.credOf cfg.passwordEnv (← IO.getEnv cfg.passwordEnv) with
    | .error _ => do IO.eprintln (Refusal.unsetEnv cfg.passwordEnv).message; return 2
    | .ok s => pure s
  let hdrs := Lung.SinkClickHouse.authHeaders cfg.user pw
  let (url, sql) ← match cli.statusName with
    | some name => pure (statusUrl cfg name, statusSql)
    | none =>
      let stamp ← match cli.stamp with
        | some s => pure s
        | none => pure s!"{← nowS}"
      let plan : Plan := { stamp, baseBackup := cli.baseBackup, async := cli.async }
      match backupSql cfg plan with
      | .error r => do IO.eprintln r.message; return 2
      | .ok q => pure (backupUrl cfg, q)
  let body ← try
    tr "POST" url hdrs "text/plain" sql cfg.timeoutMs.toUInt32
  catch e => do
    IO.eprintln s!"lung-telemetry: the store refused: {e}"
    return 3
  match readLatestStatus body with
  | .error r => do
    IO.eprintln r.message
    return 3
  | .ok none => do
    IO.eprintln "lung-telemetry: backup status not found"
    return 3
  | .ok (some row) =>
    IO.println (renderRow row)
    if row.status == .backupFailed || row.status == .restoreFailed then
      return 3
    return 0

def main (args : List String) : IO UInt32 :=
  mainWith Lung.SinkClickHouse.httpTransport args

end Lung.TelemetryBackup
