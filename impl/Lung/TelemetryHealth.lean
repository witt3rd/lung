import LeanJson.Compat
import Std.Time
import LungSpec.TelemetryHealth
import LungSpec.HealthRun
import LungSpec.QueueConn
import LungSpec.ServeRun
import Lung.SinkClickHouse
/-! # `Lung.TelemetryHealth`: `lung-telemetry health` — the telemetry store health reader boundary (decision 0070 V5; 0054 principles 1, 2)

A BOUNDARY over `LungSpec.TelemetryHealth` and `LungSpec.HealthRun`:
* Reads the host profile (`[PROFILE.json]` or `$LUNG_HOST_PROFILE` / `$LUNG_HOME/host.json`), `telemetry.health` (`Cfg.ofProfile`), and the named credential variable (`password_env`).
* Queries `{database:Identifier}.telemetry_run_rollups` via `SinkClickHouse.Transport` (`queryUrl`, `querySql`, `authHeaders`).
* Decodes `JSONEachRow` lines with `TelemetryHealth.readAll`, builds `HealthReport.report` over `HealthRun.windowOf`, and prints `HealthRun.render` or `HealthRun.human`.
* Decides nothing: profile parsing, SQL, URL, row decoding, windowing, report computation, and rendering live in `LungSpec.TelemetryHealth` and `LungSpec.HealthRun`. -/
namespace Lung.TelemetryHealth
open LeanJson.Compat LungSpec LungSpec.TelemetryHealth LungSpec.HealthReport

private def nowS : IO Nat := do
  pure ((← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat / 1000)

private def readOpt (p : String) : IO (Option String) :=
  (do pure (some (← IO.FS.readFile p))) <|> pure none

-- `Cli`, `parseFlags`, `parseCli`, `usage`, `timeWindow`, `splitLines`, `renderReport` live in `LungSpec.TelemetryHealth`.

/-- Run `lung-telemetry health` against a given `SinkClickHouse.Transport`. -/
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
  let now ← nowS
  let (startS, endS) := timeWindow cli.days now
  let url := queryUrl cfg startS endS
  let hdrs := Lung.SinkClickHouse.authHeaders cfg.user pw
  let body ← try
    tr "POST" url hdrs "text/plain" querySql cfg.timeoutMs.toUInt32
  catch e => do
    IO.eprintln s!"lung-telemetry: the store refused: {e}"
    return 3
  let (rows, bad) := readAll (splitLines body)
  let w := HealthRun.windowOf cli.days now rows
  let r := report w rows
  IO.println (renderReport cli.human r bad)
  return 0

def main (args : List String) : IO UInt32 :=
  mainWith Lung.SinkClickHouse.httpTransport args

end Lung.TelemetryHealth
