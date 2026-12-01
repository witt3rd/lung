import Lung.TelemetryShip
import Lung.TelemetryMigrate
import Lung.TelemetryHealth
import Lung.TelemetryBackup
/-! The root of the `lung-telemetry` executable: only its `main`, so that the library modules `Lung.TelemetryShip`, `Lung.TelemetryMigrate`, `Lung.TelemetryHealth` and `Lung.TelemetryBackup` (imported by the suites) carry none. The first argument names the command: `migrate`, `health`, `backup`, else `ship`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "migrate" :: _ => Lung.TelemetryMigrate.mainWith Lung.SinkClickHouse.httpTransport args
  | "health" :: _ => Lung.TelemetryHealth.main args
  | "backup" :: _ => Lung.TelemetryBackup.main args
  | _ => Lung.TelemetryShip.main args
