import Lung.TelemetryShip
import Lung.TelemetryMigrate
import Lung.TelemetryHealth
/-! The root of the `lung-telemetry` executable: only its `main`, so that the library modules `Lung.TelemetryShip`, `Lung.TelemetryMigrate` and `Lung.TelemetryHealth` (imported by the suites) carry none. The first argument names the command: `migrate`, `health`, else `ship`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "migrate" :: _ => Lung.TelemetryMigrate.mainWith Lung.SinkClickHouse.httpTransport args
  | "health" :: _ => Lung.TelemetryHealth.main args
  | _ => Lung.TelemetryShip.main args
