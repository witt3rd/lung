import Lung.TelemetryShip
import Lung.TelemetryMigrate
/-! The root of the `lung-telemetry` executable: only its `main`, so that the library modules `Lung.TelemetryShip` and `Lung.TelemetryMigrate` (imported by the suites) carry none. The first argument names the command: `migrate`, else `ship`. -/
def main (args : List String) : IO UInt32 :=
  match args with
  | "migrate" :: _ => Lung.TelemetryMigrate.mainWith Lung.SinkClickHouse.httpTransport args
  | _ => Lung.TelemetryShip.main args
