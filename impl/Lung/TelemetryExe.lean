import LungSpec.TelemetryHealth
import Lung.TelemetryShip
import Lung.TelemetryMigrate
import Lung.TelemetryHealth
import Lung.TelemetryBackup
import Lung.TelemetryTrace
/-! The root of the `lung-telemetry` executable: only its `main`, so that the library modules `Lung.TelemetryShip`, `Lung.TelemetryMigrate`, `Lung.TelemetryHealth`, `Lung.TelemetryBackup` and `Lung.TelemetryTrace` (imported by the suites) carry none. Command dispatch is specified by `LungSpec.TelemetryHealth.parseCommand`. -/
def main (args : List String) : IO UInt32 :=
  LungSpec.TelemetryHealth.dispatchCommand
    { migrate := Lung.TelemetryMigrate.mainWith Lung.SinkClickHouse.httpTransport args
      health := Lung.TelemetryHealth.main args
      backup := Lung.TelemetryBackup.main args
      trace := Lung.TelemetryTrace.main args
      ship := Lung.TelemetryShip.main args }
    args
