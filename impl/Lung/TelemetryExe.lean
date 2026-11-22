import Lung.TelemetryShip
/-! The root of the `lung-telemetry` executable: only its `main`, so that the library module `Lung.TelemetryShip` (imported by the suites) carries none. -/
def main (args : List String) : IO UInt32 := Lung.TelemetryShip.main args
