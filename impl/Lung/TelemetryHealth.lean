import Std.Time
import LungSpec.TelemetryHealth
import Lung.SinkClickHouse
/-! # `Lung.TelemetryHealth`: `lung-telemetry health` — the telemetry store health reader boundary (decision 0070 V5; 0054 principles 1, 2)

A BOUNDARY over `LungSpec.TelemetryHealth`:
* Binds `LungSpec.TelemetryHealth.mainM` to `IO.getEnv`, `IO.FS.readFile`, `Std.Time.Timestamp.now`, `Lung.SinkClickHouse.Transport`, `IO.println`, and `IO.eprintln`.
* Decides nothing: CLI parsing, profile path resolution, profile parsing, credential checking, SQL, URL, auth headers, row decoding, windowing, report computation, and rendering live in `LungSpec.TelemetryHealth`. -/
namespace Lung.TelemetryHealth

private def nowS : IO Nat := do
  pure ((← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat / 1000)

private def readOpt (p : String) : IO (Option String) :=
  (do pure (some (← IO.FS.readFile p))) <|> pure none

/-- Run `lung-telemetry health` against a given `SinkClickHouse.Transport`. -/
def mainWith (tr : Lung.SinkClickHouse.Transport) (args : List String) : IO UInt32 :=
  LungSpec.TelemetryHealth.mainM args
    (fun k => IO.getEnv k)
    readOpt
    nowS
    (fun url hdrs sql timeoutMs =>
      try pure (.ok (← tr "POST" url hdrs "text/plain" sql timeoutMs))
      catch e => pure (.error (toString e)))
    IO.println
    IO.eprintln

def main (args : List String) : IO UInt32 :=
  mainWith Lung.SinkClickHouse.httpTransport args

end Lung.TelemetryHealth
