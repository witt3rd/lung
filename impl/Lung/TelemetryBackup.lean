import Std.Time
import LungSpec.TelemetryBackup
import Lung.SinkClickHouse
/-! # `Lung.TelemetryBackup`: `lung-telemetry backup` — ClickHouse backup boundary (Telemetry P0)

A BOUNDARY over `LungSpec.TelemetryBackup`:
* Binds `LungSpec.TelemetryBackup.runM` to `IO.getEnv`, `IO.FS.readFile`, `Std.Time.Timestamp.now`, `SinkClickHouse.Transport`, `IO.println`, and `IO.eprintln`.
* Decides nothing: CLI parsing, profile path resolution, profile parsing, path validation, SQL planning, URL construction, refusal mapping, status decoding, and orchestration live in `LungSpec.TelemetryBackup`. -/
namespace Lung.TelemetryBackup

private def nowS : IO Nat := do
  pure ((← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat / 1000)

private def readOpt (p : String) : IO (Option String) :=
  (do pure (some (← IO.FS.readFile p))) <|> pure none

/-- Run `lung-telemetry backup` against a given `SinkClickHouse.Transport`. -/
def mainWith (tr : Lung.SinkClickHouse.Transport) (args : List String) : IO UInt32 :=
  LungSpec.TelemetryBackup.runM args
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

end Lung.TelemetryBackup
