import LungSpec.TelemetryMigrate
import Lung.Durable
import Lung.SinkClickHouse
/-! # `Lung.TelemetryMigrate`: `lung-telemetry migrate [PROFILE.json] [--dry-run] [--adopt N]` (decision 0070; the second half of `LungSpec.TelemetryMigrate`)

A BOUNDARY over `LungSpec.TelemetryMigrate`:
* Binds `LungSpec.TelemetryMigrate.runM` to `IO.getEnv`, `IO.FS.readFile`, `System.FilePath.readDir`, `Lung.sha256Hex`, `Lung.SinkClickHouse.Transport`, `IO.println`, and `IO.eprintln`.
* Decides nothing: CLI parsing, profile path resolution, profile parsing, credential discipline, migration file ordering, planning, SQL statements, action execution, and refusal mapping live in `LungSpec.TelemetryMigrate`.
* No number of ours: the request deadline is the profile's `telemetry.migrate.timeout_ms` (harm: a hung connection holding the command). -/
namespace Lung.TelemetryMigrate

private def readOpt (p : String) : IO (Option String) :=
  (do pure (some (← IO.FS.readFile p))) <|> pure none

private def readDirEntries (dir : String) : IO (Option (List (String × String))) :=
  (do
    let es ← (System.FilePath.mk dir).readDir
    pure (some (← es.toList.mapM fun e => do pure (e.fileName, ← IO.FS.readFile e.path))))
  <|> pure none

/-- Entry point of `lung-telemetry migrate`: 0, or the failure's one line on stderr and its code. -/
def mainWith (tr : Lung.SinkClickHouse.Transport) (args : List String) : IO UInt32 :=
  LungSpec.TelemetryMigrate.runM args
    (fun k => IO.getEnv k)
    readOpt
    readDirEntries
    Lung.sha256Hex
    (fun url hdrs sql timeoutMs =>
      try pure (.ok (← tr "POST" url hdrs "text/plain" sql timeoutMs))
      catch e => pure (.error (toString e)))
    IO.println
    IO.eprintln

end Lung.TelemetryMigrate
