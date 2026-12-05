import LeanJson.Compat
import Std.Time
import LungSpec.TelemetryShip
import LungSpec.TelemetryLifecycle
import Lung.SinkClickHouse
import Lung.SinkOtlp
/-! # `Lung.TelemetryShip`: `lung-telemetry ship` — the spool shipper boundary (decision 0070 V1, V2, V8; 0054 principles 4 and 6)

A BOUNDARY over `LungSpec.TelemetryShip`:
* Reads `<spool_dir>/<run>.jsonl` files without locking or blocking the agent (`wholeLines` reads only `\n`-complete lines).
* Keeps an atomic cursor per spool file in `<spool_dir>/.ship/<run>.cursor` (`Cursor.encode` / `Cursor.decode`, written via `.tmp` + `rename`).
* Batches events (`batch_rows`), inserts them idempotently through the sink port (`Lung.SinkClickHouse.Handle`), preserves the cursor on transient failure so the next `poll_ms` pass retries (never loses an event), and emits a counted `loss` event (`TelemetryEvent.Kind.loss`) on the first permanent rejection (`400`/`422`) or corrupt line.
* Off (`telemetry` or `telemetry.sink` absent/`false` in the profile) exits 0 immediately without opening or creating anything.
* Decides nothing (`deciding = 0` under G2): every branch, parser and constructor lives in `LungSpec.TelemetryShip`. -/
namespace Lung.TelemetryShip
open LeanJson.Compat LungSpec LungSpec.TelemetryShip LungSpec.TelemetryLifecycle

private def ioHooks : ShipIOHooks IO :=
  mkShipIOHooks IO.FS.readFile System.FilePath.pathExists IO.FS.createDirAll
    IO.setAccessRights IO.FS.writeFile IO.FS.rename Std.Time.Timestamp.now
    System.FilePath.readDir IO.Process.getPID IO.getEnv IO.sleep

/-- Drain all currently available complete slices of one `<run>.jsonl` file; stops early on transient/auth sink failure (preserving cursor). -/
abbrev drainFile (snk : Lung.SinkClickHouse.Handle) (spoolDir tenant inst image commit name run : String)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO ShipResult :=
  drainFileS ioHooks Lung.SinkClickHouse.Handle.insertBatch Lung.SinkOtlp.Handle.exportBatch
    Lung.SinkClickHouse.Handle.cfg snk spoolDir tenant inst image commit name run otlp?

/-- One pass across every `<run>.jsonl` in `ready.spoolDir` using an open `snk` and optional OTLP sink. -/
abbrev shipReady (snk : Lung.SinkClickHouse.Handle) (prof : Json) (ready : ShipReady)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO UInt32 :=
  shipReadyS ioHooks Lung.SinkClickHouse.Handle.insertBatch Lung.SinkOtlp.Handle.exportBatch
    snk prof ready otlp?

/-- One pass from a parsed host profile JSON (used by the conformance suite and `--once`). -/
abbrev shipOnceWith (tr : Lung.SinkClickHouse.Transport) : Json → IO UInt32 :=
  shipOnceS ioHooks (Lung.SinkClickHouse.openWith tr) Refusal.message Lung.SinkClickHouse.Handle.cfg
    Lung.SinkClickHouse.Handle.insertBatch Lung.SinkOtlp.Handle.exportBatch
    (Lung.SinkOtlp.openWith tr) TelemetryOtlp.Refusal.message IO.eprintln

abbrev loopShip (snk : Lung.SinkClickHouse.Handle) (prof : Json) (ready : ShipReady)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO UInt32 :=
  loopShipS ioHooks Lung.SinkClickHouse.Handle.insertBatch Lung.SinkOtlp.Handle.exportBatch
    snk prof ready otlp?

/-- Entry point of `lung-telemetry`: `lung-telemetry ship [PROFILE.json] [--once]`. -/
abbrev mainWith (tr : Lung.SinkClickHouse.Transport) : List String → IO UInt32 :=
  mainS ioHooks IO.eprintln (Lung.SinkOtlp.openWith tr) TelemetryOtlp.Refusal.message
    (Lung.SinkClickHouse.mkHandle tr) Lung.SinkClickHouse.Handle.insertBatch Lung.SinkOtlp.Handle.exportBatch

abbrev main : List String → IO UInt32 :=
  mainWith Lung.SinkClickHouse.httpTransport

end Lung.TelemetryShip
