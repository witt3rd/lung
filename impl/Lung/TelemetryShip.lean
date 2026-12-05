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

private def ioPorts : ShipPorts IO where
  readOpt := fun p => (do pure (some (← IO.FS.readFile p))) <|> pure none
  pathExists := fun p => System.FilePath.pathExists p
  createDirAll := fun d => IO.FS.createDirAll d
  chmodDir := fun dir => IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
  writeFile := fun p s => IO.FS.writeFile p s
  chmodFile := fun tmp => IO.setAccessRights tmp { user := { read := true, write := true } }
  renameFile := fun a b => IO.FS.rename a b
  nowMs := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
  readDirNames := fun d => do pure ((← (System.FilePath.mk d).readDir).toList.map (·.fileName))
  getPid := do pure (← IO.Process.getPID).toNat
  getEnv := fun k => IO.getEnv k
  sleep := fun w => IO.sleep w.toUInt32

private def postToSinks (snk : Lung.SinkClickHouse.Handle) (otlp? : Option Lung.SinkOtlp.Handle)
    (evs : List TelemetryEvent.Event) : IO (Except String Unit) :=
  postToSinksM snk.insertBatch (otlp?.map (·.exportBatch)) evs

/-- Drain all currently available complete slices of one `<run>.jsonl` file; stops early on transient/auth sink failure (preserving cursor). -/
def drainFile (snk : Lung.SinkClickHouse.Handle) (spoolDir tenant inst image commit name run : String)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO ShipResult :=
  drainFileP ioPorts (postToSinks snk otlp?) snk.cfg.batchRows spoolDir tenant inst image commit name run

/-- One pass across every `<run>.jsonl` in `ready.spoolDir` using an open `snk` and optional OTLP sink. -/
def shipReady (snk : Lung.SinkClickHouse.Handle) (prof : Json) (ready : ShipReady)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO UInt32 :=
  shipReadyP ioPorts (postToSinks snk otlp?) prof ready

/-- One pass from a parsed host profile JSON (used by the conformance suite and `--once`). -/
def shipOnceWith (tr : Lung.SinkClickHouse.Transport) (prof : Json) : IO UInt32 :=
  shipOnceP ioPorts
    (Lung.SinkClickHouse.openWith tr) Refusal.message (·.cfg)
    (fun snk otlp? => postToSinks snk otlp?)
    (Lung.SinkOtlp.openWith tr) TelemetryOtlp.Refusal.message
    IO.eprintln prof

partial def loopShip (snk : Lung.SinkClickHouse.Handle) (prof : Json) (ready : ShipReady)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO UInt32 :=
  loopShipP ioPorts (postToSinks snk otlp?) prof ready

/-- Entry point of `lung-telemetry`: `lung-telemetry ship [PROFILE.json] [--once]`. -/
def mainWith (tr : Lung.SinkClickHouse.Transport) (args : List String) : IO UInt32 :=
  mainP ioPorts args IO.eprintln
    (Lung.SinkOtlp.openWith tr) TelemetryOtlp.Refusal.message
    (fun ready otlp? => postToSinks (Lung.SinkClickHouse.mkHandle tr ready.cfg ready.password) otlp?)

def main (args : List String) : IO UInt32 :=
  mainWith Lung.SinkClickHouse.httpTransport args

end Lung.TelemetryShip
