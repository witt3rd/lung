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
* Batches events (`batch_rows`), inserts them idempotently through the sink port (`Lung.SinkClickHouse.Handle`), retries with `LungSpec.Agent.retryDelay` (`500 ms .. 10 s`, `Retry-After` up to `120 s`), never loses an event on transient failure (cursor unmoved), and emits a counted `loss` event (`TelemetryEvent.Kind.loss`) for any corrupt line or permanently rejected batch.
* Off (`telemetry` or `telemetry.sink` absent/`false` in the profile) exits 0 immediately without opening or creating anything.
* Decides nothing (`deciding = 0` under G2): every branch, parser and constructor lives in `LungSpec.TelemetryShip`. -/
namespace Lung.TelemetryShip
open LeanJson.Compat LungSpec LungSpec.TelemetryShip LungSpec.TelemetryLifecycle

private def nowMs : IO Nat := do
  pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

private def readOpt (p : String) : IO (Option String) :=
  (do pure (some (← IO.FS.readFile p))) <|> pure none

private def readCursor (spoolDir run : String) : IO Cursor :=
  readCursorM readOpt spoolDir run

private def writeCursor (spoolDir run : String) (c : Cursor) : IO Unit :=
  writeCursorM
    (fun p => System.FilePath.pathExists p)
    (fun d => IO.FS.createDirAll d)
    (fun dir => IO.setAccessRights dir { user := { read := true, write := true, execution := true } })
    (fun p s => IO.FS.writeFile p s)
    (fun tmp => IO.setAccessRights tmp { user := { read := true, write := true } })
    (fun a b => IO.FS.rename a b)
    spoolDir run c

private def postToSinks (snk : Lung.SinkClickHouse.Handle) (otlp? : Option Lung.SinkOtlp.Handle)
    (evs : List TelemetryEvent.Event) : IO (Except String Unit) :=
  postToSinksM snk.insertBatch (otlp?.map (·.exportBatch)) evs

/-- Drain all currently available complete slices of one `<run>.jsonl` file; stops early on transient/auth sink failure (preserving cursor). -/
def drainFile (snk : Lung.SinkClickHouse.Handle) (spoolDir tenant inst image commit name run : String)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO ShipResult :=
  drainFileM
    (do pure ((← readOpt (spoolPath spoolDir name)).getD ""))
    (readCursor spoolDir run)
    (writeCursor spoolDir run)
    nowMs
    (postToSinks snk otlp?)
    (fun w => IO.sleep w.toUInt32)
    snk.cfg.batchRows
    snk.cfg.maxAttempts
    tenant inst image commit run

/-- One pass across every `<run>.jsonl` in `ready.spoolDir` using an open `snk` and optional OTLP sink. -/
def shipReady (snk : Lung.SinkClickHouse.Handle) (prof : Json) (ready : ShipReady)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO UInt32 :=
  shipReadyM
    (fun p => System.FilePath.pathExists p)
    (fun d => do pure ((← (System.FilePath.mk d).readDir).toList.map (·.fileName)))
    (do pure (← IO.Process.getPID).toNat)
    (fun k => IO.getEnv k)
    (fun inst image commit name run => drainFile snk ready.spoolDir ready.tenant inst image commit name run otlp?)
    prof ready

/-- One pass from a parsed host profile JSON (used by the conformance suite and `--once`). -/
def shipOnceWith (tr : Lung.SinkClickHouse.Transport) (prof : Json) : IO UInt32 :=
  shipOnceM
    (fun p => do
      match ← Lung.SinkClickHouse.openWith tr p with
      | .error r => pure (.error r.message)
      | .ok none => pure (.ok none)
      | .ok (some snk) => pure (.ok (some (snk, snk.cfg))))
    (fun p => do
      match ← Lung.SinkOtlp.openWith tr p with
      | .error r => pure (.error r.message)
      | .ok otlp? => pure (.ok otlp?))
    IO.eprintln
    (fun snk p ready otlp? => shipReady snk p ready otlp?)
    prof

partial def loopShip (snk : Lung.SinkClickHouse.Handle) (prof : Json) (ready : ShipReady)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO UInt32 := do
  discard <| shipReady snk prof ready otlp?
  IO.sleep ready.cfg.pollMs.toUInt32
  loopShip snk prof ready otlp?

/-- Entry point of `lung-telemetry`: `lung-telemetry ship [PROFILE.json] [--once]`. -/
def mainWith (tr : Lung.SinkClickHouse.Transport) (args : List String) : IO UInt32 := do
  let b ← bootM args (fun k => IO.getEnv k) readOpt
  runBootM b IO.eprintln
    (fun prof ready =>
      withOtlpM
        (do match ← Lung.SinkOtlp.openWith tr prof with
            | .error r => pure (.error r.message)
            | .ok otlp? => pure (.ok otlp?))
        IO.eprintln
        (fun otlp? => shipReady (Lung.SinkClickHouse.mkHandle tr ready.cfg ready.password) prof ready otlp?))
    (fun prof ready =>
      withOtlpM
        (do match ← Lung.SinkOtlp.openWith tr prof with
            | .error r => pure (.error r.message)
            | .ok otlp? => pure (.ok otlp?))
        IO.eprintln
        (fun otlp? => loopShip (Lung.SinkClickHouse.mkHandle tr ready.cfg ready.password) prof ready otlp?))

def main (args : List String) : IO UInt32 :=
  mainWith Lung.SinkClickHouse.httpTransport args

end Lung.TelemetryShip
