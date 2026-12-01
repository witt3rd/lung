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

private def readCursor (spoolDir run : String) : IO Cursor := do
  match ← readOpt (cursorPath spoolDir run) with
  | some s => pure (Cursor.decode s)
  | none => pure {}

private def writeCursor (spoolDir run : String) (c : Cursor) : IO Unit := do
  let dir := cursorDir spoolDir
  let existed ← System.FilePath.pathExists dir
  IO.FS.createDirAll dir
  unless existed do
    IO.setAccessRights dir { user := { read := true, write := true, execution := true } }
  let dst := cursorPath spoolDir run
  let tmp := cursorTmpPath spoolDir run
  IO.FS.writeFile tmp c.encode
  IO.setAccessRights tmp { user := { read := true, write := true } }
  IO.FS.rename tmp dst

private def postToSinks (snk : Lung.SinkClickHouse.Handle) (otlp? : Option Lung.SinkOtlp.Handle)
    (evs : List TelemetryEvent.Event) : IO (Except String Unit) := do
  match ← snk.insertBatch evs with
  | .error e => pure (.error e)
  | .ok () =>
    match otlp? with
    | none => pure (.ok ())
    | some otlp => otlp.exportBatch evs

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
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO UInt32 := do
  unless ← System.FilePath.pathExists ready.spoolDir do return 0
  let entries ← (System.FilePath.mk ready.spoolDir).readDir
  let names := entries.toList.map (·.fileName)
  let (inst, image, commit) := shipperMeta prof (← IO.Process.getPID).toNat (← IO.getEnv imageVar) (← IO.getEnv commitVar)
  shipPassM names (fun name run => drainFile snk ready.spoolDir ready.tenant inst image commit name run otlp?)

/-- One pass from a parsed host profile JSON (used by the conformance suite and `--once`). -/
def shipOnceWith (tr : Lung.SinkClickHouse.Transport) (prof : Json) : IO UInt32 := do
  let some sc := Cfg.ofProfile prof | return 0
  match ← Lung.SinkClickHouse.openWith tr prof with
  | .error r =>
    IO.eprintln r.message
    return 2
  | .ok none => return 0
  | .ok (some snk) =>
    match ← Lung.SinkOtlp.openWith tr prof with
    | .error r =>
      IO.eprintln r.message
      return 2
    | .ok otlp? =>
      shipReady snk prof { spoolDir := sc.dir, tenant := sc.tenant, cfg := snk.cfg, password := "", once := true } otlp?

partial def loopShip (snk : Lung.SinkClickHouse.Handle) (prof : Json) (ready : ShipReady)
    (otlp? : Option Lung.SinkOtlp.Handle := none) : IO UInt32 := do
  discard <| shipReady snk prof ready otlp?
  IO.sleep ready.cfg.pollMs.toUInt32
  loopShip snk prof ready otlp?

/-- Entry point of `lung-telemetry`: `lung-telemetry ship [PROFILE.json] [--once]`. -/
def mainWith (tr : Lung.SinkClickHouse.Transport) (args : List String) : IO UInt32 := do
  let b ← bootM args (fun k => IO.getEnv k) readOpt
  runBootM b IO.eprintln
    (fun prof ready => do
      match ← Lung.SinkOtlp.openWith tr prof with
      | .error r =>
        IO.eprintln r.message
        return 2
      | .ok otlp? =>
        shipReady (Lung.SinkClickHouse.mkHandle tr ready.cfg ready.password) prof ready otlp?)
    (fun prof ready => do
      match ← Lung.SinkOtlp.openWith tr prof with
      | .error r =>
        IO.eprintln r.message
        return 2
      | .ok otlp? =>
        loopShip (Lung.SinkClickHouse.mkHandle tr ready.cfg ready.password) prof ready otlp?)

def main (args : List String) : IO UInt32 :=
  mainWith Lung.SinkClickHouse.httpTransport args

end Lung.TelemetryShip
