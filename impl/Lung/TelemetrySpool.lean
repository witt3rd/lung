import LeanJson.Compat
import Std.Time
import LungSpec.TelemetrySpoolPlan
/-! # `Lung.TelemetrySpool`: a host's durable spool of typed telemetry events (decision 0070 V1, V2, V8; behind the host profile key `telemetry`)

A BOUNDARY: it appends the text `LungSpec.TelemetrySpoolPlan` / `LungSpec.TelemetryLifecycle` gives it to `<spool_dir>/<run>.jsonl` and decides nothing. Which events a transition emits (`Mark.items`), their numbering and text (`formatBatchText`, from the file's own line count),
the counted loss (`Acct.plan`, `Acct.settle`; the file's model is `Life.emit`), whether it is on at all (`Cfg.ofProfile`), the path/record formatting (`mkSpoolPlan`, `pathOrErr`, `journalMissing`/`journalReadErr`/`journalReadOk`, `dirRights`, `fileRights`, `gitSpawnArgs`, `timestampToMs`, `invalidRunPathErr`), and the instance's name are the spec's. What is left here is the bytes: a directory made owner-only, one whole write under
an exclusive lock on the file, the clock, the process id, the environment, the read of the journal's bytes and one `git rev-parse` when the build names no commit. A write that fails is caught, never raised: the account counts it (`SinkLaws`). Off (`open?` is `none`) opens nothing. -/
namespace Lung.TelemetrySpool
open LeanJson.Compat LungSpec LungSpec.TelemetryLifecycle LungSpec.TelemetrySpoolPlan

structure Spool where
  plan : SpoolPlan
  acct : IO.Ref Acct

def nowMs : IO Nat := do pure (timestampToMs (← Std.Time.Timestamp.now))

/-- The spool of one run for one process (`role` names it in the instance), or `none` when the profile does not turn telemetry on. -/
def open? (prof : Json) (id role : String) : IO (Option Spool) :=
  openM
    (fun args => (some <$> IO.Process.output args) <|> pure none)
    (fun k => IO.getEnv k)
    IO.Process.getPID
    (fun plan => do pure { plan, acct := ← IO.mkRef initAcct })
    prof id role

private def appendLocked (path : String) (rights : IO.FileRight) (format : String → String) : IO Unit :=
  appendLockedM
    (fun p => IO.FS.Handle.mk p .append)
    (fun p r => IO.setAccessRights p r)
    (·.lock)
    (fun p => IO.FS.readFile p)
    (fun h s => h.putStr s)
    (·.flush)
    (·.unlock)
    (fun a f => try a finally f)
    path rights format

/-- Write one batch whole, under the file's lock; throws on any fault (the caller counts it). -/
private def write (sp : Spool) (xs : List (Nat × TelemetryEvent.Kind)) : IO Unit :=
  writeM
    IO.ofExcept
    (fun p => System.FilePath.pathExists p)
    (fun d => IO.FS.createDirAll d)
    (fun p r => IO.setAccessRights p r)
    appendLocked
    sp.plan xs

/-- Report a transition: its events (`Mark.items`) are appended. Total: a failure is counted, never raised. -/
def emitMark (sp : Spool) (m : Mark) : IO Unit :=
  emitMarkM
    nowMs
    sp.acct.get
    sp.acct.set
    (fun ys => (do write sp ys; pure true) <|> pure false)
    sp.plan.who m

/-- `emitMark` for a spool that may be off. -/
def emit (sp : Option Spool) (m : Mark) : IO Unit := sp.forM (emitMark · m)

/-- A supervisor event, as the run's transition. -/
def emitRun (sp : Option Spool) (e : VbmDispatcher.RunEvent) : IO Unit := emit sp (mRun e)

/-- The journal of the run: its file's bytes (`none` when there is no file, `some none` when it cannot be read). -/
def emitJournal (sp : Option Spool) (model : String) (start : Nat) (path : String) : IO Unit :=
  emitJournalM
    (fun p => System.FilePath.pathExists p)
    (fun p => (some <$> IO.FS.readBinFile p) <|> pure none)
    emitMark
    sp model start path

end Lung.TelemetrySpool
