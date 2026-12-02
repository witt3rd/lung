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
def open? (prof : Json) (id role : String) : IO (Option Spool) := do
  let some cfg := Cfg.ofProfile prof | pure none
  let git ← (commitDir prof).mapM fun d =>
    (some <$> IO.Process.output (gitSpawnArgs d)) <|> pure none
  let image ← IO.getEnv imageVar
  let commit ← IO.getEnv commitVar
  let plan := mkSpoolPlan cfg prof id role (← IO.Process.getPID) image commit git
  pure (some { plan, acct := ← IO.mkRef initAcct })

/-- Write one batch whole, under the file's lock; throws on any fault (the caller counts it). -/
private def write (sp : Spool) (xs : List (Nat × TelemetryEvent.Kind)) : IO Unit := do
  let path ← IO.ofExcept (pathOrErr sp.plan.path)
  let existed ← System.FilePath.pathExists sp.plan.cfg.dir
  IO.FS.createDirAll sp.plan.cfg.dir
  unless existed do IO.setAccessRights sp.plan.cfg.dir dirRights
  let h ← IO.FS.Handle.mk path .append
  IO.setAccessRights path fileRights
  h.lock
  try
    h.putStr (formatBatchText sp.plan.who (← IO.FS.readFile path) xs)
    h.flush
  finally h.unlock

/-- Report a transition: its events (`Mark.items`) are appended. Total: a failure is counted, never raised. -/
def emitMark (sp : Spool) (m : Mark) : IO Unit := do
  let xs := m.items sp.plan.who (← nowMs)
  let a ← sp.acct.get
  let ok ← (do (a.plan xs).forM (write sp); pure true) <|> pure false
  sp.acct.set (a.settle xs ok)

/-- `emitMark` for a spool that may be off. -/
def emit (sp : Option Spool) (m : Mark) : IO Unit := sp.forM (emitMark · m)

/-- A supervisor event, as the run's transition. -/
def emitRun (sp : Option Spool) (e : VbmDispatcher.RunEvent) : IO Unit := emit sp (mRun e)

/-- The journal of the run: its file's bytes (`none` when there is no file, `some none` when it cannot be read). -/
def emitJournal (sp : Option Spool) (model : String) (start : Nat) (path : String) : IO Unit := do
  let file ← if ← System.FilePath.pathExists path
    then (journalReadOk <$> IO.FS.readBinFile path) <|> pure journalReadErr
    else pure journalMissing
  emit sp (journalMark model start file)

end Lung.TelemetrySpool
