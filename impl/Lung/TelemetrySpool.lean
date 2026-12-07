import LeanJson.Compat
import Std.Time
import LungSpec.TelemetrySpoolPlan
/-! # `Lung.TelemetrySpool`: a host's durable spool of typed telemetry events (decision 0070 V1, V2, V8; behind the host profile key `telemetry`)

A BOUNDARY: it appends the text `LungSpec.TelemetrySpoolPlan` / `LungSpec.TelemetryLifecycle` gives it to `<spool_dir>/<run>.jsonl` and decides nothing. Which events a transition emits (`Mark.items`), their numbering and text (`formatBatchText`, from the file's own line count),
the counted loss (`Acct.plan`, `Acct.settle`; the file's model is `Life.emit`), whether it is on at all (`Cfg.ofProfile`), the path/record formatting (`mkSpoolPlan`, `pathOrErr`, `journalMissing`/`journalReadErr`/`journalReadOk`, `dirRights`, `fileRights`, `gitSpawnArgs`, `timestampToMs`, `invalidRunPathErr`), hook-bundle wiring (`TelemetrySpoolHooks`, `mkTelemetrySpoolHooks`, `*H`), and the concrete `IO` binding (`ioSpoolHooks`, `io*`) are the spec's. What is left here is the bytes: a directory made owner-only, one whole write under
an exclusive lock on the file, the clock, the process id, the environment, the read of the journal's bytes and one `git rev-parse` when the build names no commit. A write that fails is caught, never raised: the account counts it (`SinkLaws`). Off (`open?` is `none`) opens nothing. -/
namespace Lung.TelemetrySpool
open LeanJson.Compat LungSpec LungSpec.TelemetryLifecycle LungSpec.TelemetrySpoolPlan

abbrev Spool := LungSpec.TelemetrySpoolPlan.Spool IO.Ref

abbrev nowMs : IO Nat := ioNowMs

/-- The spool of one run for one process (`role` names it in the instance), or `none` when the profile does not turn telemetry on. -/
abbrev open? : Json → String → String → IO (Option Spool) := ioOpen?

/-- Report a transition: its events (`Mark.items`) are appended. Total: a failure is counted, never raised. -/
abbrev emitMark : Spool → Mark → IO Unit := ioEmitMark

/-- `emitMark` for a spool that may be off. -/
abbrev emit : Option Spool → Mark → IO Unit := ioEmit

/-- A supervisor event, as the run's transition. -/
abbrev emitRun : Option Spool → VbmDispatcher.RunEvent → IO Unit := ioEmitRun

/-- The journal of the run: its file's bytes (`none` when there is no file, `some none` when it cannot be read). -/
abbrev emitJournal : Option Spool → String → Nat → String → IO Unit := ioEmitJournal

end Lung.TelemetrySpool
