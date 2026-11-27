import LeanJson.Compat
import LungSpec.JsonBridge
import Std.Time
import LungSpec.TelemetryLifecycle
/-! # `Lung.TelemetrySpool`: a host's durable spool of typed telemetry events (decision 0070 V1, V2, V8; behind the host profile key `telemetry`)

A BOUNDARY: it appends the text `LungSpec.TelemetryLifecycle` gives it to `<spool_dir>/<run>.jsonl` and decides nothing. Which events a transition emits (`Mark.items`), their numbering and text (`Batch.text`, from the file's own line count `lineCount`),
the counted loss (`Acct.plan`, `Acct.settle`; the file's model is `Life.emit`), whether it is on at all (`Cfg.ofProfile`) and the instance's name are the spec's. What is left here is the bytes: a directory made owner-only, one whole write under
an exclusive lock on the file, the clock, the process id, the environment, the read of the journal's bytes and one `git rev-parse` when the build names no commit. A write that fails is caught, never raised: the account counts it (`SinkLaws`). Off (`open?` is `none`) opens nothing. -/
namespace Lung.TelemetrySpool
open LeanJson.Compat LungSpec LungSpec.TelemetryLifecycle

structure Spool where
  cfg : Cfg
  who : Who
  path : Option String
  acct : IO.Ref Acct

def nowMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

/-- The spool of one run for one process (`role` names it in the instance), or `none` when the profile does not turn telemetry on. -/
def open? (prof : Json) (id role : String) : IO (Option Spool) := do
  let profL := JsonBridge.toLean prof
  let some cfg := Cfg.ofProfile profL | pure none
  let git ← (commitDir profL).mapM fun d => (do
    let o ← IO.Process.output { cmd := "git", args := commitArgs d }
    pure (commitOf o.exitCode.toNat o.stdout)) <|> pure none
  let image ← IO.getEnv imageVar
  let commit ← IO.getEnv commitVar
  let who := Who.of cfg id (WorkSteps.meOf profL) role (← IO.Process.getPID).toNat (pick [image]) (pick [commit, git.getD none])
  pure (some { cfg, who, path := cfg.file id, acct := ← IO.mkRef ⟨0, 0, 0⟩ })

/-- Write one batch whole, under the file's lock; throws on any fault (the caller counts it). -/
private def write (sp : Spool) (xs : List (Nat × TelemetryEvent.Kind)) : IO Unit := do
  let some path := sp.path | throw (IO.userError "the run's name is not one path component")
  let existed ← System.FilePath.pathExists sp.cfg.dir
  IO.FS.createDirAll sp.cfg.dir
  unless existed do IO.setAccessRights sp.cfg.dir { user := { read := true, write := true, execution := true } }
  let h ← IO.FS.Handle.mk path .append
  IO.setAccessRights path { user := { read := true, write := true } }
  h.lock
  try
    h.putStr (Batch.text sp.who (lineCount (← IO.FS.readFile path) + 1) xs)
    h.flush
  finally h.unlock

/-- Report a transition: its events (`Mark.items`) are appended. Total: a failure is counted, never raised. -/
def emitMark (sp : Spool) (m : Mark) : IO Unit := do
  let xs := m.items sp.who (← nowMs)
  let a ← sp.acct.get
  let ok ← (do (a.plan xs).forM (write sp); pure true) <|> pure false
  sp.acct.set (a.settle xs ok)

/-- `emitMark` for a spool that may be off. -/
def emit (sp : Option Spool) (m : Mark) : IO Unit := sp.forM (emitMark · m)

/-- A supervisor event, as the run's transition. -/
def emitRun (sp : Option Spool) (e : VbmDispatcher.RunEvent) : IO Unit := emit sp (mRun e)

/-- The journal of the run: its file's bytes (`none` when there is no file, `some none` when it cannot be read). -/
def emitJournal (sp : Option Spool) (model : String) (start : Nat) (path : String) : IO Unit := do
  let file ← if ← System.FilePath.pathExists path then (do pure (some (some (← IO.FS.readBinFile path)))) <|> pure (some none) else pure none
  emit sp (mJournal model start file)

end Lung.TelemetrySpool
