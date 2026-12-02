import Std.Time
import LungSpec.TelemetryLifecycle
/-! # `LungSpec.TelemetrySpoolPlan`: pure path, command, rights, and record formatting for `Lung.TelemetrySpool`

`impl/Lung/TelemetrySpool.lean` is a pure I/O boundary: it runs the clock, pid, environment,
git command, filesystem locking, and `IO.Ref`. Every pure construction—access rights,
git `SpawnArgs`, initial account, `Who`/path assembly, batch text formatting, and
error messages—lives here as total functions with theorems and non-vacuity witnesses.

incubating: none (specific to lung's telemetry spool). -/

namespace LungSpec.TelemetrySpoolPlan
open LeanJson.Compat LungSpec.TelemetryLifecycle

/-- Owner-only `rwx` rights for a newly created telemetry spool directory. -/
def dirRights : IO.FileRight := { user := { read := true, write := true, execution := true } }

/-- Owner-only `rw` rights for a telemetry spool `.jsonl` file. -/
def fileRights : IO.FileRight := { user := { read := true, write := true } }

/-- Error raised when a run id is not a single path component (`Cfg.file id = none`). -/
def invalidRunPathErr : IO.Error := IO.userError "the run's name is not one path component"

/-- Initial empty spool account (`lost = 0, data = 0, sunk = 0`). -/
def initAcct : Acct := ⟨0, 0, 0⟩

/-- `git rev-parse HEAD` spawn arguments for reading a checkout's commit. -/
def gitSpawnArgs (dir : String) : IO.Process.SpawnArgs :=
  { cmd := "git", args := commitArgs dir }

/-- Construct `Who` from the host profile, run id, role, pid, env readings, and optional git commit. -/
def mkWho (cfg : Cfg) (prof : Json) (id role : String) (pid : Nat)
    (image commit : Option String) (gitCommit : Option String) : Who :=
  Who.of cfg id (WorkSteps.meOf prof) role pid (pick [image]) (pick [commit, gitCommit])

/-- Format the JSON-lines text to append for a batch, continuing `seq` from the file's existing line count. -/
def formatBatchText (w : Who) (existingContents : String) (xs : List (Nat × TelemetryEvent.Kind)) : String :=
  Batch.text w (lineCount existingContents + 1) xs

/-- Convert a `Std.Time.Timestamp` to milliseconds since the Unix epoch (`Nat`). -/
def timestampToMs (t : Std.Time.Timestamp) : Nat :=
  t.toMillisecondsSinceUnixEpoch.val.toNat

/-- Format the `Who` and optional file path for `open?` given the environment and git readings. -/
def openPlan (cfg : Cfg) (prof : Json) (id role : String) (pid : Nat)
    (image commit gitCommit : Option String) : Who × Option String :=
  (mkWho cfg prof id role pid image commit gitCommit, cfg.file id)

/-- Combine a git process's exit code and stdout into an optional commit string. -/
def gitCommitOf (exitCode : UInt32) (stdout : String) : Option String :=
  commitOf exitCode.toNat stdout

/-- Select the journal payload `Mark` given whether the path exists and the result of reading it. -/
def journalMark (model : String) (start : Nat) (file : Option (Option ByteArray)) : Mark :=
  mJournal model start file

/-! ## Theorems and non-vacuity witnesses -/

theorem dirRights_owner_only :
    dirRights.user.read = true ∧ dirRights.user.write = true ∧ dirRights.user.execution = true ∧
    dirRights.group = { read := false, write := false, execution := false } ∧
    dirRights.other = { read := false, write := false, execution := false } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem fileRights_owner_only :
    fileRights.user.read = true ∧ fileRights.user.write = true ∧ fileRights.user.execution = false ∧
    fileRights.group = { read := false, write := false, execution := false } ∧
    fileRights.other = { read := false, write := false, execution := false } :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem initAcct_zero : initAcct.lost = 0 ∧ initAcct.data = 0 ∧ initAcct.sunk = 0 ∧ initAcct.offered = 0 := by
  decide

theorem gitSpawnArgs_cmd (d : String) :
    (gitSpawnArgs d).cmd = "git" ∧ (gitSpawnArgs d).args = commitArgs d := ⟨rfl, rfl⟩

example : (gitSpawnArgs "/repo").args = #["-C", "/repo", "rev-parse", "HEAD"] := rfl

theorem mkWho_fields (cfg : Cfg) (prof : Json) (id role : String) (pid : Nat)
    (image commit gitCommit : Option String) :
    (mkWho cfg prof id role pid image commit gitCommit).tenant = cfg.tenant ∧
    (mkWho cfg prof id role pid image commit gitCommit).run = id ∧
    (mkWho cfg prof id role pid image commit gitCommit).item = id ∧
    (mkWho cfg prof id role pid image commit gitCommit).«instance» = instanceName (WorkSteps.meOf prof) role pid :=
  ⟨rfl, rfl, rfl, rfl⟩

example :
    let w := mkWho ⟨"/s", "t0"⟩ (Json.mkObj [("id", Json.str "h0")]) "r1" "worker" 7 (some "img1") none (some "c1")
    w.tenant = "t0" ∧ w.run = "r1" ∧ w.item = "r1" ∧ w.«instance» = "h0-worker-7" ∧
    w.image = "img1" ∧ w.commit = "c1" := by
  decide +kernel

theorem formatBatchText_empty_contents (w : Who) (xs : List (Nat × TelemetryEvent.Kind)) :
    formatBatchText w "" xs = Batch.text w 1 xs := by
  simp [formatBatchText, lineCount]

theorem formatBatchText_empty_batch (w : Who) (s : String) :
    formatBatchText w s [] = "" := by
  simp [formatBatchText, Batch.text, stamp]

example : formatBatchText ⟨"t0", "r0", "i0", "w0", "d0", "c0"⟩ "a\nb\n" [] = "" := rfl

theorem openPlan_path (cfg : Cfg) (prof : Json) (id role : String) (pid : Nat)
    (image commit gitCommit : Option String) :
    (openPlan cfg prof id role pid image commit gitCommit).2 = cfg.file id := rfl

example : (openPlan ⟨"/s", "t0"⟩ (Json.mkObj []) "run1" "worker" 1 none none none).2 = some "/s/run1.jsonl" := by
  simp [openPlan, Cfg.file]

example : (openPlan ⟨"/s", "t0"⟩ (Json.mkObj []) "a/b" "worker" 1 none none none).2 = none := by
  simp [openPlan, Cfg.file]

theorem gitCommitOf_zero (out : String) :
    gitCommitOf 0 out = some out.trimAscii.toString := rfl

theorem gitCommitOf_nonzero (c : UInt32) (out : String) (h : c.toNat ≠ 0) :
    gitCommitOf c out = none :=
  commitOf_fail c.toNat out h

example : gitCommitOf 1 "err" = none := gitCommitOf_nonzero 1 "err" (by decide)

theorem journalMark_eq (model : String) (start : Nat) (file : Option (Option ByteArray)) :
    journalMark model start file = .journal model start file := rfl

end LungSpec.TelemetrySpoolPlan
