import LeanJson.Compat
import Std.Time
import LungSpec.ScratchSweep
import LungSpec.ServeRun

/-! # Lung.ScratchSweepPort: thin I/O port executing `LungSpec.ScratchSweep` over the host `tmp` root (I-19)

Thin I/O boundary over `System.FilePath`, `IO.FS`, `Std.Time.Timestamp`, and `/proc` driving
`LungSpec.ScratchSweep`:
* `readRunClaims`: scans `<home>/runs/<id>/` via `LungSpec.ScratchSweep.readRunClaimsM`.
* `readCandidate`: inspects one entry directly under `tmp` using `symlinkMetadata` (never
  following symlinks), delegating assembly to `LungSpec.ScratchSweep.readCandidateWith`.
* `listCandidatesIO`: lists `tmp` entries in deterministic filename order, failing closed (`none`)
  if the directory cannot be read.
* `sweepWith`: runs `LungSpec.ScratchSweep.sweepWithM` over `readRunClaims`, `listCandidatesIO`,
  `clock`, `say`, and `IO.FS.removeDirAll`, deciding nothing of its own.
-/
namespace Lung.ScratchSweepPort

open LeanJson.Compat LungSpec.ScratchSweep

/-- Runtime clock source: current epoch seconds. -/
def nowSeconds : IO Nat := do
  pure (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

private def readOpt (p : String) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

private def dirExistsIO (p : String) : IO Bool :=
  System.FilePath.pathExists p

private def isDirIO (p : String) : IO Bool := do
  try (System.FilePath.mk p).isDir catch _ => pure false

private def readDirOpt (dir : String) : IO (Option (Array IO.FS.DirEntry)) := do
  try pure (some (← System.FilePath.readDir dir)) catch _ => pure none

private def symlinkMetadataOpt (p : System.FilePath) : IO (Option IO.FS.Metadata) := do
  try pure (some (← p.symlinkMetadata)) catch _ => pure none

private def readSubdirsIO (dir : String) : IO (Option (List String)) :=
  readSubdirsM readDirOpt dir

private def removeDirIO (path : String) : IO (Except String Unit) := do
  try
    IO.FS.removeDirAll path
    pure (.ok ())
  catch e =>
    pure (.error (toString e))

/-- Check whether `/proc/<pid>/stat` exists and is not a zombie (`Z`). -/
def isPidActive (pid : Nat) : IO Bool := do
  pure (pidActiveOfStat (← readOpt (LungSpec.ServeRun.procStatPath pid)))

/-- Scan `<home>/runs/` for claimed `scratch` paths and active-PID-associated scratch paths.
Returns `(claimedPaths, activePidScratchPaths)`. -/
def readRunClaims (home : String) : IO (List String × List String) :=
  readRunClaimsM dirExistsIO readSubdirsIO isDirIO readOpt isPidActive home

/-- Inspect one directory entry under `root` into a `LungSpec.ScratchSweep.Candidate`, failing
closed on unreadable metadata via `LungSpec.ScratchSweep.readCandidateM`. -/
def readCandidate (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry) :
    IO Candidate :=
  readCandidateM symlinkMetadataOpt readOpt isPidActive root activePidPaths e

/-- List entries directly under `root` in deterministic filename order.
Returns `none` when `root` does not exist or cannot be read (fail-closed: `ScratchSweep.entries`
removes nothing on `none`). -/
def listCandidatesIO (root : String) (activePidPaths : List String) :
    IO (Option (List Candidate)) :=
  listCandidatesM readDirOpt symlinkMetadataOpt readOpt isPidActive root activePidPaths

abbrev SweepResult := LungSpec.ScratchSweep.SweepResult

/-- Execute `LungSpec.ScratchSweep.entries` over the host profile `prof` and run records under
`home`, emitting log lines via `say` and removing only the selected paths. -/
def sweepWith (prof : Json) (home : String) (say : String → IO Unit)
    (clock : IO Nat := nowSeconds) : IO SweepResult :=
  sweepWithM readRunClaims listCandidatesIO clock say removeDirIO prof home

end Lung.ScratchSweepPort
