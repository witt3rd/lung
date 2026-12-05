import LeanJson.Compat
import Std.Time
import LungSpec.ScratchSweep

/-! # Lung.ScratchSweepPort: thin I/O port executing `LungSpec.ScratchSweep` over the host `tmp` root (I-19)

Thin I/O boundary over `System.FilePath`, `IO.FS`, `Std.Time.Timestamp`, and `/proc` driving
`LungSpec.ScratchSweep`:
* `readRunClaims`: scans `<home>/runs/<id>/` via `LungSpec.ScratchSweep.readRunClaimsPortM`.
* `readCandidate`: inspects one entry directly under `tmp` using `symlinkMetadata` (never
  following symlinks), delegating assembly to `LungSpec.ScratchSweep.readCandidatePortM`.
* `listCandidatesIO`: lists `tmp` entries in deterministic filename order, failing closed (`none`)
  if the directory cannot be read, via `LungSpec.ScratchSweep.listCandidatesPortM`.
* `sweepWith`: runs `LungSpec.ScratchSweep.sweepWithPortM` over `System.FilePath`, `IO.FS`,
  `clock`, and `say`, deciding nothing of its own.
-/
namespace Lung.ScratchSweepPort

open LeanJson.Compat LungSpec.ScratchSweep

/-- Runtime clock source: current epoch seconds. -/
abbrev nowSeconds : IO Nat :=
  nowSecondsM Std.Time.Timestamp.now

/-- Check whether `/proc/<pid>/stat` exists and is not a zombie (`Z`). -/
abbrev isPidActive : Nat → IO Bool :=
  isPidActiveM IO.FS.readFile

/-- Scan `<home>/runs/` for claimed `scratch` paths and active-PID-associated scratch paths.
Returns `(claimedPaths, activePidScratchPaths)`. -/
abbrev readRunClaims : String → IO (List String × List String) :=
  readRunClaimsPortM System.FilePath.pathExists System.FilePath.readDir System.FilePath.isDir IO.FS.readFile

/-- Inspect one directory entry under `root` into a `LungSpec.ScratchSweep.Candidate`, failing
closed on unreadable metadata via `LungSpec.ScratchSweep.readCandidatePortM`. -/
abbrev readCandidate : String → List String → IO.FS.DirEntry → IO Candidate :=
  readCandidatePortM System.FilePath.symlinkMetadata IO.FS.readFile

/-- List entries directly under `root` in deterministic filename order.
Returns `none` when `root` does not exist or cannot be read (fail-closed: `ScratchSweep.entries`
removes nothing on `none`). -/
abbrev listCandidatesIO : String → List String → IO (Option (List Candidate)) :=
  listCandidatesPortM System.FilePath.readDir System.FilePath.symlinkMetadata IO.FS.readFile

abbrev SweepResult := LungSpec.ScratchSweep.SweepResult

/-- Execute `LungSpec.ScratchSweep.entries` over the host profile `prof` and run records under
`home`, emitting log lines via `say` and removing only the selected paths. -/
abbrev sweepWith (prof : Json) (home : String) (say : String → IO Unit)
    (clock : IO Nat := nowSeconds) : IO SweepResult :=
  sweepWithPortM System.FilePath.pathExists System.FilePath.readDir System.FilePath.isDir
    System.FilePath.symlinkMetadata IO.FS.readFile IO.FS.removeDirAll prof home say clock

end Lung.ScratchSweepPort
