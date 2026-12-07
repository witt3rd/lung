import LeanJson.Compat
import Std.Time
import LungSpec.ScratchSweep

/-! # Lung.ScratchSweepPort: thin I/O port executing `LungSpec.ScratchSweep` over the host `tmp` root (I-19)

Thin `abbrev`s over `LungSpec.ScratchSweep`'s IO bindings (`ioNowSeconds`, `ioIsPidActive`,
`ioReadRunClaims`, `ioReadCandidate`, `ioListCandidates`, `ioSweepWith`):
* `readRunClaims`: scans `<home>/runs/<id>/` via `LungSpec.ScratchSweep.ioReadRunClaims`.
* `readCandidate`: inspects one entry directly under `tmp` using `symlinkMetadata` (never
  following symlinks), delegating assembly to `LungSpec.ScratchSweep.ioReadCandidate`.
* `listCandidatesIO`: lists `tmp` entries in deterministic filename order, failing closed (`none`)
  if the directory cannot be read, via `LungSpec.ScratchSweep.ioListCandidates`.
* `sweepWith`: runs `LungSpec.ScratchSweep.ioSweepWith` over `System.FilePath`, `IO.FS`,
  `clock`, and `say`, deciding nothing of its own.
-/
namespace Lung.ScratchSweepPort

open LeanJson.Compat LungSpec.ScratchSweep

/-- Runtime clock source: current epoch seconds. -/
abbrev nowSeconds : IO Nat :=
  ioNowSeconds

/-- Check whether `/proc/<pid>/stat` exists and is not a zombie (`Z`). -/
abbrev isPidActive : Nat → IO Bool :=
  ioIsPidActive

/-- Scan `<home>/runs/` for claimed `scratch` paths and active-PID-associated scratch paths.
Returns `(claimedPaths, activePidScratchPaths)`. -/
abbrev readRunClaims : String → IO (List String × List String) :=
  ioReadRunClaims

/-- Inspect one directory entry under `root` into a `LungSpec.ScratchSweep.Candidate`, failing
closed on unreadable metadata via `LungSpec.ScratchSweep.ioReadCandidate`. -/
abbrev readCandidate : String → List String → IO.FS.DirEntry → IO Candidate :=
  ioReadCandidate

/-- List entries directly under `root` in deterministic filename order.
Returns `none` when `root` does not exist or cannot be read (fail-closed: `ScratchSweep.entries`
removes nothing on `none`). -/
abbrev listCandidatesIO : String → List String → IO (Option (List Candidate)) :=
  ioListCandidates

abbrev SweepResult := LungSpec.ScratchSweep.SweepResult

/-- Execute `LungSpec.ScratchSweep.entries` over the host profile `prof` and run records under
`home`, emitting log lines via `say` and removing only the selected paths. -/
abbrev sweepWith : Json → String → (String → IO Unit) → (clock : IO Nat := ioNowSeconds) → IO SweepResult :=
  @ioSweepWith

end Lung.ScratchSweepPort
