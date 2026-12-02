import LeanJson.Compat
import Std.Time
import LungSpec.ScratchSweep
import LungSpec.ServeRun

/-! # Lung.ScratchSweepPort: thin I/O port executing `LungSpec.ScratchSweep` over the host `tmp` root (I-19)

Thin I/O boundary over `System.FilePath`, `IO.FS`, `Std.Time.Timestamp`, and `/proc` driving
`LungSpec.ScratchSweep`:
* `readRunClaims`: scans `<home>/runs/<id>/` to collect claimed `scratch` paths from live run
  records (`scratch` file) and active PIDs (`pid` / `worker.pid` whose `/proc/<pid>/stat` is
  present and non-zombie).
* `readCandidate`: inspects one entry directly under `tmp` using `symlinkMetadata` (never
  following symlinks), checking `FileType.dir`, `FileType.symlink`, readable `modified.sec`, and
  whether any active PID's `cwd` or `environ` or run record associates with the entry.
* `listCandidatesIO`: lists `tmp` entries in deterministic filename order, failing closed (`none`)
  if the directory cannot be read.
* `sweepWith`: runs `LungSpec.ScratchSweep.wantsList`, `readRunClaims`, `listCandidatesIO`, and
  executes `LungSpec.ScratchSweep.entries` (say line then `IO.FS.removeDirAll`), deciding nothing
  of its own.
-/
namespace Lung.ScratchSweepPort

open LeanJson.Compat LungSpec.ScratchSweep

/-- Runtime clock source: current epoch seconds. -/
def nowSeconds : IO Nat := do
  pure (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

private def readOpt (p : String) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

private def readTrimmedOpt (p : String) : IO (Option String) := do
  pure (trimNonEmpty (← readOpt p))

/-- Check whether `/proc/<pid>/stat` exists and is not a zombie (`Z`). -/
def isPidActive (pid : Nat) : IO Bool := do
  pure (pidActiveOfStat (← readOpt (LungSpec.ServeRun.procStatPath pid)))

/-- Check whether any `pid` or `worker.pid` text in a run record names an active PID. -/
private def recordHasActivePid (runDir : String) : IO Bool :=
  hasAnyActivePid (recordPidPaths runDir) readOpt isPidActive

/-- Scan `<home>/runs/` for claimed `scratch` paths and active-PID-associated scratch paths.
Returns `(claimedPaths, activePidScratchPaths)`. -/
def readRunClaims (home : String) : IO (List String × List String) := do
  let dir := LungSpec.ServeRun.runsDir home
  unless ← System.FilePath.pathExists dir do return ([], [])
  let entries ← try
    pure (sortDirEntries (← System.FilePath.readDir dir))
  catch _ =>
    return ([], [])
  let mut acc : List String × List String := ([], [])
  for e in entries do
    let isD ← try e.path.isDir catch _ => pure false
    unless isD do continue
    let d := e.path.toString
    let scratch? ← readTrimmedOpt (scratchFilePath d)
    let active ← if scratch?.isSome then recordHasActivePid d else pure false
    acc := recordClaimStep acc scratch? active
  pure acc

/-- Check whether `pidPath` inside `entryDir` (if present) names an active PID, or whether
`entryPath` is associated with an active PID from run records. -/
private def entryHasActivePid (root name : String) (activePidPaths : List String) : IO Bool :=
  entryHasActivePidWith root name activePidPaths readOpt isPidActive

/-- Inspect one directory entry under `root` into a `LungSpec.ScratchSweep.Candidate`, failing
closed on unreadable metadata via `LungSpec.ScratchSweep.readCandidateWith`. -/
def readCandidate (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry) :
    IO Candidate := do
  let name := e.fileName
  let mdOpt ← try pure (some (← e.path.symlinkMetadata)) catch _ => pure none
  readCandidateWith name (metaOfMetadata mdOpt) (entryHasActivePid root name activePidPaths)

/-- List entries directly under `root` in deterministic filename order.
Returns `none` when `root` does not exist or cannot be read (fail-closed: `ScratchSweep.entries`
removes nothing on `none`). -/
def listCandidatesIO (root : String) (activePidPaths : List String) :
    IO (Option (List Candidate)) := do
  try
    let sorted := sortDirEntries (← System.FilePath.readDir root)
    let cs ← sorted.mapM (readCandidate root activePidPaths)
    pure (some cs)
  catch _ =>
    pure none

abbrev SweepResult := LungSpec.ScratchSweep.SweepResult

private def execSweepEntry (say : String → IO Unit) (acc : SweepResult) (en : Entry) :
    IO SweepResult := do
  if let some msg := en.say then say msg
  let removeOutcome? ← match en.remove with
    | some path =>
      try
        IO.FS.removeDirAll path
        pure (some (path, .ok ()))
      catch e =>
        pure (some (path, .error (toString e)))
    | none => pure none
  pure (stepSweepResult acc en.say removeOutcome?)

/-- Execute `LungSpec.ScratchSweep.entries` over the host profile `prof` and run records under
`home`, emitting log lines via `say` and removing only the selected paths. -/
def sweepWith (prof : Json) (home : String) (say : String → IO Unit)
    (clock : IO Nat := nowSeconds) : IO SweepResult := do
  let root := tmpOfProfile prof
  let grace := scratchGraceOfProfile prof
  let (claimed, candidates) ← withSweepRoot root grace fun r => do
    let (cl, activePidPaths) ← readRunClaims home
    let cs ← listCandidatesIO r activePidPaths
    pure (cl, cs)
  let now ← clock
  (entries root grace now claimed candidates).foldlM (execSweepEntry say) {}

end Lung.ScratchSweepPort
