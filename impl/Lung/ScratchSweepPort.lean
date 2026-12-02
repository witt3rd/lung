import LeanJson.Compat
import Std.Time
import LungSpec.ScratchSweep
import LungSpec.ServeRun
import LungSpec.Reattach

/-! # Lung.ScratchSweepPort: thin I/O port executing `LungSpec.ScratchSweep` over the host `tmp` root (I-19)

Thin I/O boundary over `System.FilePath`, `IO.FS`, `Std.Time.Timestamp`, and `/proc` driving
`LungSpec.ScratchSweep`:
* `readRunClaims`: scans `<home>/runs/<id>/` to collect claimed `scratch` paths from live run
  records (`scratch` file) and active PIDs (`pid` / `worker.pid` whose `/proc/<pid>/stat` is
  present and non-zombie).
* `readCandidate`: inspects one entry directly under `tmp` using `symlinkMetadata` (never
  following symlinks), checking `FileType.dir`, `FileType.symlink`, readable `modified.sec`, and
  whether any active PID's `cwd` or `environ` or run record associates with the entry.
* `listRoot`: lists `tmp` entries in deterministic filename order, failing closed (`none`) if the
  directory cannot be read.
* `sweep`: runs `LungSpec.ScratchSweep.wantsList`, `readRunClaims`, `listRoot`, and executes
  `LungSpec.ScratchSweep.entries` (say line then `IO.FS.removeDirAll`), deciding nothing of its own.

Unwired (`ServeMain.lean` does not import this module yet; wiring follows in the wiring wave per
decision 0081).
-/
namespace Lung.ScratchSweepPort

open LeanJson.Compat LungSpec.ScratchSweep

/-- Runtime clock source: current epoch seconds. -/
def nowSeconds : IO Nat := do
  pure (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

private def readOpt (p : String) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

private def readTrimmedOpt (p : String) : IO (Option String) := do
  match ← readOpt p with
  | none => pure none
  | some s =>
    let t := s.trimAscii.toString
    if t.isEmpty then pure none else pure (some t)

/-- Check whether `/proc/<pid>/stat` exists and is not a zombie (`Z`). -/
def isPidActive (pid : Nat) : IO Bool := do
  match ← readOpt (LungSpec.ServeRun.procStatPath pid) with
  | none => pure false
  | some txt =>
    match LungSpec.Reattach.statOf txt with
    | some p => pure (p.state != 'Z')
    | none => pure true

/-- Check whether any `pid` or `worker.pid` text in a run record names an active PID. -/
private def recordHasActivePid (runDir : String) : IO Bool := do
  let pidActive ← match LungSpec.ServeRun.natOfFile (← readOpt (LungSpec.ServeRun.pidPath runDir)) with
    | some pid => isPidActive pid
    | none => pure false
  if pidActive then return true
  match LungSpec.ServeRun.natOfFile (← readOpt (LungSpec.ServeRun.workerPidPath runDir)) with
  | some wpid => isPidActive wpid
  | none => pure false

/-- Scan `<home>/runs/` for claimed `scratch` paths and active-PID-associated scratch paths.
Returns `(claimedPaths, activePidScratchPaths)`. -/
def readRunClaims (home : String) : IO (List String × List String) := do
  let dir := LungSpec.ServeRun.runsDir home
  unless ← System.FilePath.pathExists dir do return ([], [])
  let entries ← try
    pure ((← System.FilePath.readDir dir).qsort (·.fileName < ·.fileName)).toList
  catch _ =>
    return ([], [])
  let mut claimed : List String := []
  let mut activePaths : List String := []
  for e in entries do
    let isD ← try e.path.isDir catch _ => pure false
    unless isD do continue
    let d := e.path.toString
    if let some scratchPath ← readTrimmedOpt s!"{d}/scratch" then
      claimed := claimed ++ [scratchPath]
      if ← recordHasActivePid d then
        activePaths := activePaths ++ [scratchPath]
  pure (claimed, activePaths)

/-- Check whether `pidPath` inside `entryDir` (if present) names an active PID, or whether
`entryPath` is associated with an active PID from run records. -/
private def entryHasActivePid (root name : String) (activePidPaths : List String) : IO Bool := do
  let full := entryPath root name
  if activePidPaths.contains full || activePidPaths.contains name then return true
  for pidFile in [s!"{full}/pid", s!"{full}/worker.pid"] do
    if let some pid := LungSpec.ServeRun.natOfFile (← readOpt pidFile) then
      if ← isPidActive pid then return true
  pure false

/-- Inspect one directory entry under `root` into a `LungSpec.ScratchSweep.Candidate`, failing
closed on unreadable metadata (`isDir := false`, `mtime := none`). -/
def readCandidate (root : String) (activePidPaths : List String) (e : IO.FS.DirEntry) :
    IO Candidate := do
  let name := e.fileName
  let path := e.path
  let mdOpt ← try pure (some (← path.symlinkMetadata)) catch _ => pure none
  let (isDir, isSymlink, mtime) := match mdOpt with
    | none => (false, false, none)
    | some md =>
      let sym := md.type == .symlink
      let dir := md.type == .dir
      let mt := if md.modified.sec >= 0 then some md.modified.sec.toNat else none
      (dir, sym, mt)
  let hasActivePid ←
    if isDir && !isSymlink then entryHasActivePid root name activePidPaths
    else pure false
  pure { name, isDir, isSymlink, hasActivePid, mtime }

/-- List entries directly under `root` in deterministic filename order.
Returns `none` when `root` does not exist or cannot be read (fail-closed: `ScratchSweep.entries`
removes nothing on `none`). -/
def listCandidatesIO (root : String) (activePidPaths : List String) :
    IO (Option (List Candidate)) := do
  try
    let raw ← System.FilePath.readDir root
    let sorted := (raw.qsort (·.fileName < ·.fileName)).toList
    let cs ← sorted.mapM (readCandidate root activePidPaths)
    pure (some cs)
  catch _ =>
    pure none

/-- Result of executing a scratch sweep. -/
structure SweepResult where
  said : List String := []
  removed : List String := []
  failed : List (String × String) := []
  deriving Repr, DecidableEq

/-- Execute `LungSpec.ScratchSweep.entries` over the host profile `prof` and run records under
`home`, emitting log lines via `say` and removing only the selected paths. -/
def sweepWith (prof : Json) (home : String) (say : String → IO Unit)
    (clock : IO Nat := nowSeconds) : IO SweepResult := do
  let root := tmpOfProfile prof
  let grace := scratchGraceOfProfile prof
  let mut claimed : List String := []
  let mut candidates : Option (List Candidate) := none
  if (wantsList root grace).isSome then
    if let some r := root then
      let (cl, activePidPaths) ← readRunClaims home
      claimed := cl
      candidates := ← listCandidatesIO r activePidPaths
  let now ← clock
  let planEntries := entries root grace now claimed candidates
  let mut said : List String := []
  let mut removed : List String := []
  let mut failed : List (String × String) := []
  for en in planEntries do
    if let some msg := en.say then
      say msg
      said := said ++ [msg]
    if let some path := en.remove then
      try
        IO.FS.removeDirAll path
        removed := removed ++ [path]
      catch e =>
        failed := failed ++ [(path, toString e)]
  pure { said, removed, failed }

end Lung.ScratchSweepPort
