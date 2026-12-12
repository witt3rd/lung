import LeanJson.Compat
import LungSpec.StewardHygieneWake
import LungSpec.ScopeSweep
import LungSpec.ScratchSweep
import LungSpec.HostRoll
import Lung.PoolQueue
import Lung.ScratchSweepPort
import Std.Time

/-! # Lung.HygienePort: thin host & repo hygiene I/O port over `LungSpec.StewardHygieneWake` (I-07, Duty 10)

Thin I/O boundary driving `LungSpec.StewardHygieneWake`:
* `listScopes`: runs `systemctl --user show '*.scope' ...` (`ScopeSweep.listArgs`) and parses via
  `ScopeSweep.parseShow ∘ ScopeSweep.listText`, failing closed (`none` or `[]`) on failure.
* `stopScope`: runs `systemctl --user stop UNIT` (`ScopeSweep.stopArgs`, `ScopeSweep.stopOk` treats
  exit 0 and exit 5 as success).
* `listScratchCandidates`: delegates to `Lung.ScratchSweepPort.listCandidatesIO`.
* `removeScratch`: safely removes a selected scratch directory (`IO.FS.removeDirAll`), never following
  symlinks and failing closed on error.
* `pruneWorktree`: removes a clean, merged, inactive git worktree via `git -C <path> rev-parse
  --path-format=absolute --git-common-dir` and `git --git-dir=<common> worktree remove <path>`.
* `pruneRepoCache`: safely removes an archived or grace-expired inactive repository cache directory
  (`IO.FS.removeDirAll`), refusing symlinks.
* `updateHostProfileTimestamp`: touches `lung.host_profiles.updated_at = now()` via parameterised
  `psql -v host_id=...` (`LungSpec.HostRoll.touchHostUpdatedSql`, never spliced).
* `runEffects`: executes `List HygieneEffect` returned by `LungSpec.StewardHygieneWake.stepHygieneWake`,
  performing zero host/repo mutations on `say`, `logDryRun`, and `askOwner`.
* `selfTest`: offline conformance suite over fake `systemctl`, `psql`, real temp scratch/cache dirs,
  and a real temp git worktree (auto-discovered by `lung-check`).

Decides nothing: every eligibility rule, grace-period check, `.shadow` vs `.live` branching, and
`floor-credential` escalation lives in `LungSpec.StewardHygieneWake`, `LungSpec.ScopeSweep`, and
`LungSpec.ScratchSweep`.
-/
namespace Lung.HygienePort

open LeanJson.Compat
open Lung.PoolQueue
open LungSpec.StewardHygieneWake

/-- Executable port callbacks for executing `HygieneEffect`s (injectable for offline tests). -/
private def dryRunSummaryJson (s : DryRunSummary) : Json :=
  Json.mkObj
    [ ("host_id", .str s.hostId)
    , ("would_stop_scopes", toJson s.wouldStopScopes)
    , ("would_remove_scratch", toJson s.wouldRemoveScratch)
    , ("would_prune_worktrees", toJson s.wouldPruneWorktrees)
    , ("would_prune_repo_caches", toJson s.wouldPruneRepoCaches) ]

structure ExecPorts where
  sayLine : String → IO Unit := IO.println
  logDryRun : DryRunSummary → IO Unit := fun s => IO.println (dryRunSummaryJson s).compress
  stopScope : String → IO (Except String Unit)
  removeScratch : String → IO (Except String Unit)
  pruneWorktree : String → IO (Except String Unit)
  pruneRepoCache : String → IO (Except String Unit)
  updateHostProfileTimestamp : String → Nat → IO (Except String Unit)
  writeAsk : LungSpec.StewardAskPersist.AskPersistRow → IO (Except String Unit) := fun _ => pure (.ok ())

/-- Current epoch seconds. -/
def nowSeconds : IO Nat :=
  Lung.ScratchSweepPort.nowSeconds

/-- List systemd user scopes via `systemctl` (`ScopeSweep.listArgs`), failing closed (`[]`) on error. -/
def listScopes (systemctlCmd : String := "systemctl") : IO (List LungSpec.ScopeSweep.Scope) := do
  try
    let o ← IO.Process.output { cmd := systemctlCmd, args := LungSpec.ScopeSweep.listArgs }
    pure (LungSpec.ScopeSweep.parseShow (LungSpec.ScopeSweep.listText o.exitCode o.stdout))
  catch _ =>
    pure []

/-- Stop an unclaimed orphan scope via `systemctl --user stop UNIT` (`ScopeSweep.stopOk`: 0 or 5 is ok). -/
def stopScopeWith (systemctlCmd : String) (unit : String) : IO (Except String Unit) := do
  try
    let o ← IO.Process.output { cmd := systemctlCmd, args := LungSpec.ScopeSweep.stopArgs unit }
    match LungSpec.ScopeSweep.stopSay unit o.exitCode with
    | none => pure (.ok ())
    | some msg => pure (.error msg)
  catch e =>
    pure (.error s!"failed to invoke {systemctlCmd} stop {unit}: {e}")

/-- Stop an unclaimed orphan scope via `systemctl`. -/
def stopScope (unit : String) : IO (Except String Unit) :=
  stopScopeWith "systemctl" unit

/-- List stale scratch candidates directly under `root` (`ScratchSweepPort.listCandidatesIO`). -/
def listScratchCandidates (root : String) (activePidPaths : List String := []) :
    IO (Option (List LungSpec.ScratchSweep.Candidate)) :=
  Lung.ScratchSweepPort.listCandidatesIO root activePidPaths

private def removeDirSafe (kind path : String) : IO (Except String Unit) := do
  try
    let md ← (System.FilePath.mk path).symlinkMetadata
    if md.type == .symlink then
      pure (.error s!"refusing to remove {kind} symlink: {path}")
    else if md.type != .dir then
      pure (.error s!"refusing to remove non-directory {kind}: {path}")
    else
      IO.FS.removeDirAll path
      pure (.ok ())
  catch e =>
    pure (.error s!"failed to remove {kind} {path}: {e}")

/-- Remove a selected stale scratch directory (refusing symlinks and non-directories). -/
def removeScratch (path : String) : IO (Except String Unit) :=
  removeDirSafe "scratch" path

/-- Prune a clean, merged, inactive git worktree via its owning repository's common git dir. -/
def pruneWorktreeWith (gitCmd : String) (path : String) : IO (Except String Unit) := do
  try
    let commonOut ← IO.Process.output
      { cmd := gitCmd, args := #["-C", path, "rev-parse", "--path-format=absolute", "--git-common-dir"] }
    if commonOut.exitCode != 0 then
      pure (.error s!"git rev-parse --git-common-dir failed for {path}: {commonOut.stderr.trimAscii.toString}")
    else
      let commonDir := commonOut.stdout.trimAscii.toString
      let rmOut ← IO.Process.output
        { cmd := gitCmd, args := #["--git-dir", commonDir, "worktree", "remove", path] }
      if rmOut.exitCode == 0 then pure (.ok ())
      else pure (.error s!"git worktree remove {path} failed ({rmOut.exitCode}): {rmOut.stderr.trimAscii.toString}")
  catch e =>
    pure (.error s!"failed to prune worktree {path}: {e}")

/-- Prune a clean, merged, inactive git worktree using `git`. -/
def pruneWorktree (path : String) : IO (Except String Unit) :=
  pruneWorktreeWith "git" path

/-- Remove an archived or grace-expired inactive repository cache directory (refusing symlinks). -/
def pruneRepoCache (path : String) : IO (Except String Unit) :=
  removeDirSafe "repo cache" path

/-- Update `lung.host_profiles.updated_at = now()` via parameterised `psql` (`-v host_id=...`). -/
def updateHostProfileTimestamp (c : Conn) (hostId : String) : IO (Except String Unit) := do
  match ← run c LungSpec.HostRoll.touchHostUpdatedSql [("host_id", hostId)] with
  | .ok _ => pure (.ok ())
  | .error e => pure (.error e.message)

/-- Default live `ExecPorts` backed by `systemctl`, `IO.FS.removeDirAll`, `git`, and `PoolQueue.Conn`. -/
def defaultPorts (c : Conn)
    (writeAsk : LungSpec.StewardAskPersist.AskPersistRow → IO (Except String Unit) := fun _ => pure (.ok ()))
    (sayLine : String → IO Unit := IO.println)
    (logDryRun : DryRunSummary → IO Unit := fun s => IO.println (dryRunSummaryJson s).compress)
    (systemctlCmd : String := "systemctl")
    (gitCmd : String := "git") : ExecPorts where
  sayLine := sayLine
  logDryRun := logDryRun
  stopScope := stopScopeWith systemctlCmd
  removeScratch := removeScratch
  pruneWorktree := pruneWorktreeWith gitCmd
  pruneRepoCache := pruneRepoCache
  updateHostProfileTimestamp := fun hostId _ => updateHostProfileTimestamp c hostId
  writeAsk := writeAsk

/-- Execute one `HygieneEffect` through `ports`. -/
def execEffect (ports : ExecPorts) : HygieneEffect → IO (Except String Unit)
  | .say line => do ports.sayLine line; pure (.ok ())
  | .logDryRun summary => do ports.logDryRun summary; pure (.ok ())
  | .stopScope unit => ports.stopScope unit
  | .removeScratch path => ports.removeScratch path
  | .pruneWorktree path => ports.pruneWorktree path
  | .pruneRepoCache path => ports.pruneRepoCache path
  | .updateHostProfileTimestamp hostId atSec => ports.updateHostProfileTimestamp hostId atSec
  | .askOwner row => ports.writeAsk row

/-- Execute a planned `List HygieneEffect` in order, collecting any per-effect errors without aborting
remaining independent cleanup steps. -/
def execEffects (ports : ExecPorts) (effs : List HygieneEffect) : IO (List String) := do
  let mut errs : List String := []
  for eff in effs do
    match ← execEffect ports eff with
    | .ok () => pure ()
    | .error e => errs := errs ++ [e]
  pure errs

/-- Plan and execute a Duty 10 `HygieneWake` via `LungSpec.StewardHygieneWake.stepHygieneWake`. -/
def runWake (ports : ExecPorts) (w : HygieneWake) (inp : HygieneInputs) :
    IO (List HygieneEffect × List String) := do
  let effs := stepHygieneWake w inp
  let errs ← execEffects ports effs
  pure (effs, errs)

private def hasSub (s sub : String) : Bool := (s.splitOn sub).length > 1

private def withTempDir {α : Type} (tag : String) (act : String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/{tag}-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try act dir finally IO.FS.removeDirAll dir

private def withFakePsql {α : Type} (out err : String) (code : Nat) (act : Conn → String → IO α) : IO α :=
  withTempDir "hygiene-psql" fun dir => do
    IO.FS.writeFile s!"{dir}/out" out
    IO.FS.writeFile s!"{dir}/err" err
    IO.FS.writeFile s!"{dir}/psql"
      s!"#!/bin/sh\nprintf '%s\\n' \"$@\" > {dir}/args\ncat > {dir}/stdin\ncat {dir}/out\ncat {dir}/err >&2\nexit {code}\n"
    let rwx : IO.AccessRight := { read := true, write := true, execution := true }
    IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
    act { psql := #[s!"{dir}/psql"] } dir

private def withFakeSystemctl {α : Type} (showOut : String) (stopCode : Nat)
    (act : String → String → IO α) : IO α :=
  withTempDir "hygiene-systemctl" fun dir => do
    let script := s!"{dir}/systemctl"
    IO.FS.writeFile s!"{dir}/show_out" showOut
    IO.FS.writeFile script
      s!"#!/bin/sh\nprintf '%s\\n' \"$@\" >> {dir}/args\nif [ \"$2\" = \"show\" ]; then\n  cat {dir}/show_out\n  exit 0\nfi\nif [ \"$2\" = \"stop\" ]; then\n  exit {stopCode}\nfi\nexit 1\n"
    let rwx : IO.AccessRight := { read := true, write := true, execution := true }
    IO.setAccessRights script { user := rwx, group := rwx, other := rwx }
    act script dir

/-- Offline conformance suite for `Lung.HygienePort` over fake `systemctl`, fake `psql`,
real scratch/cache temp directories, and a real temp git worktree. -/
def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[hygiene-port] {m}"
    badR.modify (· + 1)

  -- 1. listScopes + stopScopeWith over fake systemctl (including exit 5 idempotent stop)
  let showSample :=
    "Id=lung-orphan-1-1.scope\nSlice=p.slice\nActiveState=active\nActiveEnterTimestamp=@100\n\n" ++
    "Id=lung-claimed-1-1.scope\nSlice=p.slice\nActiveState=active\nActiveEnterTimestamp=@100\n"
  withFakeSystemctl showSample 5 fun sc d => do
    let scopes ← listScopes sc
    unless scopes.length == 2 do
      note s!"expected 2 parsed scopes, got {repr scopes}"
    match ← stopScopeWith sc "lung-orphan-1-1.scope" with
    | .ok () =>
      let args ← IO.FS.readFile s!"{d}/args"
      unless hasSub args "stop" && hasSub args "lung-orphan-1-1.scope" do
        note s!"stopScopeWith missing expected args: {args}"
    | .error e => note s!"stopScopeWith exit 5 should succeed, got error: {e}"

  -- 2. updateHostProfileTimestamp uses parameterised -v host_id and fails closed on psql error
  withFakePsql "" "" 0 fun c d => do
    match ← updateHostProfileTimestamp c "host-a" with
    | .ok () =>
      let sql ← IO.FS.readFile s!"{d}/stdin"
      let args ← IO.FS.readFile s!"{d}/args"
      unless hasSub sql "update lung.host_profiles set updated_at = now()" && hasSub args "host_id=host-a" do
        note s!"unexpected host_profiles SQL/args: sql={sql} args={args}"
    | .error e => note s!"updateHostProfileTimestamp unexpected error: {e}"

  withFakePsql "" "db down" 2 fun c _ => do
    match ← updateHostProfileTimestamp c "host-a" with
    | .error msg =>
      unless hasSub msg "db down" do
        note s!"expected db down error, got: {msg}"
    | .ok () => note "expected updateHostProfileTimestamp to fail closed on exit 2"

  -- 3. Shadow dry-run mode leaves scratch/worktree/cache untouched and invokes no mutations
  withTempDir "hygiene-shadow" fun dir => do
    let scratchDir := s!"{dir}/lung-run.stale"
    let cacheDir := s!"{dir}/cache-arch"
    IO.FS.createDirAll scratchDir
    IO.FS.createDirAll cacheDir
    let dryR ← IO.mkRef ([] : List DryRunSummary)
    let mutCountR ← IO.mkRef (0 : Nat)
    let ports : ExecPorts :=
      { sayLine := fun _ => pure ()
        logDryRun := fun s => dryR.modify (· ++ [s])
        stopScope := fun _ => do mutCountR.modify (· + 1); pure (.ok ())
        removeScratch := fun _ => do mutCountR.modify (· + 1); pure (.ok ())
        pruneWorktree := fun _ => do mutCountR.modify (· + 1); pure (.ok ())
        pruneRepoCache := fun _ => do mutCountR.modify (· + 1); pure (.ok ())
        updateHostProfileTimestamp := fun _ _ => do mutCountR.modify (· + 1); pure (.ok ()) }
    let w : HygieneWake :=
      { steward := "steward:proj", projectId := "proj", hostId := "host-a"
        wakeId := "w-shad", trigger := .scheduledSlot 3600 1, atSec := 1000 }
    let askCtx : LungSpec.StewardAskPersist.AskContext :=
      { tenantId := "11111111-1111-4111-8111-111111111111"
        projectId := "22222222-2222-4222-8222-222222222222"
        stewardIdentityId := "33333333-3333-4333-8333-333333333333"
        wakeId := "w-shad" }
    let inp : HygieneInputs :=
      { mode := .shadow, askCtx, existingAsks := []
        scopeSlice := some "p.slice", orphanScopeGraceS := some 60
        claimedScopes := ["lung-claimed-1-1.scope"]
        listedScopes := some
          [ { unit := "lung-orphan-1-1.scope", slice := "p.slice", active := true, since := some 100 }
          , { unit := "lung-claimed-1-1.scope", slice := "p.slice", active := true, since := some 100 } ]
        scratchRoot := some dir, scratchGraceS := some 60
        claimedScratch := []
        scratchCandidates := some [{ name := "lung-run.stale", isDir := true, isSymlink := false, hasActivePid := false, mtime := some 100 }]
        worktrees := [{ path := s!"{dir}/wt-merged", branch := "agent/done", mergedIntoMain := true, hasUncommittedChanges := false, hasActiveWorker := false, safePath := true }]
        repoCaches := [{ repoId := "r-arch", path := cacheDir, archived := true, hasActiveWorker := false, lastUsedSec := none, safePath := true }]
        repoCacheGraceS := some 60 }
    let (_, errs) ← runWake ports w inp
    unless errs.isEmpty do note s!"shadow runWake returned errors: {repr errs}"
    unless (← mutCountR.get) == 0 do note s!"shadow mode invoked {← mutCountR.get} mutations"
    unless (← dryR.get).length == 1 do note s!"shadow mode expected 1 dry-run summary"
    unless (← System.FilePath.pathExists scratchDir) && (← System.FilePath.pathExists cacheDir) do
      note "shadow mode deleted directories on disk"

  -- 4. Live mode: stops orphan scope, removes stale scratch, prunes real git worktree, removes archived cache, touches host_profiles
  withTempDir "hygiene-live" fun dir => do
    let repoDir := s!"{dir}/main-repo"
    let wtDir := s!"{dir}/wt-clean"
    let scratchStale := s!"{dir}/lung-run.stale"
    let scratchClaimed := s!"{dir}/lung-run.claimed"
    let cacheArch := s!"{dir}/cache-arch"
    let cacheActive := s!"{dir}/cache-active"
    IO.FS.createDirAll scratchStale
    IO.FS.createDirAll scratchClaimed
    IO.FS.createDirAll cacheArch
    IO.FS.createDirAll cacheActive
    let runGit (args : Array String) : IO Unit := do
      let o ← IO.Process.output { cmd := "git", args }
      if o.exitCode != 0 then note s!"setup git {args.toList} failed: {o.stderr}"
    runGit #["init", "-q", repoDir]
    runGit #["-C", repoDir, "config", "user.email", "test@example.com"]
    runGit #["-C", repoDir, "config", "user.name", "Test"]
    IO.FS.writeFile s!"{repoDir}/README" "init\n"
    runGit #["-C", repoDir, "add", "README"]
    runGit #["-C", repoDir, "commit", "-q", "-m", "init"]
    runGit #["-C", repoDir, "worktree", "add", "-q", "-b", "agent/done", wtDir]

    withFakeSystemctl showSample 0 fun sc _ =>
      withFakePsql "" "" 0 fun c psqlDir => do
        let scopes ← listScopes sc
        let ports := defaultPorts c (sayLine := fun _ => pure ()) (systemctlCmd := sc)
        let w : HygieneWake :=
          { steward := "steward:proj", projectId := "proj", hostId := "host-a"
            wakeId := "w-live", trigger := .scheduledSlot 3600 2, atSec := 1000 }
        let askCtx : LungSpec.StewardAskPersist.AskContext :=
          { tenantId := "11111111-1111-4111-8111-111111111111"
            projectId := "22222222-2222-4222-8222-222222222222"
            stewardIdentityId := "33333333-3333-4333-8333-333333333333"
            wakeId := "w-live" }
        let inp : HygieneInputs :=
          { mode := .live, askCtx, existingAsks := []
            scopeSlice := some "p.slice", orphanScopeGraceS := some 60
            claimedScopes := ["lung-claimed-1-1.scope"]
            listedScopes := some scopes
            scratchRoot := some dir, scratchGraceS := some 60
            claimedScratch := [scratchClaimed]
            scratchCandidates := some
              [ { name := "lung-run.stale", isDir := true, isSymlink := false, hasActivePid := false, mtime := some 100 }
              , { name := "lung-run.claimed", isDir := true, isSymlink := false, hasActivePid := false, mtime := some 100 } ]
            worktrees :=
              [{ path := wtDir, branch := "agent/done", mergedIntoMain := true
                 hasUncommittedChanges := false, hasActiveWorker := false, safePath := true }]
            repoCaches :=
              [ { repoId := "r-arch", path := cacheArch, archived := true, hasActiveWorker := false, lastUsedSec := none, safePath := true }
              , { repoId := "r-busy", path := cacheActive, archived := true, hasActiveWorker := true, lastUsedSec := none, safePath := true } ]
            repoCacheGraceS := some 60 }
        let (_, errs) ← runWake ports w inp
        unless errs.isEmpty do note s!"live runWake returned errors: {repr errs}"
        if ← System.FilePath.pathExists scratchStale then note "stale scratch was not removed"
        unless ← System.FilePath.pathExists scratchClaimed do note "claimed scratch was removed"
        if ← System.FilePath.pathExists wtDir then note "clean merged worktree was not pruned"
        if ← System.FilePath.pathExists cacheArch then note "archived repo cache was not removed"
        unless ← System.FilePath.pathExists cacheActive do note "active-worker repo cache was removed"
        let psqlArgs ← IO.FS.readFile s!"{psqlDir}/args"
        unless hasSub psqlArgs "host_id=host-a" do
          note s!"live runWake did not touch host_profiles.updated_at: {psqlArgs}"

  -- 5. Credential floor escalation persists askOwner and performs zero mutations
  let asksR ← IO.mkRef ([] : List LungSpec.StewardAskPersist.AskPersistRow)
  let credMutR ← IO.mkRef (0 : Nat)
  let credPorts : ExecPorts :=
    { sayLine := fun _ => pure ()
      logDryRun := fun _ => pure ()
      stopScope := fun _ => do credMutR.modify (· + 1); pure (.ok ())
      removeScratch := fun _ => do credMutR.modify (· + 1); pure (.ok ())
      pruneWorktree := fun _ => do credMutR.modify (· + 1); pure (.ok ())
      pruneRepoCache := fun _ => do credMutR.modify (· + 1); pure (.ok ())
      updateHostProfileTimestamp := fun _ _ => do credMutR.modify (· + 1); pure (.ok ())
      writeAsk := fun row => do asksR.modify (· ++ [row]); pure (.ok ()) }
  let wCred : HygieneWake :=
    { steward := "steward:proj", projectId := "proj", hostId := "host-a"
      wakeId := "w-cred", trigger := .retiredRepo "repo-1", atSec := 1000 }
  let credCtx : LungSpec.StewardAskPersist.AskContext :=
    { tenantId := "11111111-1111-4111-8111-111111111111"
      projectId := "22222222-2222-4222-8222-222222222222"
      stewardIdentityId := "33333333-3333-4333-8333-333333333333"
      wakeId := "w-cred" }
  let credInp : HygieneInputs :=
    { mode := .live, askCtx := credCtx, existingAsks := []
      scopeSlice := none, orphanScopeGraceS := none, claimedScopes := [], listedScopes := none
      scratchRoot := none, scratchGraceS := none, claimedScratch := [], scratchCandidates := none
      worktrees := [], repoCaches := [], repoCacheGraceS := none, includesCredentialAction := true }
  let (_, credErrs) ← runWake credPorts wCred credInp
  unless credErrs.isEmpty do note s!"credential runWake returned errors: {repr credErrs}"
  unless (← credMutR.get) == 0 do note "credential floor triggered mutations"
  let asks ← asksR.get
  unless asks.length == 1 && asks.head?.map (·.reasonCode) == some "floor_credential" do
    note s!"expected 1 floor_credential ask, got {repr asks}"

  -- 6. Wake JSON roundtrip & duplicate floor_credential ask deduplication
  unless decodeWake? (encodeWake wCred) == some wCred && isHygieneWake (encodeWake wCred) do
    note "HygieneWake encodeWake/decodeWake? roundtrip failed"
  let credTkey := credentialThreadKey credCtx.projectId wCred.hostId wCred.wakeId
  let credDupInp : HygieneInputs :=
    { credInp with existingAsks := [{ askId := "existing-cred-1", threadKey := credTkey, status := .open }] }
  let asksDupR ← IO.mkRef ([] : List LungSpec.StewardAskPersist.AskPersistRow)
  let credDupPorts := { credPorts with writeAsk := fun row => do asksDupR.modify (· ++ [row]); pure (.ok ()) }
  let (dupEffs, dupErrs) ← runWake credDupPorts wCred credDupInp
  unless dupEffs.isEmpty && dupErrs.isEmpty && (← asksDupR.get).isEmpty do
    note s!"expected deduplicated empty credential effects/asks, got effs={repr dupEffs} errs={repr dupErrs}"

  -- 7. Symlink safety: removeScratch and pruneRepoCache refuse symlinks without deleting target
  withTempDir "hygiene-symlink" fun dir => do
    let targetDir := s!"{dir}/real-target"
    let scratchLink := s!"{dir}/scratch-link"
    let cacheLink := s!"{dir}/cache-link"
    IO.FS.createDirAll targetDir
    let mkLink (target linkPath : String) : IO Unit := do
      let o ← IO.Process.output { cmd := "sh", args := #["-c", "ln -s \"$1\" \"$2\"", "sh", target, linkPath] }
      if o.exitCode != 0 then note s!"ln -s failed: {o.stderr}"
    mkLink targetDir scratchLink
    mkLink targetDir cacheLink
    match ← removeScratch scratchLink with
    | .error msg => unless hasSub msg "symlink" do note s!"expected symlink error for scratch, got: {msg}"
    | .ok () => note "removeScratch should refuse symlinks"
    match ← pruneRepoCache cacheLink with
    | .error msg => unless hasSub msg "symlink" do note s!"expected symlink error for repo cache, got: {msg}"
    | .ok () => note "pruneRepoCache should refuse symlinks"
    unless ← System.FilePath.pathExists targetDir do
      note "symlink refusal deleted target directory"

  let bad ← badR.get
  IO.println s!"hygiene-port: {if bad == 0 then "ok" else s!"{bad} FAILED"}"
  pure (if bad == 0 then 0 else 1)

end Lung.HygienePort
