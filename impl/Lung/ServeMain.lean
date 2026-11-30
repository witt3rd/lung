import Lean.Data.Json
import Std.Time
import LungSpec.Reattach
import LungSpec.ServeReattach
import LungSpec.ScopeSweep
import LungSpec.DispatchRunWorld
import LungSpec.PoolRowsRead
import LungSpec.ServePlan
import LungSpec.ServeRead
import LungSpec.ServeWatch
import LungSpec.TickEvent
import LungSpec.DispatchTickPlan
import LungSpec.DispatchHostRead
import Lung.DispatchTick
import Lung.DispatchRunCli
import LungSpec.WorkRun
import LungSpec.ServeRun
import LungSpec.ServeTick
import LungSpec.TelemetryLifecycle
import LungSpec.JsonBridge
import Lung.TelemetrySpool
import Lung.HostProfileDb

/-! # `lung-dispatch serve`: one tick of a pool host, end to end (decision 0043 slice 5)

What `pool/claim --run` did for a supervised host, as a program: reap the run records whose worker is dead (`LungSpec.Reattach`), tick (the guard, the choice and the claim BY ID:
`Lung.DispatchTick`, the machine of vbm-dispatcher), and when this host won an item, make its run record, compose the supervised run's spec (`LungSpec.ServePlan`) and supervise the
run (`Lung.DispatchRunCli`, whose worker is `lung-work run`). It decides nothing: every decision is a landed spec; this reads files, calls the tick and the supervisor, and writes files.

`lung-serve PROFILE.json QUEUE LEASE_S BEAT_S`. Exit 0 when the tick ended (an item run to its end, nothing to claim, or the store away: the loop ticks again in 20 s). -/
namespace Lung.ServeMain
open Lean

def say (me msg : String) : IO Unit := do
  let o ← IO.Process.output { cmd := "date", args := #["-u", "+%FT%TZ"] }
  IO.eprintln (LungSpec.ServeRun.sayLine o.stdout.trimAscii.toString me msg)

/-- This host's home, from the environment (`LungSpec.ServeRun.homeOf`). -/
def homeEnv : IO String := do pure (LungSpec.ServeRun.homeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME"))

def readOpt (p : String) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

def readLine (p : String) : IO String := do pure ((← readOpt p).getD "").trimAscii.toString

def natOf (s : String) : Option Nat := LungSpec.ServeRun.natOfText s

/-- The watchdog: a tick phase that has not ended by its deadline is a hang (one stuck for 48 minutes on roger, 2026-11-17, with no way to see why): write what the process was doing and exit, so a hung tick can never pile up. -/
def watchdog (home me : String) (seconds : Nat) (done : IO.Ref Bool) : IO Unit := do
  -- in short steps, so that the watchdog stands down within a fifth of a second of the tick's end: a process waits for its dedicated threads when it exits
  for _ in [0:LungSpec.ServeWatch.steps seconds] do
    if ← done.get then return
    IO.sleep LungSpec.ServeWatch.pollMs.toUInt32
  unless ← done.get do
    let pidNum ← IO.Process.getPID
    let pid := toString pidNum
    let o ← IO.Process.output { cmd := "sh", args := #["-c", LungSpec.ServeWatch.report, "sh", pid] }
    try IO.FS.writeFile s!"{home}/hang.{pid}.txt" (o.stdout ++ o.stderr) catch _ => pure ()
    let tMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
    IO.eprintln (LungSpec.ServeWatch.hangLine tMs me pidNum.toNat seconds)
    say me s!"the tick phase did not end in {seconds} s: killing this process (what it was doing is in {home}/hang.{pid}.txt)"
    -- not `IO.Process.exit`: the runtime waits for its reader tasks on exit, and a hung child's pipe is what those tasks are waiting on
    discard <| IO.Process.output { cmd := "kill", args := #["-KILL", pid] }

def nowSeconds : IO Nat := do pure (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

/-- A directory's age in seconds (its modification time against now). -/
def ageOf (p : String) : IO Nat := do
  try
    let md ← System.FilePath.metadata p
    pure (LungSpec.ServeRun.ageFrom (← nowSeconds) md.modified.sec.toNat)
  catch _ => pure 0

/-- The leases this host holds in the queue's snapshot (`LungSpec.ServeRun.heldOfLines`); `none` when the store cannot be reached or a row cannot be read: no evidence of anything, so no worker is stopped on it. -/
def heldLeases (conn : Lung.PoolQueue.Conn) (queue me : String) : IO (Option (List LungSpec.Reattach.Lease)) := do
  match ← Lung.PoolQueue.snapshot conn queue with
  | .error _ => pure none
  | .ok lines => pure (LungSpec.ServeRun.heldOfLines me lines)

/-- Stop an orphan's worker: TERM its process group, wait the grace the supervisor gives, then KILL it if it is still there (as `Lung.DispatchRun.stopSession`). Every decision is `LungSpec.ServeReattach.StopPlan`'s; this sends, looks and sleeps. -/
def stopWorker (dir : String) : IO Unit := do
  let plan := LungSpec.ServeReattach.stopPlanOf (← readOpt (LungSpec.ServeRun.workerPidPath dir))
  if let some args := plan.term then
    discard <| IO.Process.output { cmd := "kill", args }
  let gone : IO Bool := do
    let stat ← match plan.look with
      | some p => readOpt p
      | none => pure none
    pure (LungSpec.ServeRun.goneOf stat)
  let mut waited := 0
  repeat
    match plan.next waited (← gone) with
    | none => break
    | some w =>
      IO.sleep plan.pollMs.toUInt32
      waited := w
  if let some args := plan.hard (← gone) then
    discard <| IO.Process.output { cmd := "kill", args }

/-- Run `systemctl` with the arguments a spec gave: its exit code and output (127 and nothing when it cannot be started: a host without systemd stops nothing). -/
def systemctl (args : Array String) : IO (UInt32 × String) := do
  try
    let o ← IO.Process.output { cmd := "systemctl", args }
    pure (o.exitCode, o.stdout)
  catch _ => pure (127, "")

/-- Stop a worker's scope (every process systemd holds in it): `systemctl --user stop UNIT`; "not loaded" is success (`LungSpec.ScopeSweep.stopOk`), any other failure is said and left for the next tick. -/
def stopScope (me unit : String) : IO Unit := do
  let (code, _) ← systemctl (LungSpec.ScopeSweep.stopArgs unit)
  if let some msg := LungSpec.ScopeSweep.stopSay unit code then say me msg

/-- The run records of this host, performed as `LungSpec.ServeReattach.plan` has them: read every record's files, read the queue once when the plan wants it, then for each entry say its line, stop its worker, stop its scope, run its call (the reap by `lung-work reap`: keep the evidence, destroy what was made). The number that are not dead (`LungSpec.ServeReattach.runningOf`) is the `running` the claim's reserve counts; the scopes the records own (`claimedScopes`) are what the sweep leaves alone. -/
def reattach (conn : Lung.PoolQueue.Conn) (queue home me profilePath : String) (slice : Option String) : IO (Nat × List String × List String) := do
  let dir := LungSpec.ServeRun.runsDir home
  unless ← System.FilePath.pathExists dir do return (0, [], [])
  let mut seen : List LungSpec.ServeReattach.Facts := []
  for e in (← System.FilePath.readDir dir) do
    unless ← e.path.isDir do continue
    let d := e.path.toString
    let pidText ← readOpt (LungSpec.ServeRun.pidPath d)
    let stat ← match LungSpec.ServeReattach.procPathOf pidText with
      | some p => readOpt p
      | none => pure none
    -- the scope a record owns when its starter did not name one (`run-p<pid>-i<n>.scope`): read from the worker's own cgroup while the worker lives
    let cgroup ← match LungSpec.ServeRun.cgroupPathOf (← readOpt (LungSpec.ServeRun.workerPidPath d)) with
      | some c => readOpt c
      | none => pure none
    seen := seen ++ [LungSpec.ServeReattach.factsOf d e.fileName pidText (← readOpt (LungSpec.ServeRun.startPath d)) (← ageOf d) stat (← readOpt (LungSpec.ServeRun.claimedPath d)) (← readOpt (LungSpec.ServeRun.scopePath d)) slice cgroup]
  let held ← (LungSpec.ServeReattach.wantsHeld seen).mapM fun _ => heldLeases conn queue me
  let entries := LungSpec.ServeReattach.plan profilePath (held.getD none) seen
  for en in entries do
    if let some msg := en.say then say me msg
    if let some d := en.stop then stopWorker d
    if let some u := en.stopScope then stopScope me u
    if let some c := en.call then
      discard <| IO.Process.output { cmd := c.cmd, args := c.args.toArray, env := c.env.toArray.map (fun (k, v) => (k, some v)) }
  pure (LungSpec.ServeReattach.runningOf entries, LungSpec.ServeReattach.claimedScopes seen, LungSpec.ServeReattach.liveScopes entries)

/-- The host's build lock (decision 0069: `flock` on `$LAKE_CACHE_DIR/.build.lock`), performed as `LungSpec.ServeReattach.lockPlan` has it: find the lock file's holders in `/proc/locks` (by the file's inode), read the holder's scope from its cgroup, say `build lock held by UNIT for N seconds`, write the holder record beside the lock, and stop a holder no live run record owns (a dead worker's scope cannot keep the lock). Off when `LAKE_CACHE_DIR` is not set (no lock to look at). -/
def buildLock (me : String) (slice : Option String) (live : List String) : IO Unit := do
  let some dir ← IO.getEnv "LAKE_CACHE_DIR" | return
  let lock := LungSpec.ServeRun.lockPath dir
  unless ← System.FilePath.pathExists lock do return
  let some inode := LungSpec.ServeRun.natOfText (← IO.Process.output { cmd := "stat", args := #["-L", "-c", "%i", lock] }).stdout | return
  let pids := LungSpec.ServeRun.lockPidsOf inode ((← readOpt "/proc/locks").getD "")
  let mut cgroups : List (Option String) := []
  for pid in pids do cgroups := cgroups ++ [← readOpt s!"/proc/{pid}/cgroup"]
  let holder := LungSpec.ServeRun.lockHolderOf slice cgroups
  let recPath := LungSpec.ServeRun.lockHolderPath dir
  let prev := (← readOpt recPath).bind LungSpec.ServeRun.parseHolder
  let now ← nowSeconds
  let lp := LungSpec.ServeReattach.lockPlan holder prev now live
  if let some msg := lp.say then say me msg
  match lp.record with
  | some (u, since) => try IO.FS.writeFile recPath (LungSpec.ServeRun.holderText u since) catch _ => pure ()
  | none => try IO.FS.removeFile recPath catch _ => pure ()
  if let some u := lp.stop then stopScope me u

/-- The sweep of the pool slice, performed as `LungSpec.ScopeSweep.plan` has it: list the scopes when the profile names the slice and the grace, then stop each unit the plan names (or say why the sweep is off). `claimed` is what the run records own. -/
def sweep (me : String) (prof : Json) (claimed : List String) : IO Unit := do
  let profC := LungSpec.JsonBridge.ofLean prof
  let slice := LungSpec.ServeRun.sliceOfProfile profC
  let grace := LungSpec.ServeRun.scopeGraceOfProfile profC
  let scopes ← (LungSpec.ScopeSweep.wantsList slice grace).mapM fun _ => do
    let (code, out) ← systemctl LungSpec.ScopeSweep.listArgs
    pure (LungSpec.ScopeSweep.parseShow (LungSpec.ScopeSweep.listText code out))
  for en in LungSpec.ScopeSweep.entries slice grace (← nowSeconds) claimed scopes do
    if let some msg := en.say then say me msg
    if let some u := en.stop then stopScope me u

/-- This process's own start time (field 22 of its stat), the record the next tick compares against. -/
def selfStart : IO String := do
  pure (LungSpec.ServeRun.startText (← readOpt "/proc/self/stat"))

/-- Load the host profile for `lung-serve`: when `profilePath` is empty (or `"@db"`),
load from Postgres `lung.host_profiles` via `Lung.HostProfileDb.loadRuntimeProfileFromDb` (fail closed);
otherwise read the file at `profilePath`. -/
def loadServeProfile (profilePath : String) : IO (Except String (Json × String)) := do
  if profilePath.isEmpty || profilePath == "@db" then
    match ← Lung.HostProfileDb.loadRuntimeProfileFromDb with
    | .ok prof => pure (.ok (prof, prof.compress))
    | .error err => pure (.error s!"dispatch: {err}")
  else
    let profText ← (try IO.FS.readFile profilePath catch _ => pure "")
    match LungSpec.ServeTick.parseJson profText with
    | some prof => pure (.ok (LungSpec.JsonBridge.toLean prof, profText))
    | none => pure (.error (LungSpec.ServeRun.profileNotJson profilePath))

/-- Serve one tick. -/
def serve (conn : Lung.PoolQueue.Conn) (paths : Lung.DispatchHost.Paths) (profilePath queue : String) (lease beat : Nat) : IO UInt32 := do
  let home ← homeEnv
  let (prof, profText) ← match ← loadServeProfile profilePath with
    | .ok p => pure p
    | .error err => do IO.eprintln err; return 2
  let profC := LungSpec.JsonBridge.ofLean prof
  let me := LungSpec.ServeRun.meOf profC
  let done ← IO.mkRef false
  let _ ← IO.asTask (prio := .dedicated) (watchdog home me (LungSpec.ServeWatch.deadline ((← IO.getEnv "LUNG_TICK_DEADLINE_S").bind natOf)) done)
  let slice := LungSpec.ServeRun.sliceOfProfile profC
  let (running, claimed, live) ← reattach conn queue home me profilePath slice
  buildLock me slice live
  sweep me prof claimed
  match LungSpec.DispatchTickPlan.profileOfText profText with
  | .error why => IO.eprintln (LungSpec.ServeRun.profileRefusedLine why); pure 2
  | .ok profile =>
    let r ← Lung.DispatchTick.tick { profile, conn, queue, lease, paths := { paths with running }, clock := nowSeconds }
    done.set true
    let x := LungSpec.DispatchTickPlan.settle profile.id r.ended r.claimed r.enq r.dbNow
    if let some e := x.err then IO.eprintln e
    if let some ev := r.event then IO.eprintln ev.line
    let some line := x.out | pure 0
    let some j := LungSpec.ServeTick.parseJson line | IO.eprintln (LungSpec.ServeRun.claimNotJson line); pure 2
    let plan ← match LungSpec.ServeRead.claimOf me j with
      | .ok p => pure p
      | .error r => do IO.eprintln (LungSpec.ServeRun.refusalLine r); return 2
    let id := plan.id
    say me (LungSpec.ServeRun.claimedLine id plan.msg plan.gen lease)
    let bodyJson := (j.getObjVal? "body").toOption.getD LeanJson.Compat.Json.null
    if LungSpec.ServeRead.isStewardWakeBody bodyJson then
      let wakeFile := s!"{home}/wake-{plan.msg}-{plan.gen}.json"
      IO.FS.writeFile wakeFile (bodyJson.compress ++ "\n")
      let envArr := if profilePath.isEmpty || profilePath == "@db" then #[] else #[("LUNG_HOST_PROFILE", some profilePath)]
      let out ← IO.Process.output { cmd := "lung-steward", args := #["--wake-file", wakeFile], env := envArr }
      try IO.FS.removeFile wakeFile catch _ => pure ()
      let outcomeJson := if out.exitCode == 0 then "{\"outcome\":\"done\",\"kind\":\"steward\"}"
        else (Json.mkObj [("outcome", Json.str "blocked"), ("kind", Json.str "stewardFailed"), ("what", Json.str out.stderr.trimAscii.toString)]).compress
      discard <| Lung.PoolQueue.finish conn queue plan.msg plan.gen outcomeJson
      say me (LungSpec.ServeRun.endedLine id out.exitCode)
      return 0
    let runDir := LungSpec.ServeRun.recordDir home id
    let here ← System.FilePath.pathExists runDir
    if let some l := LungSpec.ServeTick.alreadySay id here then
      say me l; return 0
    IO.FS.createDirAll runDir
    for (name, text) in LungSpec.ServeRun.recordFiles (← IO.Process.getPID).toNat (← selfStart) plan.project line (LungSpec.ServeRun.scopeRecordOf slice id plan.msg plan.gen) do
      IO.FS.writeFile s!"{runDir}/{name}" text
    let cwd ← IO.currentDir
    let keepRoot ← IO.getEnv "LUNG_KEEP_RUN"
    let facts := LungSpec.ServeRun.factsOf home keepRoot cwd.toString lease beat (← nowSeconds) profC
    IO.FS.createDirAll (LungSpec.ServePlan.keepDir facts ++ "/" ++ id)
    -- the worker's scratch lives under the profile's `tmp` (the spec puts it in its environment): the directory must exist, as `pool/loop`'s `mkdir -p` made it
    if let some d := facts.tmp then IO.FS.createDirAll d
    let specFile := LungSpec.ServeRun.specFileOf home id
    IO.FS.writeFile specFile ((LungSpec.ServePlan.runSpec plan facts).compress ++ "\n")
    -- the run's telemetry (host profile key `telemetry`; absent = off, nothing is opened or written): the claim, then every event the supervisor takes
    let spool ← Lung.TelemetrySpool.open? (LungSpec.JsonBridge.ofLean prof) id "supervisor"
    Lung.TelemetrySpool.emit spool (LungSpec.TelemetryLifecycle.mClaimed lease)
    let code ← Lung.DispatchRunCli.main conn [specFile] (Lung.TelemetrySpool.emitRun spool)
    say me (LungSpec.ServeRun.endedLine id code)
    pure 0

def usage : IO UInt32 := do IO.eprintln LungSpec.ServeRun.usageText; pure 2

/-- The real command: the connection from the host profile (or environment DB pointer when `profilePath` is empty/`@db`), the host's readings from `$LUNG_HOME` and the process's own cgroup (as `lung-dispatch tick`). -/
def main (args : List String) : IO UInt32 := do
  let some (profilePath, queue, l, b) := LungSpec.ServeRun.parseArgs args | usage
  let conn ← match ← (if profilePath.isEmpty || profilePath == "@db" then Lung.PoolQueue.connFromEnvOnly else Lung.PoolQueue.connFromProfile profilePath) with
    | .ok c => pure c
    | .error why => do IO.eprintln s!"dispatch: {why}"; return 2
  let home ← homeEnv
  let paths : Lung.DispatchHost.Paths :=
    { cgroupSlice := ← Lung.DispatchTick.sliceOf "/proc/self/cgroup", offSwitch := s!"{home}/pool.off", diskDir := home, now := 0 }
  serve conn paths profilePath queue l b

end Lung.ServeMain
