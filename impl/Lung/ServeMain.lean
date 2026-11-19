import Lean.Data.Json
import Std.Time
import LungSpec.Reattach
import LungSpec.DispatchRunWorld
import LungSpec.PoolRowsRead
import LungSpec.ServePlan
import LungSpec.ServeRead
import LungSpec.ServeWatch
import LungSpec.DispatchTickPlan
import LungSpec.DispatchHostRead
import Lung.DispatchTick
import Lung.DispatchRunCli
import LungSpec.WorkRun
import LungSpec.ServeRun
import LungSpec.ServeTick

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
    let pid := toString (← IO.Process.getPID)
    let o ← IO.Process.output { cmd := "sh", args := #["-c", LungSpec.ServeWatch.report, "sh", pid] }
    try IO.FS.writeFile s!"{home}/hang.{pid}.txt" (o.stdout ++ o.stderr) catch _ => pure ()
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

/-- Stop an orphan's worker: TERM its process group, wait the grace the supervisor gives (`LungSpec.DispatchRunWorld.graceLook`), then KILL it if it is still there (as `Lung.DispatchRun.stopSession`). The signals are the supervisor's (`LungSpec.ServeRun.stopTerm`, `stopKill`). -/
def stopWorker (dir : String) : IO Unit := do
  let pidText ← readOpt (LungSpec.ServeRun.workerPidPath dir)
  if let some args := LungSpec.ServeRun.stopTerm pidText then
    discard <| IO.Process.output { cmd := "kill", args }
  let gone : IO Bool := do
    match LungSpec.ServeRun.stopPid pidText with
    | none => pure true
    | some p => pure (LungSpec.ServeRun.goneOf (← readOpt (LungSpec.ServeRun.procStatPath p)))
  let mut waited := 0
  while (LungSpec.DispatchRunWorld.graceLook LungSpec.ServeRun.stopGraceMs waited).isSome do
    if ← gone then break
    IO.sleep LungSpec.ServeRun.stopPollMs.toUInt32
    waited := LungSpec.DispatchRunWorld.graceNext waited LungSpec.ServeRun.stopPollMs
  unless ← gone do
    if let some args := LungSpec.ServeRun.stopKill pidText then
      discard <| IO.Process.output { cmd := "kill", args }

/-- The run records of this host whose worker is dead: reaped by `lung-work reap` (keep the evidence, destroy what was made). `LungSpec.Reattach.step` decides each: a live worker whose lease the queue does not show as this host's is an orphan and is stopped, then reaped like a dead one. The queue is read once, and only when a live worker names a lease (`needsHeld`). The number that are not dead (`LungSpec.DispatchHostRead.liveCount` of `Reattach.countAs`) is the `running` the claim's reserve counts: the one reader of run records, not a second. -/
def reattach (conn : Lung.PoolQueue.Conn) (queue home me profilePath : String) : IO Nat := do
  let dir := LungSpec.ServeRun.runsDir home
  unless ← System.FilePath.pathExists dir do return 0
  let mut verdicts : List LungSpec.Reattach.Verdict := []
  let mut held : Option (Option (List LungSpec.Reattach.Lease)) := none
  for e in (← System.FilePath.readDir dir) do
    unless ← e.path.isDir do continue
    let id := e.fileName
    let r := LungSpec.ServeRun.recordOf (← readOpt (LungSpec.ServeRun.pidPath e.path.toString)) (← readOpt (LungSpec.ServeRun.startPath e.path.toString)) (← ageOf e.path.toString)
    let proc ← match r.pid with
      | some p => readOpt (LungSpec.ServeRun.procStatPath p)
      | none => pure none
    let stat := proc.bind LungSpec.Reattach.statOf
    let lease := (← readOpt (LungSpec.ServeRun.claimedPath e.path.toString)).bind LungSpec.ServeTick.parseJson |>.bind LungSpec.ServeRun.leaseOfJson
    let mut snap : Option (List LungSpec.Reattach.Lease) := none
    if LungSpec.Reattach.needsHeld r stat lease then
      if held.isNone then held := some (← heldLeases conn queue me)
      snap := held.getD none
    let d := LungSpec.Reattach.step snap lease r stat
    verdicts := verdicts ++ [LungSpec.Reattach.countAs d]
    let a := LungSpec.ServeRun.decisionAction id profilePath r.pid d
    let (said, call) := LungSpec.ServeTick.stepsOf a
    if let some msg := said then say me msg
    if (LungSpec.ServeTick.afterStopOf a).isSome then stopWorker e.path.toString
    let call := call <|> LungSpec.ServeTick.afterStopOf a
    -- the same keep-and-destroy as the end of a run, by the worker's own binary: `serve` does not carry the interpreter
    if let some c := call then
      discard <| IO.Process.output { cmd := c.cmd, args := c.args.toArray, env := c.env.toArray.map (fun (k, v) => (k, some v)) }
  pure (LungSpec.DispatchHostRead.liveCount verdicts)

/-- This process's own start time (field 22 of its stat), the record the next tick compares against. -/
def selfStart : IO String := do
  pure (LungSpec.ServeRun.startText (← readOpt "/proc/self/stat"))

/-- Serve one tick. -/
def serve (conn : Lung.PoolQueue.Conn) (paths : Lung.DispatchHost.Paths) (profilePath queue : String) (lease beat : Nat) : IO UInt32 := do
  let home ← homeEnv
  let profText ← (try IO.FS.readFile profilePath catch _ => pure "")
  let some prof := LungSpec.ServeTick.parseJson profText | IO.eprintln (LungSpec.ServeRun.profileNotJson profilePath); pure 2
  let me := LungSpec.ServeRun.meOf prof
  let done ← IO.mkRef false
  let _ ← IO.asTask (prio := .dedicated) (watchdog home me (LungSpec.ServeWatch.deadline ((← IO.getEnv "LUNG_TICK_DEADLINE_S").bind natOf)) done)
  let running ← reattach conn queue home me profilePath
  match LungSpec.DispatchTickPlan.profileOfText profText with
  | .error why => IO.eprintln (LungSpec.ServeRun.profileRefusedLine why); pure 2
  | .ok profile =>
    let r ← Lung.DispatchTick.tick { profile, conn, queue, lease, paths := { paths with running }, clock := nowSeconds }
    done.set true
    let x := LungSpec.DispatchTickPlan.settle profile.id r.ended r.claimed r.enq
    if let some e := x.err then IO.eprintln e
    let some line := x.out | pure 0
    let some j := LungSpec.ServeTick.parseJson line | IO.eprintln (LungSpec.ServeRun.claimNotJson line); pure 2
    let plan ← match LungSpec.ServeRead.claimOf me j with
      | .ok p => pure p
      | .error r => do IO.eprintln (LungSpec.ServeRun.refusalLine r); return 2
    let id := plan.id
    say me (LungSpec.ServeRun.claimedLine id plan.msg plan.gen lease)
    let runDir := LungSpec.ServeRun.recordDir home id
    let here ← System.FilePath.pathExists runDir
    if let some l := LungSpec.ServeTick.alreadySay id here then
      say me l; return 0
    IO.FS.createDirAll runDir
    for (name, text) in LungSpec.ServeRun.recordFiles (← IO.Process.getPID).toNat (← selfStart) plan.project line do
      IO.FS.writeFile s!"{runDir}/{name}" text
    let cwd ← IO.currentDir
    let keepRoot ← IO.getEnv "LUNG_KEEP_RUN"
    let facts := LungSpec.ServeRun.factsOf home keepRoot cwd.toString lease beat (← nowSeconds) prof
    IO.FS.createDirAll (LungSpec.ServePlan.keepDir facts ++ "/" ++ id)
    -- the worker's scratch lives under the profile's `tmp` (the spec puts it in its environment): the directory must exist, as `pool/loop`'s `mkdir -p` made it
    if let some d := facts.tmp then IO.FS.createDirAll d
    let specFile := LungSpec.ServeRun.specFileOf home id
    IO.FS.writeFile specFile ((LungSpec.ServePlan.runSpec plan facts).compress ++ "\n")
    let code ← Lung.DispatchRunCli.main conn [specFile]
    say me (LungSpec.ServeRun.endedLine id code)
    pure 0

def usage : IO UInt32 := do IO.eprintln LungSpec.ServeRun.usageText; pure 2

/-- The real command: the connection from the host profile and the environment (`LungSpec.QueueConn`), the host's readings from `$LUNG_HOME` and the process's own cgroup (as `lung-dispatch tick`). -/
def main (args : List String) : IO UInt32 := do
  let some (profilePath, queue, l, b) := LungSpec.ServeRun.parseArgs args | usage
  let conn ← match ← Lung.PoolQueue.connFromProfile profilePath with
    | .ok c => pure c
    | .error why => do IO.eprintln s!"dispatch: {why}"; return 2
  let home ← homeEnv
  let paths : Lung.DispatchHost.Paths :=
    { cgroupSlice := ← Lung.DispatchTick.sliceOf "/proc/self/cgroup", offSwitch := s!"{home}/pool.off", diskDir := home, now := 0 }
  serve conn paths profilePath queue l b

end Lung.ServeMain
