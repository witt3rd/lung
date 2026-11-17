import Lean.Data.Json
import Std.Time
import LungSpec.Reattach
import LungSpec.ServePlan
import LungSpec.ServeRead
import LungSpec.ServeWatch
import LungSpec.DispatchTickPlan
import Lung.DispatchTick
import Lung.DispatchRunCli
import LungSpec.WorkRun

/-! # `lung-dispatch serve`: one tick of a pool host, end to end (decision 0043 slice 5)

What `pool/claim --run` did for a supervised host, as a program: reap the run records whose worker is dead (`LungSpec.Reattach`), tick (the guard, the choice and the claim BY ID:
`Lung.DispatchTick`, the machine of vbm-dispatcher), and when this host won an item, make its run record, compose the supervised run's spec (`LungSpec.ServePlan`) and supervise the
run (`Lung.DispatchRunCli`, whose worker is `lung-work run`). It decides nothing: every decision is a landed spec; this reads files, calls the tick and the supervisor, and writes files.

`lung-serve PROFILE.json QUEUE LEASE_S BEAT_S`. Exit 0 when the tick ended (an item run to its end, nothing to claim, or the store away: the loop ticks again in 20 s). -/
namespace Lung.ServeMain
open Lean

def say (me msg : String) : IO Unit := do
  let o ← IO.Process.output { cmd := "date", args := #["-u", "+%FT%TZ"] }
  IO.eprintln s!"{o.stdout.trimAscii.toString} {me}: {msg}"

def readOpt (p : String) : IO (Option String) := do
  try pure (some (← IO.FS.readFile p)) catch _ => pure none

def readLine (p : String) : IO String := do pure ((← readOpt p).getD "").trimAscii.toString

def natOf (s : String) : Option Nat := s.trimAscii.toString.toNat?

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
    pure ((← nowSeconds) - md.modified.sec.toNat)
  catch _ => pure 0

/-- The run records of this host whose worker is dead: reaped by `lung-work reap` (keep the evidence, destroy what was made). `LungSpec.Reattach.verdict` decides each. -/
def reattach (home me profilePath : String) : IO Unit := do
  let dir := s!"{home}/runs"
  unless ← System.FilePath.pathExists dir do return
  for e in (← System.FilePath.readDir dir) do
    unless ← e.path.isDir do continue
    let id := e.fileName
    let pid := (← readOpt s!"{e.path}/pid").bind natOf
    let start := (← readOpt s!"{e.path}/start").bind natOf
    let proc ← match pid with
      | some p => do pure ((← readOpt s!"/proc/{p}/stat").bind LungSpec.Reattach.statOf)
      | none => pure none
    let age ← ageOf e.path.toString
    match LungSpec.Reattach.verdict { pid, start, ageSeconds := age } proc with
    | .skip => pure ()
    | .leave => say me s!"re-attach: {id} is running here (pid {pid.getD 0}), left alone"
    | .reap =>
      say me s!"re-attach: the worker of {id} is dead: destroying its worktree (its lease lapses on its own)"
      -- the same keep-and-destroy as the end of a run, by the worker's own binary: `serve` does not carry the interpreter
      discard <| IO.Process.output { cmd := "lung-work", args := #["reap", id], env := #[("LUNG_HOST_PROFILE", some profilePath)] }

/-- This process's own start time (field 22 of its stat), the record the next tick compares against. -/
def selfStart : IO String := do
  let some t ← readOpt "/proc/self/stat" | pure ""
  pure (match LungSpec.Reattach.statOf t with | some p => toString p.start | none => "")

/-- Serve one tick. -/
def serve (conn : Lung.PoolQueue.Conn) (paths : Lung.DispatchHost.Paths) (profilePath queue : String) (lease beat : Nat) : IO UInt32 := do
  let home := (← IO.getEnv "LUNG_HOME").getD s!"{(← IO.getEnv "HOME").getD ""}/.lung"
  let profText ← (try IO.FS.readFile profilePath catch _ => pure "")
  let some prof := (Json.parse profText).toOption | IO.eprintln s!"dispatch: {profilePath} is not JSON"; pure 2
  let me := ((prof.getObjVal? "id").toOption.bind (·.getStr?.toOption)).getD "?"
  let done ← IO.mkRef false
  let _ ← IO.asTask (prio := .dedicated) (watchdog home me (LungSpec.ServeWatch.deadline ((← IO.getEnv "LUNG_TICK_DEADLINE_S").bind natOf)) done)
  reattach home me profilePath
  match LungSpec.DispatchTickPlan.profileOfText profText with
  | .error why => IO.eprintln s!"dispatch: {why}"; pure 2
  | .ok profile =>
    let r ← Lung.DispatchTick.tick { profile, conn, queue, lease, paths, clock := nowSeconds }
    done.set true
    let x := LungSpec.DispatchTickPlan.settle profile.id r.ended r.claimed r.enq
    if let some e := x.err then IO.eprintln e
    let some line := x.out | pure 0
    let some j := (Json.parse line).toOption | IO.eprintln s!"dispatch: the claim is not JSON: {line}"; pure 2
    let plan ← match LungSpec.ServeRead.claimOf me j with
      | .ok p => pure p
      | .error r => do IO.eprintln s!"dispatch: {r.text}"; return 2
    let { id, msg, gen, project, .. } := plan
    say me s!"claimed {id} (message {msg}, delivery {gen}, lease {lease}s)"
    let runDir := s!"{home}/runs/{id}"
    if ← System.FilePath.pathExists runDir then
      say me s!"{id} has a run record here already; its lease will lapse"; return 0
    IO.FS.createDirAll runDir
    IO.FS.writeFile s!"{runDir}/pid" s!"{← IO.Process.getPID}\n"
    IO.FS.writeFile s!"{runDir}/start" s!"{← selfStart}\n"
    IO.FS.writeFile s!"{runDir}/project" (project ++ "\n")
    IO.FS.writeFile s!"{runDir}/claimed.json" line
    let cwd ← IO.currentDir
    let keepRoot ← IO.getEnv "LUNG_KEEP_RUN"
    let facts : LungSpec.ServePlan.Facts :=
      { home, keepRoot, cwd := cwd.toString, lease, beatSeconds := beat, nowSeconds := ← nowSeconds,
        orchestrateWallSeconds := LungSpec.WorkRun.secondsOr ((prof.getObjVal? "orchestrate_wall_s").toOption.bind (·.getNat?.toOption)) 21600 }
    IO.FS.createDirAll (LungSpec.ServePlan.keepDir facts ++ "/" ++ id)
    let specFile := s!"{runDir}/run-spec.json"
    IO.FS.writeFile specFile ((LungSpec.ServePlan.runSpec plan facts).compress ++ "\n")
    let code ← Lung.DispatchRunCli.main conn [specFile]
    say me s!"SUPERVISED {id}: the run ended ({code})"
    pure 0

def usage : IO UInt32 := do IO.eprintln "usage: lung-serve PROFILE.json QUEUE LEASE_S BEAT_S"; pure 2

/-- The real command: the connection from the environment, the host's readings from `$LUNG_HOME` and the process's own cgroup (as `lung-dispatch tick`). -/
def main (args : List String) : IO UInt32 := do
  let [profilePath, queue, lease, beat] := args | usage
  let (some l, some b) := (natOf lease, natOf beat) | usage
  let some conn ← Lung.PoolQueue.connFromEnv | IO.eprintln "dispatch: no database host: set LUNG_POOL_HOST"; pure 2
  let home := (← IO.getEnv "LUNG_HOME").getD s!"{(← IO.getEnv "HOME").getD ""}/.lung"
  let paths : Lung.DispatchHost.Paths :=
    { cgroupSlice := ← Lung.DispatchTick.sliceOf "/proc/self/cgroup", offSwitch := s!"{home}/pool.off", diskDir := home, now := 0 }
  serve conn paths profilePath queue l b

end Lung.ServeMain
