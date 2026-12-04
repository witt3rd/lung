import LeanJson.Compat
import Std.Time
import Lung.Jnl
import Lung.InboxPort
import Lung.Judge
import LungSpec.AgentProgress
import LungSpec.Heartbeat
import LungSpec.HeartbeatProgress
import LungSpec.Instances
import LungSpec.InstancesRead
import LungSpec.JudgeSteps
import LungSpec.RoleGuard
import LungSpec.Off
import LungSpec.Provenance
/-! # The instance index (rung-fleet props 5.3, 7.1; decision 0007 addendum A.1)

Every run records where it lives (its journal, its inbox, its role) under `$LUNG_HOME/instances/`. The index lists them with the lock read from the OS
(**running** while a writer holds it, **stopped** after; a stopped or crashed instance stays listed, with its journal) and the liveness state from the heartbeat (below).
`stop` writes a stop request into the instance's inbox (the machine takes it as a cancel, recorded with its reason); `watch` reads a journal
without the lock (an observer never writes). Handler, with a recorded suite (`lung-check`): orchestration of `entries`, `register`, `list`, `lsRows`, `retire`, `stop`, and `stopAll` lives in `LungSpec.InstancesRead`; this module binds OS filesystem, lock, clock, and inbox ports. -/
namespace Lung.Instances
open LeanJson.Compat LungSpec.Instances LungSpec.InstancesRead

def home : IO System.FilePath := do
  pure (System.FilePath.mk (LungSpec.RoleGuard.lungHomeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")) / "instances")

/-- Is the owner's off switch set right now (`LungSpec.Off.isOff`: the file `queue.off` beside the index, in `$LUNG_HOME`)? Read at every model call and every member spawn. -/
def offActive : IO Bool := do
  let home := LungSpec.RoleGuard.lungHomeOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME")
  pure (LungSpec.Off.isOff (← (System.FilePath.mk home / "queue.off").pathExists))

/-- Every readable entry of the index (no liveness): binds FS ports to `LungSpec.InstancesRead.entriesM`. -/
def entries (dir : System.FilePath) : IO (Array Instance) :=
  entriesM (fun p => p.pathExists)
    (fun d => do return (← Lung.Inbox.sortedEntries d).toList.map (·.fileName))
    IO.FS.readFile dir

/-- Record an instance (the same journal path keeps one entry; a journal never takes another's: `LungSpec.InstancesRead.registerM`). -/
def register (dir : System.FilePath) (role journal inbox : String) : IO Instance :=
  registerM IO.FS.createDirAll
    (fun p => try IO.FS.realPath p catch _ => pure ".")
    entries IO.monoMsNow IO.FS.writeFile
    (fun msg => throw (IO.userError msg))
    dir role journal inbox

/-- All instances with their state (running or stopped); binds `entries` and `live` to `LungSpec.InstancesRead.listM`. -/
def list (dir : System.FilePath) (live : String → IO Bool := Jnl.writerLive) : IO (Array (Instance × Bool)) :=
  listM entries live dir

/-! ## The heartbeat (decision 0010; the decisions are `LungSpec.Heartbeat` and `LungSpec.HeartbeatProgress`, this is only I/O)

A sidecar thread rewrites `<journal>.beat` every period, so a long model call in the agent loop cannot silence it. `ls` reads the beat and the lock,
and `LungSpec.HeartbeatProgress.state` decides using `deadAfter` for liveness and `AgentProgress`'s typed progress verdict for `.stalled`. -/
open LungSpec.Heartbeat

def wallMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
def envMs (k : String) (d : Nat) : IO Nat := do pure (LungSpec.RoleGuard.parseNat (← IO.getEnv k) d)
def bounds : IO LungSpec.HeartbeatProgress.Bounds := do pure { deadAfter := ← envMs "LUNG_DEAD_MS" 30000 }

/-- Ask `AgentProgress` for the progress verdict of a running member with open work, failing closed to `.wait`. -/
def progressVerdict (i : Instance) (live : Bool) (beat : Option Beat) (now : Nat) : IO LungSpec.ProcProgress.Verdict := do
  match beat with
  | none => pure .wait
  | some x =>
    if !live || !x.openWork then
      pure .wait
    else
      let cfg ← Lung.Judge.config
      let obs : LungSpec.AgentProgress.Obs := {
        elapsedMs := now - i.started
        journalLastMs := some x.progressAt
        beatMs := some x.time
        alive := some live
      }
      let st := LungSpec.AgentProgress.stateOf obs []
      let reply ← match cfg.deadline.bind fun b => LungSpec.JudgeSteps.callOf b cfg.model cfg.key st LungSpec.AgentProgress.questions with
        | none => pure none
        | some (b', body) => Lung.Judge.send cfg.url cfg.key b' body
      let js := LungSpec.JudgeSteps.judgmentsOfReply reply LungSpec.AgentProgress.questions
      pure (LungSpec.HeartbeatProgress.verdictOf LungSpec.Judge.Thresholds.default js)

/-- The beat a journal's writer last wrote; none when absent or unreadable. -/
def readBeat (journal : String) : IO (Option Beat) := do
  try pure (Beat.parse (← IO.FS.readFile (journal ++ ".beat"))) catch _ => pure none

/-- Set when the process is leaving, by any road: the sidecar then ends (a dedicated thread would otherwise keep a failed process alive, beating). -/
initialize leaving : IO.Ref Bool ← IO.mkRef false

/-- Start the sidecar for a journal this process holds; returns what to call on a clean exit (stop the thread, write the final `ended` beat).
A process that dies never calls it, which is what makes `ended` mean something. -/
def startBeat (jr : Jnl.Journal) (journal : String) : IO (IO Unit) := do
  let period ← envMs "LUNG_BEAT_MS" 10000
  let seq ← IO.mkRef 0
  let prog ← IO.mkRef ((← jr.count), (← wallMs))
  let emit (ended : Bool) : IO Unit := do
    let (c, t) ← prog.get
    let x := mkBeat (← seq.modifyGet fun q => (q, q + 1)) (← wallMs) (← jr.count) c t ended (← jr.head)
    prog.set (x.count, x.progressAt)
    IO.FS.writeFile (journal ++ ".beat.tmp") (x.render ++ "\n")
    IO.FS.rename (journal ++ ".beat.tmp") (journal ++ ".beat")
  emit false
  let task ← IO.asTask (prio := .dedicated) do
    let mut waited := 0
    while !(← leaving.get) do
      IO.sleep 100
      waited := waited + 100
      if waited ≥ period then
        waited := 0
        try emit false catch _ => pure ()      -- a beat that cannot be written goes stale: that is the truth
  pure do leaving.set true; let _ ← IO.wait task; emit true

/-- `ls`: one row per member, the spec's state for each, exit 1 if any alarms (dead, stalled or unknown, and not retired). -/
def lsRows (dir : System.FilePath) : IO UInt32 :=
  lsRowsM wallMs (fun d => list d) readBeat (fun p => p.pathExists) bounds progressVerdict IO.println dir

/-- The owner retires a member: the only way a member with no clean end stops alarming. -/
def retire (dir : System.FilePath) (id : String) : IO Bool :=
  retireM (fun d => list d) IO.FS.writeFile dir id

/-- Ask an instance to stop: an inbox item stamped as the owner's stop (`LungSpec.Provenance.stopStamp`), carrying the reason. Refused for an instance that is not running. -/
def stop (dir : System.FilePath) (id reason : String) (live : String → IO Bool := Jnl.writerLive) : IO (Except String Unit) :=
  stopM (fun d l => list d l) IO.monoNanosNow (fun ib itemId text => (InboxPort.dirBackend ib).send itemId text) dir id reason live

/-- `stop-all`: the owner's stop to every unretired running member whose journal is below `dir` (`LungSpec.Off.stopTargets` names them; each gets the plain `stop`'s owner-stamped
envelope). Returns the ids asked. -/
def stopAll (dir : System.FilePath) (below : String) (live : String → IO Bool := Jnl.writerLive) : IO (List String) :=
  stopAllM (fun d l => list d l) (fun p => try IO.FS.realPath p catch _ => pure (System.FilePath.mk p)) (fun p => p.pathExists) (fun d i r l => stop d i r l) dir below live

end Lung.Instances
