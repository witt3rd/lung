import Lung.Clock
import Lung.InboxPort
import Lung.Jnl
import Lung.Judge
import LungSpec.Heartbeat
import LungSpec.HeartbeatProgress
import LungSpec.Instances
import LungSpec.InstancesRead
/-! # The instance index (rung-fleet props 5.3, 7.1; decision 0007 addendum A.1)

Every run records where it lives (its journal, its inbox, its role) under `$LUNG_HOME/instances/`. The index lists them with the lock read from the OS
(**running** while a writer holds it, **stopped** after; a stopped or crashed instance stays listed, with its journal) and the liveness state from the heartbeat (below).
`stop` writes a stop request into the instance's inbox (the machine takes it as a cancel, recorded with its reason); `watch` reads a journal
without the lock (an observer never writes). Handler, with a recorded suite (`lung-check`): orchestration and `InstanceHooks` bundle live in `LungSpec.InstancesRead`;
this module binds OS filesystem, lock, clock, task, and inbox ports. -/
namespace Lung.Instances
open LungSpec.Instances LungSpec.InstancesRead

/-- Set when the process is leaving, by any road: the sidecar then ends (a dedicated thread would otherwise keep a failed process alive, beating). -/
initialize leaving : IO.Ref Bool ← IO.mkRef false

private def hooks : InstanceHooks IO (Task (Except IO.Error Unit)) :=
  mkInstanceHooks
    IO.getEnv System.FilePath.pathExists Lung.Inbox.sortedEntries IO.FS.readFile
    IO.FS.createDirAll IO.FS.realPath IO.monoMsNow IO.FS.writeFile IO.FS.rename
    IO.monoNanosNow Lung.Clock.nowMs Lung.Judge.config Lung.Judge.send
    IO.println Lung.Inbox.send Jnl.writerLive
    IO.mkRef ST.Ref.get ST.Ref.set ST.Ref.modifyGet
    leaving.get leaving.set IO.sleep (IO.asTask (prio := .dedicated)) IO.wait
    IO.userError

def home : IO System.FilePath :=
  homeH hooks

/-- Is the owner's off switch set right now (`LungSpec.Off.isOff`: the file `queue.off` beside the index, in `$LUNG_HOME`)? Read at every model call and every member spawn. -/
def offActive : IO Bool :=
  offActiveH hooks

/-- Every readable entry of the index (no liveness): binds FS ports to `LungSpec.InstancesRead.entriesH`. -/
def entries (dir : System.FilePath) : IO (Array Instance) :=
  entriesH hooks dir

/-- Record an instance (the same journal path keeps one entry; a journal never takes another's: `LungSpec.InstancesRead.registerH`). -/
def register (dir : System.FilePath) (role journal inbox : String) : IO Instance :=
  registerH hooks dir role journal inbox

/-- All instances with their state (running or stopped); binds `entries` and `live` to `LungSpec.InstancesRead.listH`. -/
def list (dir : System.FilePath) (live : String → IO Bool := Jnl.writerLive) : IO (Array (Instance × Bool)) :=
  listH hooks dir live

/-! ## The heartbeat (decision 0010; the decisions are `LungSpec.Heartbeat` and `LungSpec.HeartbeatProgress`, this is only I/O)

A sidecar thread rewrites `<journal>.beat` every period, so a long model call in the agent loop cannot silence it. `ls` reads the beat and the lock,
and `LungSpec.HeartbeatProgress.state` decides using `deadAfter` for liveness and `AgentProgress`'s typed progress verdict for `.stalled`. -/
open LungSpec.Heartbeat

def bounds : IO LungSpec.HeartbeatProgress.Bounds :=
  boundsH hooks

/-- Ask `AgentProgress` for the progress verdict of a running member with open work, failing closed to `.wait`. -/
def progressVerdict (i : Instance) (live : Bool) (beat : Option Beat) (now : Nat) : IO LungSpec.ProcProgress.Verdict :=
  progressVerdictH hooks i live beat now

/-- The beat a journal's writer last wrote; none when absent or unreadable. -/
def readBeat (journal : String) : IO (Option Beat) :=
  readBeatH hooks journal

/-- Start the sidecar for a journal this process holds; returns what to call on a clean exit (stop the thread, write the final `ended` beat).
A process that dies never calls it, which is what makes `ended` mean something. -/
def startBeat (jr : Jnl.Journal) (journal : String) : IO (IO Unit) :=
  startBeatH hooks jr.count jr.head journal

/-- `ls`: one row per member, the spec's state for each, exit 1 if any alarms (dead, stalled or unknown, and not retired). -/
def lsRows (dir : System.FilePath) : IO UInt32 :=
  lsRowsH hooks dir

/-- The owner retires a member: the only way a member with no clean end stops alarming. -/
def retire (dir : System.FilePath) (id : String) : IO Bool :=
  retireH hooks dir id

/-- Ask an instance to stop: an inbox item stamped as the owner's stop (`LungSpec.Provenance.stopStamp`), carrying the reason. Refused for an instance that is not running. -/
def stop (dir : System.FilePath) (id reason : String) (live : String → IO Bool := Jnl.writerLive) : IO (Except String Unit) :=
  stopH hooks dir id reason live

/-- `stop-all`: the owner's stop to every unretired running member whose journal is below `dir` (`LungSpec.Off.stopTargets` names them; each gets the plain `stop`'s owner-stamped
envelope). Returns the ids asked. -/
def stopAll (dir : System.FilePath) (below : String) (live : String → IO Bool := Jnl.writerLive) : IO (List String) :=
  stopAllH hooks dir below live

end Lung.Instances
