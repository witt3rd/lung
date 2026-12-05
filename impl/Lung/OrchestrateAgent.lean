import VbmOrchestrator
import LungSpec.AgentEnd
import LungSpec.OrchestrateAgentRead
import Lung.OrchestrateEnd
import Lung.OrchestrateCommit
/-! # The orchestrator's agent port: run the agent, read its typed end, commit what it did

The machine asks for a round of the worker (`runAgent round mode`) and wants one answer: the run's typed outcome, the commit of its change (only for a done-type end), and what THIS round cost in picodollars.
This port launches the agent (the host's launcher prefix, then the agent binary, with the arguments of the mode: a first run takes the prompt, a resume CONTINUES the same session with the whole feedback
read from a file), writes everything it printed to `agent.out` in the evidence directory AS IT ARRIVES (stdout and stderr merged, raw bytes, nothing cut), then reads the run's end from the journal
(`Lung.OrchestrateEnd.readEnd`: the spec's readers), asks the spec what to do (`LungSpec.AgentEnd.planOf`), commits the change when that says so (`Lung.OrchestrateCommit.commitWork`) and reports what
`LungSpec.AgentEnd.afterCommit` says. The cost of the round is the journal's spend now minus what it was after the previous round (a resume continues one journal), a lower bound where a reply went
unpriced. Nothing here decides: every decision is a spec function; this module starts a process and passes typed values between ports. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateAgent
open VbmOrchestrator

/-- Everything the port needs, as data (the host profile and the workspace supply it). -/
structure Spec where
  /-- The launcher prefix (for instance a secrets wrapper), before the agent binary; empty for none. -/
  launch : Array String := #[]
  bin : String
  /-- The directory the agent process starts in. -/
  cwd : String
  /-- Added to the inherited environment: the agent's journal, workspace and jail settings. `none` removes a variable. -/
  env : Array (String × Option String) := #[]
  /-- The worktree whose change is committed after a done-type end. -/
  workdir : String
  journal : String
  /-- The evidence directory: `agent.out` and the feedback files are written here. -/
  scratch : String
  prompt : String
  /-- Rounds are one session: the run's typed end is the LAST ROUND END of the journal. -/
  session : Bool := true
  excludesFile : Option String := none
  taskId : String
  subject : String
  agentRun : Option String := none

/-- The agent's arguments (`LungSpec.OrchestrateAgentRead.argsOf`): a first run takes the prompt; a resume continues THIS journal with the failure read whole from a file. -/
def argsOf (sp : Spec) (feedbackFile : Option String) : Array String :=
  LungSpec.OrchestrateAgentRead.argsOf sp.prompt sp.journal feedbackFile

/-- Copy a stream to a file as it arrives, bytes as they are. One byte per read: `IO.FS.Handle.read n` is `fread`, which waits for `n` bytes or the end of the stream, so any larger
buffer shows nothing until the agent exits (found on the first long run: an empty `agent.out` after sixteen minutes). The file is flushed at every newline, so a line is in it as soon as it is printed. -/
def pump (src : IO.FS.Stream) (dst : IO.FS.Handle) : IO Unit :=
  LungSpec.OrchestrateAgentRead.pumpM (src.read 1) dst.write dst.flush

/-- Run the agent and return its exit code. Stderr is merged into stdout by the shell that starts it, so the file is in the order the agent wrote. -/
def runProcess (sp : Spec) (args : Array String) (outFile : String) : IO UInt32 :=
  LungSpec.OrchestrateAgentRead.runProcessM (Child := IO.Process.Child)
    IO.Process.spawn
    (fun child => IO.FS.Stream.ofHandle child.stdout)
    (fun p => IO.FS.Handle.mk p .append)
    pump
    (fun child => child.wait)
    sp.launch sp.bin sp.cwd sp.env args outFile

/-- One round of the worker, as the machine's event. `prev` holds the journal's spend after the previous round. -/
def runPort (sp : Spec) (prev : IO.Ref Nat) (round : Nat) (mode : AgentMode) : IO Event :=
  LungSpec.OrchestrateAgentRead.runAgentPortM
    (fun dir => IO.FS.createDirAll dir)
    (fun p text => IO.FS.writeFile p text)
    (runProcess sp)
    (fun j s kh => Lung.OrchestrateEnd.readEnd j s kh)
    prev.get
    prev.set
    (Lung.OrchestrateCommit.commitWork sp.workdir sp.excludesFile sp.taskId sp.subject sp.agentRun)
    sp.journal sp.scratch sp.prompt sp.session round mode

end Lung.OrchestrateAgent
