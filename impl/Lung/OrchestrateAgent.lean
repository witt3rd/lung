import VbmOrchestrator
import LungSpec.AgentEnd
import LungSpec.OrchestrateAgentRead
import Lung.OrchestrateEnd
import Lung.OrchestrateCommit
/-! # The orchestrator's agent port: run the agent, read its typed end, commit what it did

Thin `abbrev`s over `LungSpec.OrchestrateAgentRead` (`DirectAgentSpec`, `ioPump`, `ioRunProcess`, `ioRunAgentPort`).
The machine asks for a round of the worker (`runPort round mode`) and wants one answer: the run's typed outcome, the commit of its change (only for a done-type end), and what THIS round cost in picodollars.
This port launches the agent (the host's launcher prefix, then the agent binary, with the arguments of the mode: a first run takes the prompt, a resume CONTINUES the same session with the whole feedback
read from a file), writes everything it printed to `agent.out` in the evidence directory AS IT ARRIVES (stdout and stderr merged, raw bytes, nothing cut), then reads the run's end from the journal
(`LungSpec.AgentEnd.ioReadEnd`), asks the spec what to do (`LungSpec.AgentEnd.planOf`), commits the change when that says so (`Lung.OrchestrateCommit.commitWork`) and reports what
`LungSpec.AgentEnd.afterCommit` says. The cost of the round is the journal's spend now minus what it was after the previous round (a resume continues one journal), a lower bound where a reply went
unpriced. Nothing here decides: every decision is a spec function; this module binds `Lung.OrchestrateCommit.commitWork` to `LungSpec.OrchestrateAgentRead.ioRunAgentPort`. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateAgent
open VbmOrchestrator

/-- Everything the port needs, as data (the host profile and the workspace supply it). -/
abbrev Spec := LungSpec.OrchestrateAgentRead.DirectAgentSpec

/-- The agent's arguments (`LungSpec.OrchestrateAgentRead.argsOf`): a first run takes the prompt; a resume continues THIS journal with the failure read whole from a file. -/
abbrev argsOf (sp : Spec) (feedbackFile : Option String) : Array String :=
  LungSpec.OrchestrateAgentRead.argsOf sp.prompt sp.journal feedbackFile

/-- Copy a stream to a file as it arrives, bytes as they are. One byte per read: `IO.FS.Handle.read n` is `fread`, which waits for `n` bytes or the end of the stream, so any larger
buffer shows nothing until the agent exits (found on the first long run: an empty `agent.out` after sixteen minutes). The file is flushed at every newline, so a line is in it as soon as it is printed. -/
abbrev pump : IO.FS.Stream → IO.FS.Handle → IO Unit :=
  LungSpec.OrchestrateAgentRead.ioPump

/-- Run the agent and return its exit code. Stderr is merged into stdout by the shell that starts it, so the file is in the order the agent wrote. -/
abbrev runProcess : Spec → Array String → String → IO UInt32 :=
  LungSpec.OrchestrateAgentRead.ioRunProcess

/-- One round of the worker, as the machine's event. `prev` holds the journal's spend after the previous round. -/
abbrev runPort : Spec → IO.Ref Nat → Nat → AgentMode → IO Event :=
  LungSpec.OrchestrateAgentRead.ioRunAgentPort Lung.OrchestrateCommit.commitWork

end Lung.OrchestrateAgent
