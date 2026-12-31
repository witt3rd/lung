import VbmOrchestrator
import LungSpec.OrchestrateDrive
/-! # The orchestrator's interpreter (decision 0040)

The loop that connects the pure machine (`vbm-orchestrator`: `step`) to ports (`LungSpec.OrchestrateDrive`). It performs each action through the port that action asks and makes the port's typed answer the next
event; it decides NOTHING: whether to repair, to review, to push or to stop is the machine's, proved in its repository. Before every call it asks the world whether anything has
intervened (the lease lost, the deadline passed): that event takes the place of the answer, and the call it pre-empted is never made.

The ports are `LungSpec.OrchestrateDrive.PortsM IO` so that the same loop runs against scripted ports (the conformance suite `Lung.OrchestrateCheck`, over the machine's own vectors) and, later, against
the real workspace, agent, lander, reviewers and judge. Nothing here reads text: every answer is a typed event. `lung-orchestrate` (`Lung.OrchestrateMain`) runs it; `lung-agent` does not. -/
namespace Lung.Orchestrate
open VbmOrchestrator VbmWork

/-- What the machine asks of the world, one function per action. Each returns the event that answers it. -/
abbrev Ports := LungSpec.OrchestrateDrive.PortsM IO

/-- Perform one action through its port. `none` for the report: nothing answers it, the run is over. -/
abbrev perform : Ports → Config → State → Action → IO (Option Event) :=
  LungSpec.OrchestrateDrive.performM

/-- Ask the world for its event only when the specification says to (`needsWorld`); otherwise there is none. -/
abbrev pollIf : Bool → IO (Option Event) → IO (Option Event) :=
  LungSpec.OrchestrateDrive.pollIfM

/-- Drive the machine to its end, delegating orchestration to `LungSpec.OrchestrateDrive.driveWithM`. -/
abbrev drive : Config → Ports → State → List Action → IO State :=
  LungSpec.OrchestrateDrive.driveWithM IO.monoMsNow

/-- A whole run: from the machine's start, delegating to `LungSpec.OrchestrateDrive.runWithM`. -/
abbrev run : Config → Ports → IO State :=
  LungSpec.OrchestrateDrive.runWithM IO.monoMsNow

end Lung.Orchestrate
