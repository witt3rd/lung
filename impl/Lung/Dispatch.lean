import VbmDispatcher
import VbmDispatcher.Model
import LungSpec.DispatchRunRead
/-! # The dispatcher's interpreter: the two machines driven through ports

`VbmDispatcher.Tick` and `VbmDispatcher.Run` are pure machines: events in, actions out. This module binds their `LungSpec.DispatchRunRead` monadic drivers (`performTickM`, `driveTickM`, `runTickM`, `performRunM`, `driveRunM`, `superviseRunM`) to `IO` ports (`TickPorts`, `RunPorts`).

Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.Dispatch
open VbmDispatcher

/-- The tick's ports: each answers one action with the event that answers it. -/
abbrev TickPorts := LungSpec.DispatchRunRead.TickPortsM IO

abbrev performTick : TickPorts → TickAction → IO (Option TickEvent) :=
  LungSpec.DispatchRunRead.performTickM

private def refuseTick : IO TickPhase :=
  throw (IO.userError "the tick asked for more than one action at once")

/-- Drive one tick to its end. The machine asks for at most one action at a time. -/
abbrev driveTick (cfg : TickConfig) (p : TickPorts) (s : TickPhase) (acts : List TickAction) : IO TickPhase :=
  LungSpec.DispatchRunRead.driveTickM refuseTick cfg p s acts

def runTick (cfg : TickConfig) (p : TickPorts) : IO TickPhase :=
  LungSpec.DispatchRunRead.runTickM refuseTick cfg p

/-- The run's ports. -/
abbrev RunPorts := LungSpec.DispatchRunRead.RunPortsM IO

abbrev performRun : RunPorts → RunAction → IO RunEvent :=
  LungSpec.DispatchRunRead.performRunM

private def refuseRun : IO RunPhase :=
  throw (IO.userError "the run asked for more than one action at once")

/-- Drive one run until it is closed. -/
abbrev driveRun (p : RunPorts) (s : RunPhase) (acts : List RunAction) : IO RunPhase :=
  LungSpec.DispatchRunRead.driveRunM refuseRun p s acts

def superviseRun (p : RunPorts) : IO RunPhase :=
  LungSpec.DispatchRunRead.superviseRunM refuseRun p

end Lung.Dispatch
