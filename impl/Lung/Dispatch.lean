import VbmDispatcher
import VbmDispatcher.Model
import LungSpec.DispatchRunRead
/-! # The dispatcher's interpreter: the two machines driven through ports

`VbmDispatcher.Tick` and `VbmDispatcher.Run` are pure machines: events in, actions out. This module binds their `LungSpec.DispatchRunRead` `IO` drivers (`performTickM`, `ioDriveTick`, `ioRunTick`, `performRunM`, `ioDriveRun`, `ioSuperviseRun`) via thin `abbrev`s.

Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.Dispatch
open VbmDispatcher

/-- The tick's ports: each answers one action with the event that answers it. -/
abbrev TickPorts := LungSpec.DispatchRunRead.TickPortsM IO

abbrev performTick : TickPorts → TickAction → IO (Option TickEvent) :=
  LungSpec.DispatchRunRead.performTickM

/-- Drive one tick to its end. The machine asks for at most one action at a time. -/
abbrev driveTick : TickConfig → TickPorts → TickPhase → List TickAction → IO TickPhase :=
  LungSpec.DispatchRunRead.ioDriveTick

abbrev runTick : TickConfig → TickPorts → IO TickPhase :=
  LungSpec.DispatchRunRead.ioRunTick

/-- The run's ports. -/
abbrev RunPorts := LungSpec.DispatchRunRead.RunPortsM IO

abbrev performRun : RunPorts → RunAction → IO RunEvent :=
  LungSpec.DispatchRunRead.performRunM

/-- Drive one run until it is closed. -/
abbrev driveRun : RunPorts → RunPhase → List RunAction → IO RunPhase :=
  LungSpec.DispatchRunRead.ioDriveRun

abbrev superviseRun : RunPorts → IO RunPhase :=
  LungSpec.DispatchRunRead.ioSuperviseRun

end Lung.Dispatch
