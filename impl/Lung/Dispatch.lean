import VbmDispatcher
import VbmDispatcher.Model
import LungSpec.DispatchRunRead
/-! # The dispatcher's interpreter: the two machines driven through ports

`VbmDispatcher.Tick` and `VbmDispatcher.Run` are pure machines: events in, actions out. This module performs the actions through ports and feeds the answers back, and decides nothing: every decision is `Tick.step` or `Run.step`.

* **The tick** has no world events of its own: every event answers a question it asked (the host's readings, the queue, the claim). `driveTick` performs each action and steps on its answer; `endTick` hands the result to the caller, who starts a run for `started`.
* **The run** has world events that arrive unasked: the beat period elapsing, the worker's report or exit, the deadline. `driveRun` asks the world (`poll`: has anything arrived?) before every call, so an arrived event pre-empts the call
  the machine had asked for (a refused renewal's `stopWorker` is not made when the worker has already gone); with nothing to do it waits for the world (`wait`) until the run is closed.

Not wired into `lung-agent`. Decision 0042. -/
namespace Lung.Dispatch
open VbmDispatcher

/-- The tick's ports: each answers one action with the event that answers it. -/
structure TickPorts where
  readHost : IO TickEvent
  readQueue : IO TickEvent
  claim : Pool.ItemId → IO TickEvent
  /-- The tick's end, with its result: the caller starts a run for `started`. Nothing answers it. -/
  endTick : TickResult → IO Unit

def performTick (p : TickPorts) : TickAction → IO (Option TickEvent)
  | .readHost => some <$> p.readHost
  | .readQueue => some <$> p.readQueue
  | .claim id => some <$> p.claim id
  | .endTick r => do p.endTick r; pure none

/-- Drive one tick to its end. The machine asks for at most one action at a time. -/
partial def driveTick (cfg : TickConfig) (p : TickPorts) (s : TickPhase) (acts : List TickAction) : IO TickPhase := do
  match acts with
  | [] => pure s
  | a :: rest =>
    unless rest.isEmpty do throw (IO.userError "the tick asked for more than one action at once")
    match ← performTick p a with
    | none => pure s
    | some e => let r := Tick.step cfg s e; driveTick cfg p r.1 r.2

def runTick (cfg : TickConfig) (p : TickPorts) : IO TickPhase := driveTick cfg p Tick.start.1 Tick.start.2

/-- The run's ports. -/
structure RunPorts where
  renew : IO RunEvent
  stopWorker : IO RunEvent
  finish : Report → IO RunEvent
  cleanup : IO RunEvent
  /-- Has the world raised an event (a beat, the worker's report or exit, the deadline)? Never blocks. -/
  poll : IO (Option RunEvent)
  /-- The next world event, waiting for it; `none` when there will be none (the supervisor was told to stop). -/
  wait : IO (Option RunEvent)

def performRun (p : RunPorts) : RunAction → IO RunEvent
  | .renew => p.renew
  | .stopWorker => p.stopWorker
  | .finish r => p.finish r
  | .cleanup => p.cleanup

/-- Drive one run until it is closed. -/
partial def driveRun (p : RunPorts) (s : RunPhase) (acts : List RunAction) : IO RunPhase := do
  match acts with
  | [] =>
    if s == .closed then pure s
    else
      match ← p.wait with
      | none => pure s
      | some e => let r := Run.step s e; driveRun p r.1 r.2
  | a :: rest =>
    unless rest.isEmpty do throw (IO.userError "the run asked for more than one action at once")
    match ← p.poll with
    | some e => let r := LungSpec.DispatchRunRead.afterWorld s acts e; driveRun p r.1 r.2   -- the world intervened: the pending call is not made, unless the machine ignores the event (`afterWorld`)
    | none => let e ← performRun p a; let r := Run.step s e; driveRun p r.1 r.2

def superviseRun (p : RunPorts) : IO RunPhase := driveRun p Run.start.1 Run.start.2

end Lung.Dispatch
