import VbmOrchestrator
import LungSpec.OrchestrateDrive
/-! # The orchestrator's interpreter (decision 0040)

The loop that connects the pure machine (`vbm-orchestrator`: `step`) to ports. It performs each action through the port that action asks and makes the port's typed answer the next
event; it decides NOTHING: whether to repair, to review, to push or to stop is the machine's, proved in its repository. Before every call it asks the world whether anything has
intervened (the lease lost, the deadline passed): that event takes the place of the answer, and the call it pre-empted is never made.

The ports are a structure of functions so that the same loop runs against scripted ports (the conformance suite `Lung.OrchestrateCheck`, over the machine's own vectors) and, later, against
the real workspace, agent, lander, reviewers and judge. Nothing here reads text: every answer is a typed event. `lung-orchestrate` (`Lung.OrchestrateMain`) runs it; `lung-agent` does not. -/
namespace Lung.Orchestrate
open VbmOrchestrator VbmWork

/-- What the machine asks of the world, one function per action. Each returns the event that answers it. -/
structure Ports where
  prepare : IO Event
  runAgent : Nat → AgentMode → IO Event
  askJudge : Nat → Feedback → Nat → IO Event
  validate : String → IO Event
  review : String → IO Event
  push : String → IO Event
  cleanup : IO Event
  report : Outcome → Option String → IO Unit
  /-- The world's own events (the lease is lost, the deadline passes), polled before every call. -/
  external : IO (Option Event)
  /-- Told after every action: what was asked, what answered (`none`: the world intervened, or a report, which nothing answers) and how long it took. Observation only: nothing reads it back. -/
  trace : Action → Option Event → Nat → IO Unit := fun _ _ _ => pure ()

/-- Perform one action through its port. `none` for the report: nothing answers it, the run is over. -/
def perform (p : Ports) : Action → IO (Option Event)
  | .prepare => some <$> p.prepare
  | .runAgent r m => some <$> p.runAgent r m
  | .askJudge r fb n => some <$> p.askJudge r fb n
  | .validate c => some <$> p.validate c
  | .review c => some <$> p.review c
  | .push c => some <$> p.push c
  | .cleanup => some <$> p.cleanup
  | .report o l => do p.report o l; pure none

/-- Ask the world for its event only when the specification says to (`needsWorld`); otherwise there is none. -/
def pollIf (b : Bool) (m : IO (Option Event)) : IO (Option Event) := if b then m else pure none

/-- Drive the machine to its end. The ORDER of the loop is the specification's (`LungSpec.OrchestrateDrive.next`, `afterCall`: poll the world before a call, an intervening event takes the answer's place, a report ends the
run, two actions at once are refused loudly); this loop only polls the world's port, calls the action's port, observes, and feeds the answer back. -/
partial def drive (cfg : Config) (p : Ports) (s : State) (acts : List Action) : IO State := do
  let ext ← pollIf (LungSpec.OrchestrateDrive.needsWorld acts) p.external
  (LungSpec.OrchestrateDrive.next cfg s acts ext).fold pure
    (throw (IO.userError "the machine asked for more than one action at once"))
    (fun a e s' acts' => do p.trace a (some e) 0; drive cfg p s' acts')
    (fun a => do
      let t0 ← IO.monoMsNow
      let ev ← perform p a
      p.trace a ev ((← IO.monoMsNow) - t0)
      let r := LungSpec.OrchestrateDrive.afterCall cfg s ev
      drive cfg p r.1 r.2)

/-- A whole run: from the machine's start. -/
def run (cfg : Config) (p : Ports) : IO State := drive cfg p start.1 start.2

end Lung.Orchestrate
