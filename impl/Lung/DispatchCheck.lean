import Lung.Dispatch
import VbmDispatcherWire
/-! # The dispatcher's interpreter against the machines' conformance vectors

Runs the REAL loops (`Lung.Dispatch.driveTick`, `driveRun`) over every scenario of the vendored vectors (`vbm-dispatcher-vectors-1`), with ports scripted to answer the events in order and a world event at its place. The interpreter conforms to
a scenario when the calls it makes are exactly the actions the machine asked (a call that the next world event pre-empts is not made) and the run ends in the phase the vector says. The suite shows it can fail: a tick whose claims always
win, and a run loop that never asks the world, are run as mutants and must each fail at least one scenario. Test code: not part of what `lung-agent` executes. -/
namespace Lung.DispatchCheck
open Lean VbmDispatcher VbmDispatcher.Wire Lung.Dispatch

def vectorsPath : String := "vendor/vbm-dispatcher/vectors/vbm-dispatcher-vectors-1.jsonl"

/-- Tick: every action the machine asked is a call (the tick has no world events). Ports answer from the script. -/
def tickConforms (loop : TickConfig → TickPorts → IO TickPhase) (mutate : TickEvent → TickEvent) (cfg : TickConfig) (start : List TickAction)
    (steps : List (TickEvent × List TickAction)) (final : Json) : IO (Option String) := do
  let q ← IO.mkRef (steps.map (·.1))
  let calls ← IO.mkRef ([] : List TickAction)
  let answer (a : TickAction) : IO TickEvent := do
    calls.modify (· ++ [a])
    match ← q.get with
    | e :: rest => if e.answers a then q.set rest; pure (mutate e) else throw (IO.userError s!"the script answers {repr a} with an event that does not answer it")
    | [] => throw (IO.userError s!"the script ran out at {repr a}")
  let ports : TickPorts := { readHost := answer .readHost, readQueue := answer .readQueue, claim := fun id => answer (.claim id), endTick := fun r => calls.modify (· ++ [.endTick r]) }
  let s ← try loop cfg ports catch e => return some s!"the tick raised: {e}"
  let want := start ++ steps.flatMap (·.2)
  if (← calls.get) != want then return some s!"the calls differ: it made {repr (← calls.get)}"
  unless (← q.get).isEmpty do return some "events were left unanswered"
  if Json.compress (tickPhaseJ s) != Json.compress final then return some "it ended in another phase"
  pure none

/-- Run: the calls a conforming supervisor makes are the actions asked, but not one that the next WORLD event pre-empts. -/
def runExpected (start : List RunAction) (steps : List (RunEvent × List RunAction)) : List RunAction :=
  let asks := start :: steps.map (·.2)
  let nexts : List (Option RunEvent) := (steps.map (·.1)).map some ++ [none]
  (asks.zip nexts).flatMap fun (as, nxt) => match nxt with
    | some e => if e.external then [] else as
    | none => as

def runConforms (loop : RunPorts → IO RunPhase) (start : List RunAction) (steps : List (RunEvent × List RunAction)) (final : Json) : IO (Option String) := do
  let q ← IO.mkRef (steps.map (·.1))
  let calls ← IO.mkRef ([] : List RunAction)
  let answer (a : RunAction) : IO RunEvent := do
    calls.modify (· ++ [a])
    match ← q.get with
    | e :: rest => if e.answers a then q.set rest; pure e else throw (IO.userError s!"the script answers {repr a} with an event that does not answer it")
    | [] => throw (IO.userError s!"the script ran out at {repr a}")
  let poll : IO (Option RunEvent) := do
    match ← q.get with
    | e :: rest => if e.external then q.set rest; pure (some e) else pure none
    | [] => pure none
  let ports : RunPorts := { renew := answer .renew, stopWorker := answer .stopWorker, finish := fun r => answer (.finish r), cleanup := answer .cleanup, poll, wait := poll }
  let s ← try loop ports catch e => return some s!"the run raised: {e}"
  if (← calls.get) != runExpected start steps then return some s!"the calls differ: it made {repr (← calls.get)}"
  unless (← q.get).isEmpty do return some "events were left unanswered"
  if Json.compress (runPhaseJ s) != Json.compress final then return some "it ended in another phase"
  pure none

def loadVectors : IO (Except String (List Vector)) := do
  unless ← System.FilePath.pathExists vectorsPath do return .error s!"{vectorsPath} is missing"
  let mut out := []
  for l in (← IO.FS.readFile vectorsPath).splitOn "\n" do
    if l.isEmpty then continue
    match Json.parse l with
    | .error e => return .error s!"a vector line is not JSON: {e}"
    | .ok j => match vectorOf j with
      | .error e => return .error s!"a vector does not decode: {e}"
      | .ok v => out := out ++ [v]
  pure (.ok out)

/-- How many scenarios the interpreter fails, and the first failure. -/
def failures (tickLoop : TickConfig → TickPorts → IO TickPhase) (mutate : TickEvent → TickEvent) (runLoop : RunPorts → IO RunPhase) (vs : List Vector) : IO (Nat × String) := do
  let mut n := 0
  let mut first := ""
  for v in vs do
    let (name, r) ← match v with
      | .tick name cfg start steps final => do pure (name, ← tickConforms tickLoop mutate cfg start steps final)
      | .run name start steps final => do pure (name, ← runConforms runLoop start steps final)
    if let some why := r then
      n := n + 1
      if first.isEmpty then first := s!"{name}: {why}"
  pure (n, first)

/-- A run loop that never asks the world whether anything has intervened (a mutant). -/
partial def runBlind (p : RunPorts) (s : RunPhase) (acts : List RunAction) : IO RunPhase := do
  match acts with
  | [] => if s == .closed then pure s else match ← p.wait with | none => pure s | some e => let r := Run.step s e; runBlind p r.1 r.2
  | a :: _ => let e ← performRun p a; let r := Run.step s e; runBlind p r.1 r.2

def selfTest : IO UInt32 := do
  let vs ← match ← loadVectors with
    | .ok vs => pure vs
    | .error e => IO.eprintln s!"[dispatch] {e}"; return 1
  let mut bad := 0
  let (n, first) ← failures runTick id superviseRun vs
  if n != 0 then IO.eprintln s!"[dispatch] the interpreter fails {n} of {vs.length} vectors, the first: {first}"; bad := bad + 1
  if vs.length < 20 then IO.eprintln s!"[dispatch] only {vs.length} vectors"; bad := bad + 1
  -- the suite can fail: a tick whose claims always win, and a run loop that never asks the world
  let alwaysWon : TickEvent → TickEvent := fun e => match e with | .claimLost => .claimWon 1 1 | e => e
  if (← failures runTick alwaysWon superviseRun vs).1 == 0 then IO.eprintln "[dispatch] a tick whose claims always win passes (the suite cannot fail)"; bad := bad + 1
  if (← failures runTick id (fun p => runBlind p Run.start.1 Run.start.2) vs).1 == 0 then IO.eprintln "[dispatch] a run loop that never asks the world passes (the suite cannot fail)"; bad := bad + 1
  -- the world's ignored event does not cancel a pending stop. The deadline fires ONCE; a beat the machine ignores while the worker is being stopped must not drop the stop (measured on loaded pool hosts: a 0.5 s deadline, a 6 s worker that ran to its end, no signal ever sent)
  let polls ← IO.mkRef [RunEvent.deadline, .beat]
  let waits ← IO.mkRef [RunEvent.beat]
  let stops ← IO.mkRef 0
  let pop (r : IO.Ref (List RunEvent)) : IO (Option RunEvent) := do
    match ← r.get with
    | [] => pure none
    | e :: t => r.set t; pure (some e)
  let scripted : RunPorts := { renew := pure .renewed, stopWorker := do stops.modify (· + 1); pure .workerStopped, finish := fun _ => pure .finished, cleanup := pure .cleaned, poll := pop polls, wait := pop waits }
  let ph ← superviseRun scripted
  if (← stops.get) != 1 || ph != .closed then IO.eprintln s!"[dispatch] a beat ignored while stopping dropped the pending stop (stops asked: {← stops.get})"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.DispatchCheck
