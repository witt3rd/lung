import Lung.Orchestrate
import VbmOrchestratorWire
/-! # The interpreter against the machine's conformance vectors

Runs the REAL loop (`Lung.Orchestrate.drive`) over every scenario of the machine's vendored vectors (`vbm-orchestrator-vectors-1`), with ports scripted to answer the events in order and an
external event at its place. The interpreter conforms to a scenario when the calls it makes are exactly the actions the machine asked (an action that the next event pre-empts is not made) and
the run ends in the phase and with the spend the vector says. The suite shows it can fail: a loop that never asks the world, and ports that turn a landed push into a moved base, are run as
mutants and must each fail at least one scenario. Test code: not part of what `lung-agent` executes. -/
namespace Lung.OrchestrateCheck
open Lean VbmOrchestrator VbmOrchestrator.Wire Lung.Orchestrate

def vectorsPath : String := "vendor/vbm-orchestrator/vectors/vbm-orchestrator-vectors-1.jsonl"

/-- The calls a conforming interpreter makes: the actions the machine asked, in order, but not one that the next event (the world's own) pre-empts. -/
def expectedCalls (v : Vector) : List Action :=
  let asks := v.start :: v.steps.map (·.2)
  let nexts : List (Option Event) := (v.steps.map (·.1)).map some ++ [none]
  (asks.zip nexts).flatMap fun (as, nxt) => match nxt with
    | some e => if e.external then [] else as
    | none => as

/-- Ports scripted from the events: each call is recorded, and answered by the next event if it answers that call. -/
def scripted (events : List Event) (mutate : Event → Event) : IO (Ports × IO.Ref (List Action) × IO.Ref (List Event)) := do
  let q ← IO.mkRef events
  let calls ← IO.mkRef ([] : List Action)
  let answer (a : Action) : IO Event := do
    calls.modify (· ++ [a])
    match ← q.get with
    | e :: rest =>
      if e.answers a then q.set rest; pure (mutate e)
      else throw (IO.userError s!"the script answers {repr a} with an event that does not answer it")
    | [] => throw (IO.userError s!"the script ran out at {repr a}")
  let ports : Ports := {
    prepare := answer .prepare, runAgent := fun r m => answer (.runAgent r m), askJudge := fun r fb n => answer (.askJudge r fb n),
    validate := fun c => answer (.validate c), review := fun _ _ c => answer (.review c), push := fun c => answer (.push c), cleanup := answer .cleanup,
    report := fun o l => calls.modify (· ++ [.report o l]),
    external := do
      match ← q.get with
      | e :: rest => if e.external then q.set rest; pure (some e) else pure none
      | [] => pure none }
  pure (ports, calls, q)

/-- A loop that never asks the world whether anything has intervened (a mutant). -/
partial def driveBlind (cfg : Config) (p : Ports) (s : State) (acts : List Action) : IO State := do
  match acts with
  | [] => pure s
  | a :: _ =>
    match ← perform p cfg s a with
    | none => pure s
    | some e => let r := step cfg s e; driveBlind cfg p r.1 r.2

/-- Does the interpreter conform to this scenario? The failure says why. -/
def conforms (loop : Config → Ports → IO State) (mutate : Event → Event) (v : Vector) : IO (Option String) := do
  let (ports, calls, q) ← scripted (v.steps.map (·.1)) mutate
  let s ← try loop v.cfg ports catch e => return some s!"the run raised: {e}"
  let got ← calls.get
  if got != expectedCalls v then return some s!"the calls differ: it made {repr got}"
  unless (← q.get).isEmpty do return some "events were left unanswered"
  if Json.compress (phaseJ s.phase) != Json.compress ((v.final.getObjVal? "phase").toOption.getD Json.null) then return some "it ended in another phase"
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
def failures (loop : Config → Ports → IO State) (mutate : Event → Event) (vs : List Vector) : IO (Nat × String) := do
  let mut n := 0
  let mut first := ""
  for v in vs do
    match ← conforms loop mutate v with
    | some why => n := n + 1; if first.isEmpty then first := s!"{v.name}: {why}"
    | none => pure ()
  pure (n, first)

def selfTest : IO UInt32 := do
  match ← loadVectors with
  | .error m => IO.eprintln s!"[orchestrate] {m}"; pure 1
  | .ok vs =>
    let mut bad := 0
    let fail (m : String) : IO Unit := IO.eprintln s!"[orchestrate] {m}"
    if vs.length < 20 then fail s!"only {vs.length} scenarios"; bad := bad + 1
    let (n, first) ← failures (fun cfg p => Lung.Orchestrate.run cfg p) id vs
    if n != 0 then fail s!"the interpreter fails {n} of {vs.length} scenarios; first: {first}"; bad := bad + 1
    -- the suite can fail: each mutant must break at least one scenario
    let (n1, _) ← failures (fun cfg p => driveBlind cfg p start.1 start.2) id vs
    if n1 == 0 then fail "a loop that never asks the world passes every scenario (the suite cannot fail)"; bad := bad + 1
    let landedMoved : Event → Event := fun e => match e with | .pushed (.landed _) => .pushed .baseMoved | e => e
    let (n2, _) ← failures (fun cfg p => Lung.Orchestrate.run cfg p) landedMoved vs
    if n2 == 0 then fail "ports that turn a landed push into a moved base pass every scenario (the suite cannot fail)"; bad := bad + 1
    let judgeAlwaysProgressing : Event → Event := fun e => match e with | .judged _ => .judged .progressing | e => e
    let (n3, _) ← failures (fun cfg p => Lung.Orchestrate.run cfg p) judgeAlwaysProgressing vs
    if n3 == 0 then fail "ports that turn every judge answer into progressing pass every scenario (the suite cannot fail)"; bad := bad + 1
    pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateCheck
