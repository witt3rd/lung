import Lean.Data.Json
import VbmOrchestratorWire
import Lung.Orchestrate
import Lung.OrchestrateLander
import Lung.OrchestrateTaskAgent
import Lung.OrchestrateJudge
import Lung.Jnl
import LungSpec.CallNumbers
/-! # `lung-orchestrate`: one claimed task, driven by the orchestrator's machine

The composition root of the orchestrated worker. It reads ONE typed JSON run spec (the claim writes it), builds the ports (the adopted worktree, the agent as `scripts/task`, the lander's two steps, no
reviewers), drives the machine to its end through `Lung.Orchestrate.drive`, writes a typed trace of every action and event beside the run's evidence, and prints the one report as a JSON line on stdout:
`{"outcome": ..., "landed": sha|null, "spent": picodollars}`. It decides nothing: every decision is the machine's (`vbm-orchestrator`) or a spec function.

TEMPORARY(until: the dispatcher's workspace port makes the worktree): `prepare` adopts the worktree the claim made and `cleanup` leaves it to the claim's own teardown.
The judge is `Lung.OrchestrateJudge.ask`: after a failed round it asks the decision model whether the repairs are converging (`LungSpec.OrchJudge`), and only a confident `progressing` goes on; the money fuse and the deadline stay the hard stops. -/
namespace Lung.OrchestrateMain
open Lean VbmOrchestrator Lung.Orchestrate

structure RunSpec where
  cfg : Config
  /-- Wall-clock deadline, ms since the Unix epoch; none: no deadline. -/
  deadlineMs : Option Nat
  agent : Lung.OrchestrateTaskAgent.Spec
  /-- The lander's command, before `--validate COMMIT` / `--push SHA` (for instance `mise exec -- .land/land-direct`); run in the worktree. -/
  lander : Array String

def envOf (j : Json) : Except String (Array (String × Option String)) := do
  let o ← j.getObj?
  o.toList.toArray.mapM fun (k, v) => match v with
    | .str s => pure (k, some s)
    | .null => pure (k, none)
    | _ => throw s!"the environment variable {k} is neither a string nor null"

def getBool (j : Json) (k : String) : Except String Bool := do (← j.getObjVal? k).getBool?

def RunSpec.ofJson (j : Json) : Except String RunSpec := do
  let a ← j.getObjVal? "agent"
  let cmd ← (← a.getObjVal? "command").getArr?
  let command ← cmd.mapM fun x => x.getStr?
  let lander ← (← (← j.getObjVal? "lander").getArr?).mapM fun x => x.getStr?
  let reviewers ← (← (← j.getObjVal? "reviewers").getArr?).toList.mapM fun x => x.getStr?
  let deadlineMs ← match j.getObjVal? "deadlineMs" with
    | .ok .null | .error _ => pure none
    | .ok v => pure (some (← v.getNat?))
  pure { cfg := { fuse := ← VbmOrchestrator.Wire.getNat j "fuse", reviewers }, deadlineMs, lander
         agent := { command, cwd := ← VbmOrchestrator.Wire.getStr a "cwd", env := ← envOf (← a.getObjVal? "env"), workdir := ← VbmOrchestrator.Wire.getStr j "workdir",
                    journal := ← VbmOrchestrator.Wire.getStr j "journal", scratch := ← VbmOrchestrator.Wire.getStr j "scratch",
                    taskId := ← VbmOrchestrator.Wire.getStr j "taskId", prompt := ← VbmOrchestrator.Wire.getStr j "prompt", session := ← getBool a "session" } }

/-- The journal's model calls that got a reply, and the prompt and cached tokens they used: the typed number records, summed (an unreadable journal is zeros, it decides nothing). -/
def totals (journal : String) : IO (Nat × Nat × Nat) := do
  let some (_, entries) ← (try pure (some (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog journal) none (writer := false))) catch _ => pure none) | pure (0, 0, 0)
  pure ((LungSpec.CallNumbers.recsOf entries.toList).foldl (fun (a : Nat × Nat × Nat) r => match r with
    | .call c => if c.ok then (a.1 + 1, a.2.1 + c.prompt, a.2.2 + c.cached) else a
    | .gate _ => a) (0, 0, 0))

def nowMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

/-- The ports of the first deployment. -/
def portsOf (sp : RunSpec) (prev : IO.Ref Nat) (rounds : IO.Ref Nat) (commit : IO.Ref (Option String)) (trace : IO.FS.Handle) : IO Ports := do
  let t0 ← IO.monoMsNow
  let n ← IO.mkRef 0
  let judge ← Lung.OrchestrateJudge.configFromEnv
  pure {
    prepare := do
      if ← System.FilePath.isDir sp.agent.workdir then pure .preparedOk else pure (.preparedFailed s!"the worktree {sp.agent.workdir} does not exist")
    runAgent := fun r m => do
      rounds.modify (· + 1)
      let e ← Lung.OrchestrateTaskAgent.runPort sp.agent prev r m
      if let .agentFinished _ (some c) _ := e then commit.set (some c)   -- the commit the agent made, reported beside the outcome
      pure e
    askJudge := fun r fb spent => Lung.OrchestrateJudge.ask judge sp.agent.prompt r fb spent
    validate := fun c => Lung.OrchestrateLander.validatePort sp.agent.workdir c sp.lander
    review := fun _ => pure (.reviewed [])
    push := fun c => Lung.OrchestrateLander.pushPort sp.agent.workdir c sp.lander
    cleanup := pure .cleaned
    report := fun o l => do
      let spent ← prev.get
      let (calls, prompt, cached) ← totals sp.agent.journal
      IO.println (Json.mkObj [("outcome", VbmOrchestrator.Wire.outcomeJ o), ("landed", VbmOrchestrator.Wire.optS l), ("spent", toJson spent), ("rounds", toJson (← rounds.get)),
        ("calls", toJson calls), ("promptTokens", toJson prompt), ("cachedTokens", toJson cached), ("commit", VbmOrchestrator.Wire.optS (← commit.get))]).compress
    external := do
      match sp.deadlineMs with
      | some d => if (← nowMs) ≥ d then pure (some .deadline) else pure none
      | none => pure none
    trace := fun a e ms => do
      let i ← n.modifyGet fun i => (i, i + 1)
      let line := Json.mkObj [("n", toJson i), ("atMs", toJson ((← IO.monoMsNow) - t0)), ("ms", toJson ms), ("action", VbmOrchestrator.Wire.actionJ a),
                              ("event", match e with | some ev => VbmOrchestrator.Wire.eventJ ev | none => Json.null)]
      trace.putStrLn line.compress
      trace.flush }

def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: lung-orchestrate SPEC.json"; return 2
  let some text ← (try pure (some (← IO.FS.readFile path)) catch _ => pure none) | IO.eprintln s!"lung-orchestrate: cannot read {path}"; return 2
  let j ← match Json.parse text with
    | .ok j => pure j
    | .error e => IO.eprintln s!"lung-orchestrate: the spec is not JSON: {e}"; return 2
  let sp ← match RunSpec.ofJson j with
    | .ok s => pure s
    | .error e => IO.eprintln s!"lung-orchestrate: the spec does not decode: {e}"; return 2
  IO.FS.createDirAll sp.agent.scratch
  let trace ← IO.FS.Handle.mk s!"{sp.agent.scratch}/trace.jsonl" .append
  let prev ← IO.mkRef 0
  let rounds ← IO.mkRef 0
  let commit ← IO.mkRef none
  let ports ← portsOf sp prev rounds commit trace
  let _ ← run sp.cfg ports
  pure 0

end Lung.OrchestrateMain
