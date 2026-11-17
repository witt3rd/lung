import Lean.Data.Json
import VbmOrchestratorWire
import Lung.Orchestrate
import Lung.OrchestrateLander
import Lung.OrchestrateTaskAgent
import Lung.OrchestrateJudge
import Lung.Jnl
import LungSpec.OrchestrateMainRead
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

def RunSpec.ofDecoded (d : LungSpec.OrchestrateMainRead.Decoded) : RunSpec :=
  { cfg := { fuse := d.fuse, reviewers := d.reviewers }, deadlineMs := d.deadlineMs, lander := d.lander
    agent := { command := d.command, cwd := d.cwd, env := d.env, workdir := d.workdir, journal := d.journal, scratch := d.scratch,
               taskId := d.taskId, prompt := d.prompt, session := d.session } }

/-- The decode is `LungSpec.OrchestrateMainRead.read`; this only binds its result to the ports' spec. -/
def RunSpec.ofJson (j : Json) : Except String RunSpec :=
  match LungSpec.OrchestrateMainRead.read j with
  | .error r => .error r.text
  | .ok d => .ok (RunSpec.ofDecoded d)

/-- The journal's model calls that got a reply, and the prompt and cached tokens they used (the tally is `LungSpec.OrchestrateMainRead.tallyEntries`; an unreadable journal is zeros, it decides nothing). -/
def totals (journal : String) : IO LungSpec.OrchestrateMainRead.Tally := do
  let some (_, entries) ← (try pure (some (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog journal) none (writer := false))) catch _ => pure none) | pure ⟨0, 0, 0⟩
  pure (LungSpec.OrchestrateMainRead.tallyEntries entries.toList)

def nowMs : IO Nat := do pure (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat

/-- The ports of the first deployment. -/
def portsOf (sp : RunSpec) (prev : IO.Ref Nat) (rounds : IO.Ref Nat) (commit : IO.Ref (Option String)) (trace : IO.FS.Handle) : IO Ports := do
  let t0 ← IO.monoMsNow
  let n ← IO.mkRef 0
  let judge ← Lung.OrchestrateJudge.configFromEnv
  pure {
    prepare := do
      pure (LungSpec.OrchestrateMainRead.prepareEvent sp.agent.workdir (← System.FilePath.isDir sp.agent.workdir))
    runAgent := fun r m => do
      rounds.modify (· + 1)
      let e ← Lung.OrchestrateTaskAgent.runPort sp.agent prev r m
      commit.modify (LungSpec.OrchestrateMainRead.commitAfter · e)   -- the commit the agent made, reported beside the outcome
      pure e
    askJudge := fun r fb spent => Lung.OrchestrateJudge.ask judge sp.agent.prompt r fb spent
    validate := fun c => Lung.OrchestrateLander.validatePort sp.agent.workdir c sp.lander
    review := fun _ => pure (.reviewed [])
    push := fun c => Lung.OrchestrateLander.pushPort sp.agent.workdir c sp.lander
    cleanup := pure .cleaned
    report := fun o l => do
      let spent ← prev.get
      IO.println (LungSpec.OrchestrateMainRead.reportLine o l spent (← rounds.get) (← totals sp.agent.journal) (← commit.get))
    external := pure (LungSpec.OrchestrateMainRead.externalEvent sp.deadlineMs (← nowMs))
    trace := fun a e ms => do
      let i ← n.modifyGet fun i => (i, i + 1)
      trace.putStrLn (LungSpec.OrchestrateMainRead.traceLine i ((← IO.monoMsNow) - t0) ms a e)
      trace.flush }

/-- Say why the entry does not start, and its exit code (`LungSpec.OrchestrateMainRead.Failure`). -/
def refuse (f : LungSpec.OrchestrateMainRead.Failure) : IO UInt32 := do IO.eprintln f.text; pure f.exitCode

open LungSpec.OrchestrateMainRead in
def main (args : List String) : IO UInt32 := do
  match specPath args with
  | .error f => refuse f
  | .ok path =>
    let got ← (try pure (some (← IO.FS.readFile path)) catch _ => pure none)
    match readText path got >>= decodeText with
    | .error f => refuse f
    | .ok d =>
      let sp := RunSpec.ofDecoded d
      IO.FS.createDirAll sp.agent.scratch
      let trace ← IO.FS.Handle.mk (tracePath sp.agent.scratch) .append
      let prev ← IO.mkRef 0
      let rounds ← IO.mkRef 0
      let commit ← IO.mkRef none
      let ports ← portsOf sp prev rounds commit trace
      let _ ← Lung.Orchestrate.run sp.cfg ports
      pure 0

end Lung.OrchestrateMain
