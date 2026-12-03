import LeanJson.Compat
import Lung.Orchestrate
import Lung.OrchestrateLander
import Lung.CloudLander
import Lung.OrchestrateTaskAgent
import Lung.OrchestrateJudge
import Lung.Jnl
import LungSpec.OrchestrateMainRead
import LungSpec.JudgeReport
import LungSpec.OrchJudge
/-! # `lung-orchestrate`: one claimed task, driven by the orchestrator's machine

The composition root of the orchestrated worker. It reads ONE typed JSON run spec (the claim writes it), builds the ports (the adopted worktree, the agent as `scripts/task`, the lander's two steps, no
reviewers), drives the machine to its end through `Lung.Orchestrate.drive`, writes a typed trace of every action and event beside the run's evidence, and prints the one report as a JSON line on stdout:
`{"outcome": ..., "landed": sha|null, "spent": picodollars}`. It decides nothing: every decision is the machine's (`vbm-orchestrator`) or a spec function (`LungSpec.OrchestrateMainRead`).

TEMPORARY(until: the dispatcher's workspace port makes the worktree): `prepare` adopts the worktree the claim made and `cleanup` leaves it to the claim's own teardown.
The judge's report over these records is its own binary, `lung-judge-report` (`LungSpec.JudgeReport`).
The judge is `Lung.OrchestrateJudge.ask`: after a failed round it asks the decision model whether the repairs are converging (`LungSpec.OrchJudge`), and only a confident `progressing` goes on; the money fuse and the deadline stay the hard stops. -/
namespace Lung.OrchestrateMain
open LeanJson.Compat VbmOrchestrator Lung.Orchestrate

/-- The run spec as the interpreter drives it: `LungSpec.OrchestrateMainRead.Decoded` itself (the decode already has the ports' shape). -/
abbrev RunSpec := LungSpec.OrchestrateMainRead.Decoded

/-- The decode is `LungSpec.OrchestrateMainRead.read`; this only binds its result to the ports' spec. -/
def RunSpec.ofJson (j : Json) : Except String RunSpec :=
  match LungSpec.OrchestrateMainRead.read j with
  | .error r => .error r.text
  | .ok d => .ok d

/-- Read the journal's entries if readable; an unreadable journal is `none`. -/
def readJournalEntries (journal : String) (keyHome : Option String := none) : IO (Option (List LungSpec.Entry)) := do
  let got ← (try pure (some (← Lung.Jnl.Journal.open (Lung.Jnl.fileLog journal) (some journal) (writer := false) (keyHome := keyHome))) catch _ => pure none)
  pure (got.map (·.2.toList))

def nowMs : IO Nat := LungSpec.OrchestrateMainRead.timestampToMs <$> Std.Time.Timestamp.now

export LungSpec.OrchestrateMainRead (cloudLanderConfigOfEnv)

private def toPorts (p : LungSpec.OrchestrateMainRead.PortsM IO) : Ports :=
  { prepare := p.prepare, runAgent := p.runAgent, askJudge := p.askJudge, validate := p.validate,
    review := p.review, push := p.push, cleanup := p.cleanup, report := p.report,
    external := p.external, trace := p.trace }

/-- The ports of the first deployment, delegating orchestration to `LungSpec.OrchestrateMainRead.portsOfM`. -/
def portsOf (sp : RunSpec) (prev : IO.Ref Nat) (rounds : IO.Ref Nat) (commit : IO.Ref (Option String)) (trace : IO.FS.Handle)
    (cloudLander : Option Lung.CloudLander.Config := none) : IO Ports := do
  let n ← IO.mkRef 0
  let judge ← Lung.OrchestrateJudge.configFromEnv sp.agent.taskId
  toPorts <$> LungSpec.OrchestrateMainRead.portsOfM
    { monoMsNow := IO.monoMsNow
      nowMs := nowMs
      isDir := fun p => System.FilePath.isDir p
      incRounds := rounds.modify (· + 1)
      runTaskAgent := Lung.OrchestrateTaskAgent.runPort sp.agent prev
      updateCommit := commit.modify
      askJudge := Lung.OrchestrateJudge.ask judge sp.agent.prompt
      validateCloud := fun cfg c => Lung.CloudLander.validatePort cfg sp.agent.workdir c
      validateLocal := fun c => Lung.OrchestrateLander.validatePort sp.agent.workdir c sp.lander
      pushCloud := fun cfg c => Lung.CloudLander.pushPort cfg sp.agent.workdir c
      pushLocal := fun c => Lung.OrchestrateLander.pushPort sp.agent.workdir c sp.lander
      getSpent := prev.get
      getRounds := rounds.get
      judgeTrail := judge.trail
      writeTrail := fun dir path bytes => try IO.FS.createDirAll dir; Lung.appendDurable path bytes catch _ => pure ()
      readJournal := fun j kh => readJournalEntries j kh
      getCommit := commit.get
      printReport := IO.println
      stepStamp := n.modifyGet
      writeTrace := fun line => do trace.putStrLn line; trace.flush }
    sp cloudLander

/-- Say why the entry does not start, and its exit code (`LungSpec.OrchestrateMainRead.Failure`). -/
def refuse (f : LungSpec.OrchestrateMainRead.Failure) : IO UInt32 := do IO.eprintln f.text; pure f.exitCode

def main (args : List String) : IO UInt32 :=
  LungSpec.OrchestrateMainRead.mainM refuse
    (fun path => (try pure (some (← IO.FS.readFile path)) catch _ => pure none))
    (fun p => IO.FS.createDirAll p) (fun k => IO.getEnv k)
    (fun sp cloudLander => do
      let trace ← IO.FS.Handle.mk (LungSpec.OrchestrateMainRead.tracePath sp.agent.scratch) .append
      let prev ← IO.mkRef 0
      let rounds ← IO.mkRef 0
      let commit ← IO.mkRef none
      let ports ← portsOf sp prev rounds commit trace cloudLander
      let _ ← Lung.Orchestrate.run sp.cfg ports
      pure ())
    args

end Lung.OrchestrateMain
