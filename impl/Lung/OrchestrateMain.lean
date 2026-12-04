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

/-- The decode is `LungSpec.OrchestrateMainRead.readExcept`; this only binds its result to the ports' spec. -/
abbrev RunSpec.ofJson : Json → Except String RunSpec :=
  LungSpec.OrchestrateMainRead.readExcept

export LungSpec.OrchestrateMainRead (cloudLanderConfigOfEnv)

private def portsHooks :
    LungSpec.OrchestrateMainRead.PortsHooks IO (IO.Ref Nat) (IO.Ref (Option String)) Lung.OrchestrateJudge.Config Lung.Jnl.Journal IO.FS.Handle where
  monoMsNow := IO.monoMsNow
  nowTimestamp := Std.Time.Timestamp.now
  isDir := fun p => System.FilePath.isDir p
  mkRefNat := fun x => IO.mkRef x
  modifyRefNat := fun r f => r.modify f
  getRefNat := fun r => r.get
  modifyGetRefNat := fun r f => r.modifyGet f
  modifyRefOpt := fun r f => r.modify f
  getRefOpt := fun r => r.get
  loadJudge := Lung.OrchestrateJudge.configFromEnv
  judgeTrail := LungSpec.JudgeSteps.Config.trail
  askJudge := Lung.OrchestrateJudge.ask
  runTaskAgent := Lung.OrchestrateTaskAgent.runPort
  validateCloud := Lung.CloudLander.validatePort
  validateLocal := fun d c cmd => Lung.OrchestrateLander.validatePort d c cmd
  pushCloud := Lung.CloudLander.pushPort
  pushLocal := fun d c cmd => Lung.OrchestrateLander.pushPort d c cmd
  writeTrail := LungSpec.OrchestrateMainRead.writeTrailOptM IO.FS.createDirAll Lung.appendDurable
  openJournal := fun j kh => LungSpec.OrchestrateMainRead.openJournalOptM (fun j kh => Lung.Jnl.Journal.open (Lung.Jnl.fileLog j) (some j) (writer := false) (keyHome := kh)) j kh
  printReport := IO.println
  putTraceLine := IO.FS.Handle.putStrLn
  flushTrace := IO.FS.Handle.flush

/-- The ports of the first deployment, delegating orchestration to `LungSpec.OrchestrateMainRead.portsOfHooksM`. -/
def portsOf (sp : RunSpec) (prev : IO.Ref Nat) (rounds : IO.Ref Nat) (commit : IO.Ref (Option String)) (trace : IO.FS.Handle)
    (cloudLander : Option Lung.CloudLander.Config := none) : IO Ports :=
  LungSpec.OrchestrateMainRead.portsOfHooksM portsHooks sp prev rounds commit trace cloudLander

/-- Say why the entry does not start, and its exit code (`LungSpec.OrchestrateMainRead.Failure`). -/
abbrev refuse : LungSpec.OrchestrateMainRead.Failure → IO UInt32 :=
  LungSpec.OrchestrateMainRead.refuseM IO.eprintln

def main (args : List String) : IO UInt32 :=
  LungSpec.OrchestrateMainRead.mainM refuse
    (fun path => LungSpec.OrchestrateMainRead.readFileOptM (fun p => IO.FS.readFile p) path)
    (fun p => IO.FS.createDirAll p) (fun k => IO.getEnv k)
    (LungSpec.OrchestrateMainRead.runSessionM
      (fun p => IO.FS.Handle.mk p .append)
      (fun x => IO.mkRef x) (fun x => IO.mkRef x)
      (fun sp prev rounds commit trace cl => portsOf sp prev rounds commit trace cl)
      Lung.Orchestrate.run)
    args

end Lung.OrchestrateMain
