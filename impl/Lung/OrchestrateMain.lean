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

private abbrev portsHooks :
    LungSpec.OrchestrateMainRead.PortsHooks IO (IO.Ref Nat) (IO.Ref (Option String)) Lung.OrchestrateJudge.Config Lung.Jnl.Journal IO.FS.Handle :=
  LungSpec.OrchestrateMainRead.mkPortsHooksM
    IO.monoMsNow Std.Time.Timestamp.now (fun p => System.FilePath.isDir p)
    (fun x => IO.mkRef x) (fun r f => r.modify f) (fun r => r.get) (fun r f => r.modifyGet f)
    (fun r f => r.modify f) (fun r => r.get)
    Lung.OrchestrateJudge.configFromEnv LungSpec.JudgeSteps.Config.trail Lung.OrchestrateJudge.ask
    Lung.OrchestrateTaskAgent.runPort
    Lung.CloudLander.validatePort (fun d c cmd => Lung.OrchestrateLander.validatePort d c cmd)
    Lung.CloudLander.pushPort (fun d c cmd => Lung.OrchestrateLander.pushPort d c cmd)
    IO.FS.createDirAll Lung.appendDurable
    (fun j kh => Lung.Jnl.Journal.open (Lung.Jnl.fileLog j) (some j) (writer := false) (keyHome := kh))
    IO.println IO.FS.Handle.putStrLn IO.FS.Handle.flush

/-- The ports of the first deployment, delegating orchestration to `LungSpec.OrchestrateMainRead.portsOfHooksM`. -/
abbrev portsOf (sp : RunSpec) (prev : IO.Ref Nat) (rounds : IO.Ref Nat) (commit : IO.Ref (Option String)) (trace : IO.FS.Handle)
    (cloudLander : Option Lung.CloudLander.Config := none) : IO Ports :=
  LungSpec.OrchestrateMainRead.portsOfHooksM portsHooks sp prev rounds commit trace cloudLander

/-- Say why the entry does not start, and its exit code (`LungSpec.OrchestrateMainRead.Failure`). -/
abbrev refuse : LungSpec.OrchestrateMainRead.Failure → IO UInt32 :=
  LungSpec.OrchestrateMainRead.refuseM IO.eprintln

def main (args : List String) : IO UInt32 :=
  LungSpec.OrchestrateMainRead.mainWithHooksM IO.eprintln
    (fun p => IO.FS.readFile p) (fun p => IO.FS.createDirAll p) (fun k => IO.getEnv k)
    (fun p => IO.FS.Handle.mk p .append) (fun x => IO.mkRef x) (fun x => IO.mkRef x)
    portsHooks Lung.Orchestrate.run args

end Lung.OrchestrateMain
