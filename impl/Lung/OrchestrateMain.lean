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

/-- The ports of the first deployment, delegating orchestration to `LungSpec.OrchestrateMainRead.ioPortsOf`. -/
abbrev portsOf (sp : RunSpec) (prev rounds : IO.Ref Nat) (commit : IO.Ref (Option String)) (trace : IO.FS.Handle)
    (cloudLander : Option Lung.CloudLander.Config := none) : IO Ports :=
  LungSpec.OrchestrateMainRead.ioPortsOf
    Lung.OrchestrateJudge.configFromEnv LungSpec.JudgeSteps.Config.trail Lung.OrchestrateJudge.ask
    Lung.OrchestrateTaskAgent.runPort
    Lung.CloudLander.validatePort @Lung.OrchestrateLander.validatePort
    Lung.CloudLander.pushPort @Lung.OrchestrateLander.pushPort
    Lung.appendDurable
    Lung.Jnl.fileLog @Lung.Jnl.Journal.open
    sp prev rounds commit trace cloudLander

/-- Say why the entry does not start, and its exit code (`LungSpec.OrchestrateMainRead.Failure`). -/
abbrev refuse : LungSpec.OrchestrateMainRead.Failure → IO UInt32 :=
  LungSpec.OrchestrateMainRead.ioRefuse

/-- Entry point of `lung-orchestrate`, delegating to `LungSpec.OrchestrateMainRead.ioMain`. -/
abbrev main : List String → IO UInt32 :=
  LungSpec.OrchestrateMainRead.ioMain
    Lung.OrchestrateJudge.configFromEnv LungSpec.JudgeSteps.Config.trail Lung.OrchestrateJudge.ask
    Lung.OrchestrateTaskAgent.runPort
    Lung.CloudLander.validatePort @Lung.OrchestrateLander.validatePort
    Lung.CloudLander.pushPort @Lung.OrchestrateLander.pushPort
    Lung.appendDurable
    Lung.Jnl.fileLog @Lung.Jnl.Journal.open
    Lung.Orchestrate.run

end Lung.OrchestrateMain
