import LeanJson.Compat
import Lung.Orchestrate
import Lung.PoolQueue
import LungSpec.WorkerReservation
import Lung.OrchestrateLander
import Lung.CloudLander
import Lung.OrchestrateTaskAgent
import Lung.OrchestrateJudge
import Lung.Jnl
import LungSpec.OrchestrateMainRead
import LungSpec.InlineAcceptance
import LungSpec.WorkerCouncil
import LungSpec.JudgeReport
import LungSpec.OrchJudge
/-! # `lung-orchestrate`: one claimed task, driven by the orchestrator's machine

The composition root of the orchestrated worker. It reads ONE typed JSON run spec (the claim writes it), builds the ports (the adopted worktree, the agent as `scripts/task`, the lander's two steps and supervisor-bound
specialist review), drives the machine to its end through `Lung.Orchestrate.drive`, writes a typed trace of every action and event beside the run's evidence, and prints the one report as a JSON line on stdout:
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

open LungSpec.InlineAcceptance

/-- Only the supervisor's launcher and assessor may handle required validation.
Neither subprocess inherits the supervisor environment. -/
private def assess (g : LungSpec.WorkerCouncil.Exact) (grant : IO.Ref (Option (Candidate × String))) (dir sha : String) : IO Event := do
  try
    validate (fun a => grant.set (a.map (·, dir))) (IO.Process.output {
      cmd := "/usr/bin/env", cwd := some dir, args := #["-i", g.lander, "--validate", sha] }) (g.assessment.map fun a c => do
        return answer (← IO.Process.output (assessArgs a c dir)))
  catch _ => return .validated (.unavailable "independent validation unavailable")

/-- Trusted external review port. No ambient credentials, candidate cwd or
shell evaluation. Only a typed reply is consumed, never diagnostic text. -/
private def review (command dir : String) (r : Json) : IO IO.Process.Output := do
  try
    IO.Process.output {
      cmd := "/usr/bin/env", cwd := some "/", args := #["-i", command, r.compress, dir] }
  catch _ => return { exitCode := 1, stdout := "", stderr := "" }

/-- Both transports use the same validation and consume the same one-shot approval.
An incomplete supervisor request refuses to start, never falls back. -/
def main (args : List String) : IO UInt32 := do
  let request ← IO.getEnv "LUNG_ACCEPTANCE_REQUEST"
  let reviewDelivery ← IO.getEnv "LUNG_COUNCIL_DELIVERY"
  let council ← IO.getEnv "LUNG_REVIEW_COUNCIL"
  let gate := LungSpec.WorkerCouncil.exactRoute request reviewDelivery
    (← IO.getEnv "LUNG_ACCEPTANCE_ASSESSOR") (← IO.getEnv "LUNG_ACCEPTANCE_LANDER") council
  if (request.isSome || reviewDelivery.isSome || council.isSome) && gate.isNone then return 2
  let grant ← IO.mkRef (none : Option (Candidate × String))
  let check := fun (dir sha : String) (ordinary : IO Event) =>
    match gate with
    | none => ordinary
    | some g => assess g grant dir sha
  let deliveryId ← IO.getEnv "LUNG_GIT_DELIVERY"
  let publish := fun (sha : String) (cmd : Array String) (send : Array String → IO Event) =>
    let pin := fun d => do
      let .ok conn ← Lung.PoolQueue.connFromEnvOnly | return false
      let result ← Lung.PoolQueue.run conn LungSpec.WorkerReservation.pinSql [("delivery", d), ("candidate", sha)]
      return result.toOption == some "t"
    let issue := fun argv => LungSpec.WorkerReservation.withIntent deliveryId pin (send argv)
      (pure (.pushed (.refused "publication intent not confirmed")))
    match gate with
    | none => issue cmd
    | some g => push g.lander ((·.map Prod.fst) <$> grant.swap none) sha issue
  LungSpec.OrchestrateMainRead.ioMain
    Lung.OrchestrateJudge.configFromEnv LungSpec.JudgeSteps.Config.trail Lung.OrchestrateJudge.ask
    Lung.OrchestrateTaskAgent.runPort
    (fun cfg dir sha => check dir sha (Lung.CloudLander.validatePort cfg dir sha))
    (fun dir sha cmd => check dir sha (Lung.OrchestrateLander.validatePort dir sha cmd))
    (fun cfg dir sha => publish sha cfg.command fun cmd => Lung.CloudLander.pushPort {cfg with command := cmd} dir sha)
    (fun dir sha cmd => publish sha cmd fun command => Lung.OrchestrateLander.pushPort dir sha command)
    Lung.appendDurable
    Lung.Jnl.fileLog @Lung.Jnl.Journal.open
    (LungSpec.OrchestrateMainRead.withCouncil (gate.bind (·.council)) (gate.map (·.delivery)) grant.get review Lung.Orchestrate.run) args

end Lung.OrchestrateMain
