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
`{"outcome": ..., "landed": sha|null, "spent": picodollars}`. It decides nothing: every decision is the machine's (`vbm-orchestrator`) or a spec function.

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

/-- Resolve two-phase cloud lander configuration from a pure `String → Option String` env reader
when `LUNG_BROKER_URL` and `LUNG_LAND_REPO` are both set and non-empty; otherwise `none`
(local `OrchestrateLander`). Required alongside `LUNG_BROKER_URL` and `LUNG_LAND_REPO` in cloud mode:
`LUNG_LAND_APP_ID`, `LUNG_LAND_INSTALLATION_ID`, `LUNG_LAND_PEM_REF`, `LUNG_LAND_BOT_IDENTITY`
(plus optional `LUNG_PROJECT`, `LUNG_RUN_ID`, `LUNG_LAND_BOT_EMAIL`, `LUNG_LAND_TOKEN_ENV`,
`LUNG_BROKER_TOKEN_ENV`). Empty/missing required app fields fail closed inside `CloudLander.pushPort`. -/
def cloudLanderConfigOfEnv (getEnv : String → Option String) (sp : RunSpec) : Option Lung.CloudLander.Config :=
  let envTrim (k : String) : String := ((getEnv k).getD "").trimAscii.toString
  let brokerUrl := envTrim "LUNG_BROKER_URL"
  let repo := envTrim "LUNG_LAND_REPO"
  if brokerUrl.isEmpty || repo.isEmpty then
    none
  else
    let projectRaw := envTrim "LUNG_PROJECT"
    let runIdRaw := envTrim "LUNG_RUN_ID"
    let tokEnvRaw := envTrim "LUNG_LAND_TOKEN_ENV"
    let bearerEnvRaw := envTrim "LUNG_BROKER_TOKEN_ENV"
    some
      { appConfig :=
          { appId          := envTrim "LUNG_LAND_APP_ID"
          , installationId := envTrim "LUNG_LAND_INSTALLATION_ID"
          , pemSecretRef   := envTrim "LUNG_LAND_PEM_REF"
          , botIdentity    := envTrim "LUNG_LAND_BOT_IDENTITY"
          , brokerEndpoint := brokerUrl }
      , project      := if projectRaw.isEmpty then "default" else projectRaw
      , runId        := if runIdRaw.isEmpty then sp.agent.taskId else runIdRaw
      , repo         := repo
      , botEmail     := envTrim "LUNG_LAND_BOT_EMAIL"
      , command      := sp.lander
      , tokenEnvVar  := if tokEnvRaw.isEmpty then "LUNG_LAND_TOKEN" else tokEnvRaw
      , bearerEnvVar := if bearerEnvRaw.isEmpty then "LUNG_BROKER_TOKEN" else bearerEnvRaw }

/-- Resolve two-phase cloud lander configuration from the process environment (`IO.getEnv`). -/
def cloudLanderConfigFromEnv (sp : RunSpec) : IO (Option Lung.CloudLander.Config) := do
  let keys := #[
    "LUNG_BROKER_URL", "LUNG_LAND_REPO", "LUNG_LAND_APP_ID", "LUNG_LAND_INSTALLATION_ID",
    "LUNG_LAND_PEM_REF", "LUNG_LAND_BOT_IDENTITY", "LUNG_LAND_BOT_EMAIL",
    "LUNG_PROJECT", "LUNG_RUN_ID", "LUNG_LAND_TOKEN_ENV", "LUNG_BROKER_TOKEN_ENV"
  ]
  let mut pairs : Array (String × Option String) := #[]
  for k in keys do
    pairs := pairs.push (k, ← IO.getEnv k)
  let lookup (k : String) : Option String :=
    (pairs.find? (·.1 == k)).bind (·.2)
  pure (cloudLanderConfigOfEnv lookup sp)

/-- The ports of the first deployment (using two-phase `Lung.CloudLander` when `LUNG_BROKER_URL`
and `LUNG_LAND_REPO` are configured, else `Lung.OrchestrateLander`). -/
def portsOf (sp : RunSpec) (prev : IO.Ref Nat) (rounds : IO.Ref Nat) (commit : IO.Ref (Option String)) (trace : IO.FS.Handle)
    (cloudLander : Option Lung.CloudLander.Config := none) : IO Ports := do
  let t0 ← IO.monoMsNow
  let n ← IO.mkRef 0
  let judge ← Lung.OrchestrateJudge.configFromEnv sp.agent.taskId
  pure {
    prepare := do
      pure (LungSpec.OrchestrateMainRead.prepareEvent sp.agent.workdir (← System.FilePath.isDir sp.agent.workdir))
    runAgent := fun r m => do
      rounds.modify (· + 1)
      let e ← Lung.OrchestrateTaskAgent.runPort sp.agent prev r m
      commit.modify (LungSpec.OrchestrateMainRead.commitAfter · e)   -- the commit the agent made, reported beside the outcome
      pure e
    askJudge := fun r fb spent => Lung.OrchestrateJudge.ask judge sp.agent.prompt r fb spent
    validate := fun c => match cloudLander with
      | some cfg => Lung.CloudLander.validatePort cfg sp.agent.workdir c
      | none => Lung.OrchestrateLander.validatePort sp.agent.workdir c sp.lander
    review := fun _ => pure (.reviewed [])
    push := fun c => match cloudLander with
      | some cfg => Lung.CloudLander.pushPort cfg sp.agent.workdir c
      | none => Lung.OrchestrateLander.pushPort sp.agent.workdir c sp.lander
    cleanup := pure .cleaned
    report := fun o l => do
      let spent ← prev.get
      let r ← rounds.get
      -- the task's one end record, beside its round records (`LungSpec.JudgeRound.endJson`); a trail that cannot be written is not a reason to fail the report
      judge.trail.forM fun path => try IO.FS.createDirAll (LungSpec.OrchestrateMainRead.trailDir path); Lung.appendDurable path (LungSpec.OrchestrateMainRead.taskEndLineBytes sp.agent.taskId o l r spent) catch _ => pure ()
      let entries ← readJournalEntries sp.agent.journal (some (LungSpec.OrchestrateMainRead.agentKeyHome sp.agent.scratch))
      IO.println (LungSpec.OrchestrateMainRead.reportLineOfRead o l spent r entries (← commit.get))
    external := pure (LungSpec.OrchestrateMainRead.externalEvent sp.deadlineMs (← nowMs))
    trace := fun a e ms => do
      let now ← IO.monoMsNow
      let (i, atMs) ← n.modifyGet fun i => let st := LungSpec.OrchestrateMainRead.stampOf i t0 now; ((st.1, st.2.1), st.2.2)
      trace.putStrLn (LungSpec.OrchestrateMainRead.traceLine i atMs ms a e)
      trace.flush }

/-- Say why the entry does not start, and its exit code (`LungSpec.OrchestrateMainRead.Failure`). -/
def refuse (f : LungSpec.OrchestrateMainRead.Failure) : IO UInt32 := do IO.eprintln f.text; pure f.exitCode

open LungSpec.OrchestrateMainRead in
def main (args : List String) : IO UInt32 := do
  match specPath args with
  | .error f => refuse f
  | .ok path =>
    let got ← (try pure (some (← IO.FS.readFile path)) catch _ => pure none)
    match bootSpec path got with
    | .error f => refuse f
    | .ok sp =>
      IO.FS.createDirAll sp.agent.scratch
      let trace ← IO.FS.Handle.mk (tracePath sp.agent.scratch) .append
      let prev ← IO.mkRef 0
      let rounds ← IO.mkRef 0
      let commit ← IO.mkRef none
      let cloudLander ← cloudLanderConfigFromEnv sp
      let ports ← portsOf sp prev rounds commit trace cloudLander
      let _ ← Lung.Orchestrate.run sp.cfg ports
      pure runExit

end Lung.OrchestrateMain
