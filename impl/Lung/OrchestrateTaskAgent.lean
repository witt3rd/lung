import VbmOrchestrator
import LungSpec.AgentEnd
import LungSpec.OrchestrateAgentRead
import Lung.OrchestrateAgent
/-! # The orchestrator's agent port, first deployment: `scripts/task` as the agent step

TEMPORARY(until: the jail policy (what the agent may write, the verify command, the launcher and the environment) is a specification and `Lung.OrchestrateAgent` launches the agent itself).

The agent's launch policy lives in `pool/claim` and `scripts/task` as shell: the launcher, the router's model, the jail's protected paths and read-only mounts, the verify command, the environment that is removed and the
environment that is set. Re-specifying it is its own work. To put the orchestrator in production first, this adapter runs the same command the claim runs today (`scripts/task`, given the claim's command prefix and
environment as DATA), and takes from the result exactly what the machine needs: the run's typed end from the journal (the spec's readers), the commit `scripts/task` made (the worktree's HEAD, when it moved DURING THIS ROUND:
`scripts/task` commits only a done-type end, and a repair round that changed nothing reports no commit), and what the round cost (the journal's spend, as a delta). It decides nothing: a run with no typed end is `LungSpec.AgentEnd.noEnd`. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateTaskAgent
open VbmOrchestrator Lung.OrchestrateAgent

structure Spec where
  /-- The command that runs `scripts/task` (the claim's `bash -c '... scripts/task "${@:3}"' _ TOOLDIR WALL`), before the task's own arguments. -/
  command : Array String
  cwd : String
  /-- Set (`some`) or removed (`none`) in the agent's environment, over the orchestrator's own. -/
  env : Array (String × Option String) := #[]
  workdir : String
  journal : String
  scratch : String
  taskId : String
  prompt : String
  session : Bool := true

/-- `scripts/task`'s arguments: the id and the prompt; or `--continue ID MESSAGE-FILE` (the same session, the failure read whole from the file). -/
def argsOf (sp : Spec) (feedbackFile : Option String) : Array String :=
  match feedbackFile with
  | none => #[sp.taskId, sp.prompt]
  | some f => #["--continue", sp.taskId, f]

def headOf (workdir : String) : IO (Option String) := do
  match ← Lung.OrchestrateWorkspace.git workdir #["rev-parse", "HEAD"] with
  | .ok s => pure (some (Lung.OrchestrateWorkspace.trimmed s))
  | .error _ => pure none

/-- One round of the worker, as the machine's event. `prev` holds the journal's spend after the previous round. -/
def runPort (sp : Spec) (prev : IO.Ref Nat) (round : Nat) (mode : AgentMode) : IO Event := do
  IO.FS.createDirAll sp.scratch
  let feedback ← match mode with
    | .first => pure none
    | .resume fb =>
      let p := s!"{sp.scratch}/feedback-{round}.txt"
      IO.FS.writeFile p (LungSpec.OrchestrateAgentRead.framed fb)
      pure (some p)
  let asAgent : Lung.OrchestrateAgent.Spec :=
    { launch := sp.command, bin := "", cwd := sp.cwd, env := sp.env, workdir := sp.workdir, journal := sp.journal, scratch := sp.scratch, prompt := sp.prompt,
      session := sp.session, taskId := sp.taskId, subject := sp.prompt }
  let headBefore ← headOf sp.workdir
  let code ← runProcess asAgent (argsOf sp feedback) s!"{sp.scratch}/agent.out"
  let e ← Lung.OrchestrateEnd.readEnd sp.journal sp.session
  let before ← prev.get
  prev.set (max before e.spent)
  let cost := e.spent - before
  let o := e.outcome.getD (LungSpec.AgentEnd.noEnd code.toNat)
  let head ← headOf sp.workdir
  let commit := LungSpec.OrchestrateAgentRead.roundCommit mode headBefore head
  pure (.agentFinished o commit cost)

end Lung.OrchestrateTaskAgent
