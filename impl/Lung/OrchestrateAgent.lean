import VbmOrchestrator
import LungSpec.AgentEnd
import Lung.OrchestrateEnd
import Lung.OrchestrateCommit
/-! # The orchestrator's agent port: run the agent, read its typed end, commit what it did

The machine asks for a round of the worker (`runAgent round mode`) and wants one answer: the run's typed outcome, the commit of its change (only for a done-type end), and what THIS round cost in picodollars.
This port launches the agent (the host's launcher prefix, then the agent binary, with the arguments of the mode: a first run takes the prompt, a resume CONTINUES the same session with the whole feedback
read from a file), writes everything it printed to `agent.out` in the evidence directory AS IT ARRIVES (stdout and stderr merged, raw bytes, nothing cut), then reads the run's end from the journal
(`Lung.OrchestrateEnd.readEnd`: the spec's readers), asks the spec what to do (`LungSpec.AgentEnd.planOf`), commits the change when that says so (`Lung.OrchestrateCommit.commitWork`) and reports what
`LungSpec.AgentEnd.afterCommit` says. The cost of the round is the journal's spend now minus what it was after the previous round (a resume continues one journal), a lower bound where a reply went
unpriced. Nothing here decides: every decision is a spec function; this module starts a process and passes typed values between ports. Not wired into `lung-agent`. -/
namespace Lung.OrchestrateAgent
open VbmOrchestrator

/-- Everything the port needs, as data (the host profile and the workspace supply it). -/
structure Spec where
  /-- The launcher prefix (for instance a secrets wrapper), before the agent binary; empty for none. -/
  launch : Array String := #[]
  bin : String
  /-- The directory the agent process starts in. -/
  cwd : String
  /-- Added to the inherited environment: the agent's journal, workspace and jail settings. `none` removes a variable. -/
  env : Array (String × Option String) := #[]
  /-- The worktree whose change is committed after a done-type end. -/
  workdir : String
  journal : String
  /-- The evidence directory: `agent.out` and the feedback files are written here. -/
  scratch : String
  prompt : String
  /-- Rounds are one session: the run's typed end is the LAST ROUND END of the journal. -/
  session : Bool := true
  excludesFile : Option String := none
  taskId : String
  subject : String
  agentRun : Option String := none

/-- The agent's arguments: a first run takes the prompt; a resume continues THIS journal with the failure read whole from a file. -/
def argsOf (sp : Spec) (feedbackFile : Option String) : Array String :=
  match feedbackFile with
  | none => #[sp.prompt]
  | some f => #["--continue", sp.journal, "--message-file", f]

/-- Copy a stream to a file as it arrives, bytes as they are. One byte per read: `IO.FS.Handle.read n` is `fread`, which waits for `n` bytes or the end of the stream, so any larger
buffer shows nothing until the agent exits (found on the first long run: an empty `agent.out` after sixteen minutes). The file is flushed at every newline, so a line is in it as soon as it is printed. -/
partial def pump (src : IO.FS.Stream) (dst : IO.FS.Handle) : IO Unit := do
  let bytes ← src.read 1
  if bytes.isEmpty then dst.flush; return
  dst.write bytes
  if bytes.get! 0 == 10 then dst.flush
  pump src dst

/-- Run the agent and return its exit code. Stderr is merged into stdout by the shell that starts it, so the file is in the order the agent wrote. -/
def runProcess (sp : Spec) (args : Array String) (outFile : String) : IO UInt32 := do
  let argv := sp.launch ++ (if sp.bin.isEmpty then #[] else #[sp.bin]) ++ args   -- an empty `bin`: the launcher prefix is the whole command (the task adapter)
  let child ← IO.Process.spawn { cmd := "sh", args := #["-c", "exec \"$@\" 2>&1", "sh"] ++ argv, cwd := some sp.cwd, env := sp.env, stdout := .piped, stdin := .null }
  let out ← IO.FS.Handle.mk outFile .append
  pump (IO.FS.Stream.ofHandle child.stdout) out
  child.wait

/-- One round of the worker, as the machine's event. `prev` holds the journal's spend after the previous round. -/
def runPort (sp : Spec) (prev : IO.Ref Nat) (round : Nat) (mode : AgentMode) : IO Event := do
  IO.FS.createDirAll sp.scratch
  let feedback ← match mode with
    | .first => pure none
    | .resume fb =>
      let p := s!"{sp.scratch}/feedback-{round}.txt"
      IO.FS.writeFile p fb.text
      pure (some p)
  let code ← runProcess sp (argsOf sp feedback) s!"{sp.scratch}/agent.out"
  let e ← Lung.OrchestrateEnd.readEnd sp.journal sp.session
  let before ← prev.get
  prev.set (max before e.spent)
  let cost := e.spent - before
  match LungSpec.AgentEnd.planOf code.toNat e.outcome with
  | .report o => pure (.agentFinished o none cost)
  | .commit o =>
    let r ← Lung.OrchestrateCommit.commitWork sp.workdir sp.excludesFile sp.taskId sp.subject sp.agentRun
    let (o', c) := LungSpec.AgentEnd.afterCommit o r
    pure (.agentFinished o' c cost)

end Lung.OrchestrateAgent
