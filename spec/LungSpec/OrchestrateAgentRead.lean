import VbmOrchestrator
import LungSpec.AgentEnd
import LungSpec.RepairEnd
import LungSpec.OrchestrateMainRead
/-! # OrchestrateAgentRead: what the orchestrator's agent port decides (decision 0043; roadmap section 3, decision 0047)

`Lung.OrchestrateAgent` launches the task agent for one round, copies what it prints to `agent.out`, reads the run's typed end and commits the change. Every decision in it lives here, as pure functions of typed data, and the
interpreter only starts the process, copies bytes, reads the journal and calls git:

* **The agent's arguments** (`argsOf`): a first run takes the prompt alone; a resume continues THIS journal with the failure read whole from a file (`argsOf_first`, `argsOf_resume`, `argsOf_resume_file`).
* **The command line** (`command`): the launcher prefix, then the agent binary (none when it is empty: the prefix is the whole command), then the arguments, all behind the shell that merges stderr into stdout; every input is carried verbatim
  (`argv_noBin`, `argv_bin`, `command_args`, `command_launch`).
* **The feedback of a resume** (`feedbackOf`): a first run writes none; a resume writes the failure, whole, to `SCRATCH/feedback-ROUND.txt` (`feedbackOf_first`, `feedbackOf_resume`, `feedbackPath_eq`).
* **What a round cost** (`roundCost`): the journal's spend now minus what it was after the previous round, never below zero, and the running spend never falls (`roundCost_spent_ge`, `roundCost_cost_zero`, `roundCost_add`).
* **What follows the run's end** (`afterEnd`, `finished`): only a done-type end is committed (`afterEnd_commit_done`); a missing end is the typed `noEnd`, never committed (`afterEnd_none`); a commit that failed is a typed `runFailed` with no commit
  (`finished_error`), and one that succeeded reports the outcome as it was (`finished_ok`).
* **When the copy of the output flushes** (`pumpStep`): a stream that ended stops the copy; any other chunk is written and the file is flushed after a newline (`pumpStep_empty`, `pumpStep_nonempty`, `pumpStep_newline`).

Not proved: that the shell runs `exec "$@"` as written, that the stream is read one byte at a time (the suite `Lung.OrchestrateAgentCheck` runs the port against fake agents and real journals), nor git's commit. -/
namespace LungSpec.OrchestrateAgentRead
open VbmOrchestrator
private abbrev Event := VbmOrchestrator.Event

/-! ## The agent's arguments and the command line -/

/-- The agent's arguments: a first run takes the prompt; a resume continues THIS journal with the failure read whole from a file. -/
def argsOf (prompt journal : String) : Option String → Array String
  | none => #[prompt]
  | some f => #["--continue", journal, "--message-file", f]

/-- `scripts/task`'s arguments: the id and the prompt; or `--continue ID MESSAGE-FILE` (the same session, the failure read whole from the file). -/
def taskArgsOf (taskId prompt : String) : Option String → Array String
  | none => #[taskId, prompt]
  | some f => #["--continue", taskId, f]

/-- The argument vector: the launcher prefix, the agent binary (none when it is empty: the prefix is the whole command, the task adapter), then the arguments. -/
def argv (launch : Array String) (bin : String) (args : Array String) : Array String :=
  launch ++ (if bin.isEmpty then #[] else #[bin]) ++ args

/-- The arguments of the shell that starts the agent: `exec "$@" 2>&1`, so stderr is merged into stdout in the order the agent wrote, and the vector is its positional parameters. -/
def command (launch : Array String) (bin : String) (args : Array String) : Array String :=
  #["-c", "exec \"$@\" 2>&1", "sh"] ++ argv launch bin args

/-- Where the whole output of the agent is kept. -/
def outFile (scratch : String) : String := s!"{scratch}/agent.out"

/-- Where the feedback of a resume round is written. -/
def feedbackPath (scratch : String) (round : Nat) : String := s!"{scratch}/feedback-{round}.txt"

/-- Where the run's signing key home is kept inside the scratch directory. -/
def keyHomeOf (scratch : String) : String := s!"{scratch}/home"

/-- The git arguments that read the worktree's current `HEAD` commit. -/
def revParseHeadArgs : Array String := #["rev-parse", "HEAD"]

/-- Map a `scripts/task` run spec's fields into the arguments needed to launch the underlying agent command (`command`, `argv`). -/
def taskCommandArgs (launch : Array String) (taskId prompt : String) (feedback : Option String) : Array String :=
  command launch "" (taskArgsOf taskId prompt feedback)

/-- Standing sandbox rule included in every repair-round preamble: `.git` is read-only inside the jail, and the lander handles rebasing. -/
def readOnlyGitNote : String :=
  "IMPORTANT: `.git` is mounted read-only in this sandbox, and the lander handles rebasing. Never run `git fetch`, `git rebase`, `git commit`, or any git command that writes to `.git` (you may run read-only `git status` / `git diff` / `git log` / `git show` only). Edit the working-tree files and call `finish`; the harness commits and the lander rebases.\n\n"

/-- What the worker is told BEFORE the failure's own words when a gate is red. The same for every cause: the change does not land until the gate is green, whoever caused the failure, and "this is not mine" is never a reason to stop. -/
def checksPreamble : String :=
  "The lander ran the checks on your commit and they FAILED. Your change does not land until they pass, and that holds whoever caused the failure. Fix it, whatever the cause:\n" ++
  "- If your change broke something, repair your change.\n" ++
  "- If the failure is in something you did not touch (a check that depends on the machine's load or the clock, a generated file that is stale on the base, a flaky test), it is still yours to resolve: re-run what failed to see whether it reproduces, and if it does, fix its cause. Tests, scripts and generated files are ordinary code here and you may change them.\n" ++
  "- If it does not reproduce on a re-run, say so in your finish report and finish without changes: the same commit is validated again at once.\n" ++
  "Never finish by saying that a failure is not yours and leaving it.\n" ++
  readOnlyGitNote ++
  "The lander's report, whole, follows.\n\n"

def conflictPreamble : String :=
  "Your commit conflicts with the base (someone landed in the same place). Inspect the conflicted files and the base in your working tree (using read-only commands or file reads) and edit the files in your working tree so they integrate both changes cleanly, then finish.\n" ++
  readOnlyGitNote ++
  "The lander's report, whole, follows.\n\n"

def findingsPreamble : String :=
  "Reviewers found defects in your change. Fix each one, or say in your finish report why a finding does not apply.\n" ++
  readOnlyGitNote ++
  "The findings, whole, follow.\n\n"

/-- The words of a resume round: the preamble of the failure's typed kind, then the failure whole. -/
def framed : Feedback → String
  | .checks r => checksPreamble ++ (Feedback.checks r).text
  | .conflict r => conflictPreamble ++ (Feedback.conflict r).text
  | .findings fs => findingsPreamble ++ (Feedback.findings fs).text

/-- The failure's own words are never cut, summarised or reordered: they are the END of what the worker reads. -/
theorem framed_ends_with_report (fb : Feedback) : ∃ p, framed fb = p ++ fb.text := by
  cases fb with
  | checks r => exact ⟨checksPreamble, rfl⟩
  | conflict r => exact ⟨conflictPreamble, rfl⟩
  | findings fs => exact ⟨findingsPreamble, rfl⟩

/-- Non-vacuity: a concrete failure is framed by its kind's preamble and nothing else. -/
example : framed (.checks "boom") = checksPreamble ++ "boom" := by decide +kernel

/-- The feedback file of a round: none for a first run; for a resume, its path and the framed failure (the preamble, then the failure whole). -/
def feedbackOf (scratch : String) (round : Nat) : AgentMode → Option (String × String)
  | .first => none
  | .resume fb => some (feedbackPath scratch round, framed fb)

/-- The commit a round reports. A round that moved `HEAD` reports the new head. A round that changed NOTHING reports none when it was the first (nothing was ever delivered: the orchestrator closes it `noProgress`), but the branch head when it was a RESUME: the earlier round's commit is still the work, the worker has judged the failure not to be the change's (a load-dependent check, a flake) and the orchestrator validates that same commit again instead of closing a good change as stuck. -/
def roundCommit (mode : AgentMode) (headBefore head : Option String) : Option String :=
  match head with
  | none => none
  | some h =>
    if some h == headBefore then
      (match mode with
       | .first => none
       | .resume _ => some h)
    else some h

theorem roundCommit_moved (mode : AgentMode) (b : Option String) (h : String) (hne : (some h == b) = false) : roundCommit mode b (some h) = some h := by
  unfold roundCommit; simp [hne]

theorem roundCommit_first_unchanged (h : String) : roundCommit .first (some h) (some h) = none := by
  unfold roundCommit; simp

theorem roundCommit_resume_unchanged (fb : Feedback) (h : String) : roundCommit (.resume fb) (some h) (some h) = some h := by
  unfold roundCommit; simp

theorem roundCommit_no_head (mode : AgentMode) (b : Option String) : roundCommit mode b none = none := rfl

example : roundCommit .first (some "a") (some "b") = some "b" := by decide +kernel
example : roundCommit (.resume (.checks "x")) (some "a") (some "a") = some "a" := by decide +kernel
example : roundCommit .first (some "a") (some "a") = none := by decide +kernel

/-! ## What a round cost, and what follows the run's end -/

/-- `(spend after this round, what this round cost)` from the spend after the previous round and the journal's spend now (a resume continues one journal, so the journal's spend is cumulative). -/
def roundCost (before spent : Nat) : Nat × Nat := (max before spent, spent - before)

/-- What follows the run's end: `error ev` is the machine's event, ready (nothing to commit); `ok o` is a done-type end whose change is to be committed. -/
def afterEnd (code : Nat) (outcome : Option VbmWork.Outcome) (cost : Nat) : Except Event VbmWork.Outcome :=
  match LungSpec.AgentEnd.planOf code outcome with
  | .report o => .error (.agentFinished o none cost)
  | .commit o => .ok o

/-- The machine's event once a commit was tried. -/
def finished (cost : Nat) (o : VbmWork.Outcome) (r : Except String (Option String)) : Event :=
  .agentFinished (LungSpec.AgentEnd.afterCommit o r).1 (LungSpec.AgentEnd.afterCommit o r).2 cost

/-- The outcome of a `scripts/task` round: the journal's typed outcome, or `noEnd` when the run left none. -/
def taskOutcome (code : Nat) (outcome : Option VbmWork.Outcome) : VbmWork.Outcome :=
  outcome.getD (LungSpec.AgentEnd.noEnd code)

/-- The commit marker carried by `VbmOrchestrator` in DB-only `directPlanSubmit` mode (no git commit is made). -/
def directPlanSubmitCommit : String := "plan_wave"

/-- The commit reported by a `scripts/task` round in `directPlanSubmit` mode: `some directPlanSubmitCommit` on done-type outcomes (so the orchestrator advances without a git commit) and `none` otherwise. -/
def taskCommit (directPlanSubmit : Bool) (outcome : VbmWork.Outcome) (mode : AgentMode) (headBefore head : Option String) : Option String :=
  if directPlanSubmit then
    if LungSpec.AgentEnd.commits outcome.tag then some directPlanSubmitCommit else none
  else
    roundCommit mode headBefore head

/-- The machine's event for a `scripts/task` round: the typed outcome (`taskOutcome`), the commit (`taskCommit` / `roundCommit`), and the round's cost. -/
def taskFinished (code : Nat) (outcome : Option VbmWork.Outcome) (mode : AgentMode) (headBefore head : Option String) (cost : Nat)
    (directPlanSubmit : Bool := false) : Event :=
  let o := taskOutcome code outcome
  .agentFinished o (outcome.bind fun fresh => taskCommit directPlanSubmit fresh mode headBefore head) cost

/-- One step of the copy of the agent's output: `none` when the stream ended (flush and stop); `some nl` for a chunk to write, `nl` saying the file is flushed after it (the chunk starts with a newline: it is read one byte at a time). -/
def pumpStep (bytes : ByteArray) : Option Bool :=
  if bytes.isEmpty then none else some (bytes.get! 0 == 10)

/-! ## Monadic orchestration of `OrchestrateTaskAgent.runPort` -/

/-- Read the worktree's `HEAD` commit through a `git` runner port, trimming whitespace on success and returning `none` on error. -/
def headOfM {m : Type → Type} [Monad m]
    (runGit : String → Array String → m (Except String String))
    (workdir : String) : m (Option String) := do
  match ← runGit workdir revParseHeadArgs with
  | .ok s => pure (some s.trimAscii.toString)
  | .error _ => pure none

/-- Spawn arguments for running the shell command `args` in `cwd` with environment `env`, piping stdout and closing stdin. -/
def taskSpawnArgs (args : Array String) (cwd : String) (env : Array (String × Option String)) : IO.Process.SpawnArgs :=
  { cmd := "sh", args, cwd := some cwd, env, stdout := .piped, stdin := .null }

/-- Monadic orchestration of spawning the task shell command, pumping its stdout to `outFile`, and waiting for its exit code. -/
def runCommandM {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream : Type}
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (childStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → Stream)
    (openAppend : String → m Handle)
    (pumpStream : Stream → Handle → m Unit)
    (waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32)
    (cwd : String) (env : Array (String × Option String))
    (args : Array String) (outFile : String) : m Nat := do
  let child ← spawn (taskSpawnArgs args cwd env)
  let out ← openAppend outFile
  pumpStream (childStdout child) out
  return (← waitChild child).toNat

/-- Monadic byte-by-byte stream copy over typed effect ports: reads one byte at a time, flushes and stops when `pumpStep` returns `none`, and writes each non-empty chunk, flushing when `pumpStep` returns `some true`. -/
partial def pumpM {m : Type → Type} [Monad m]
    (readByte : m ByteArray)
    (writeBytes : ByteArray → m Unit)
    (flush : m Unit) : m Unit := do
  let bytes ← readByte
  match pumpStep bytes with
  | none => flush
  | some nl =>
    writeBytes bytes
    if nl then flush
    pumpM readByte writeBytes flush

/-- Monadic orchestration of spawning the agent shell command (`command launch bin args`), pumping its stdout to `outFile`, and waiting for its exit code. -/
def runProcessM {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream : Type}
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (childStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → Stream)
    (openAppend : String → m Handle)
    (pumpStream : Stream → Handle → m Unit)
    (waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32)
    (launch : Array String) (bin cwd : String) (env : Array (String × Option String))
    (args : Array String) (outFile : String) : m UInt32 := do
  let child ← spawn (taskSpawnArgs (command launch bin args) cwd env)
  let out ← openAppend outFile
  pumpStream (childStdout child) out
  waitChild child

/-- Monadic orchestration of one direct-agent round over typed effect ports:
1. Creates the scratch directory (`createDir`).
2. When `feedbackOf scratch round mode` is `some (p, text)`, writes `p` via `writeFile` and passes `some p`; otherwise passes `none`.
3. Runs the agent (`argsOf prompt journal feedback`) outputting to `outFile scratch`, reads the journal end (`readEnd journal session (some (keyHomeOf scratch))`), and updates the running spend via `roundCost`.
4. Dispatches via `afterEnd`: reports non-commit outcomes directly, or commits on done-type ends and returns `finished cost o r`. -/
def runAgentPortM {m : Type → Type} [Monad m]
    (createDir : String → m Unit)
    (writeFile : String → String → m Unit)
    (runProc : Array String → String → m UInt32)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (getPrev : m Nat)
    (setPrev : Nat → m Unit)
    (commitWork : m (Except String (Option String)))
    (journal scratch prompt : String) (session : Bool)
    (round : Nat) (mode : AgentMode) : m Event := do
  createDir scratch
  let feedback ← match feedbackOf scratch round mode with
    | none => pure none
    | some (p, text) => do writeFile p text; pure (some p)
  let code ← runProc (argsOf prompt journal feedback) (outFile scratch)
  let e ← readEnd journal session (some (keyHomeOf scratch))
  let before ← getPrev
  let (after, cost) := roundCost before e.spent
  setPrev after
  match afterEnd code.toNat e.outcome cost with
  | .error ev => pure ev
  | .ok o =>
    let r ← commitWork
    pure (finished cost o r)

/-- Monadic orchestration of one `scripts/task` round over typed effect ports:
1. Creates the scratch directory (`createDir`).
2. When `feedbackOf scratch round mode` is `some (p, text)`, writes `p` via `writeFile` and passes `some p`; otherwise passes `none`.
3. Reads the worktree's `HEAD` before the round (`headOf`), runs the shell command (`taskCommandArgs command taskId prompt feedback`) outputting to `outFile scratch` (`runTask`), and reads the journal end (`readEnd journal session (some (keyHomeOf scratch))`).
4. Updates the running spend via `roundCost` (`getPrev` / `setPrev`), reads the worktree's `HEAD` after the round (`headOf`), and returns `taskFinished code outcome mode headBefore head cost directPlanSubmit`. -/
def runPortM {m : Type → Type} [Monad m]
    (createDir : String → m Unit)
    (writeFile : String → String → m Unit)
    (headOf : String → m (Option String))
    (runTask : Array String → String → m Nat)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (getPrev : m Nat)
    (setPrev : Nat → m Unit)
    (command : Array String) (workdir journal scratch taskId prompt : String) (session : Bool)
    (round : Nat) (mode : AgentMode) (directPlanSubmit : Bool := false) : m Event := do
  createDir scratch
  let feedback ← match feedbackOf scratch round mode with
    | none => pure none
    | some (p, text) => do writeFile p text; pure (some p)
  let headBefore ← headOf workdir
  let code ← runTask (taskCommandArgs command taskId prompt feedback) (outFile scratch)
  let e ← readEnd journal session (some (keyHomeOf scratch))
  let before ← getPrev
  let (after, cost) := roundCost before e.spent
  setPrev after
  let head ← headOf workdir
  pure (taskFinished code e.outcome mode headBefore head cost directPlanSubmit)

/-- `headOf` hook binding over a `git` runner port with default empty environment (`headOfM`). -/
def headOfGitM {m : Type → Type} [Monad m]
    (git : String → Array String → Array (String × Option String) → m (Except String String))
    (workdir : String) : m (Option String) :=
  headOfM (fun dir args => git dir args #[]) workdir

/-- `runPort` hook binding over process-spawn, file, git, journal-end, and ref ports (`runPortM` + `headOfGitM` + `runCommandM`). -/
def runTaskPortM {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (createDir : System.FilePath → m Unit)
    (writeFile : System.FilePath → String → m Unit)
    (git : String → Array String → Array (String × Option String) → m (Except String String))
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (childStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → Stream)
    (openAppend : String → m Handle)
    (pumpStream : Stream → Handle → m Unit)
    (waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (refGet : Ref → m Nat)
    (refSet : Ref → Nat → m Unit)
    (command : Array String) (cwd : String) (env : Array (String × Option String))
    (workdir journal scratch taskId prompt : String) (session : Bool)
    (prev : Ref) (round : Nat) (mode : AgentMode) (directPlanSubmit : Bool := false) : m Event :=
  runPortM
    (fun dir => createDir dir)
    (fun p text => writeFile p text)
    (headOfGitM git)
    (runCommandM spawn childStdout openAppend pumpStream waitChild cwd env)
    readEnd
    (refGet prev)
    (refSet prev)
    command workdir journal scratch taskId prompt session round mode directPlanSubmit

/-! ## Hook-bundle wiring for `Lung.OrchestrateTaskAgent` -/

/-- Effect callbacks required to wire `Lung.OrchestrateTaskAgent.headOf` and `runPort` without wrapper lambdas in `impl/`. -/
structure TaskAgentHooks (m : Type → Type) (Child : IO.Process.StdioConfig → Type) (Handle Stream Ref : Type) where
  createDir : System.FilePath → m Unit
  writeFile : System.FilePath → String → m Unit
  git : String → Array String → Array (String × Option String) → m (Except String String)
  spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig)
  childStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → Stream
  openAppend : String → m Handle
  pumpStream : Stream → Handle → m Unit
  waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32
  readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End
  refGet : Ref → m Nat
  refSet : Ref → Nat → m Unit

/-- Assemble `TaskAgentHooks` from concrete process/filesystem primitives (`Child.stdout`, `Stream.ofHandle`, `Handle.mk`), keeping `.append` and stream-wrapping lambdas in spec. -/
def mkTaskAgentHooksProcessM {m : Type → Type} {Child : IO.Process.StdioConfig → Type} {RawHandle Handle Stream Ref : Type}
    (createDir : System.FilePath → m Unit)
    (writeFile : System.FilePath → String → m Unit)
    (git : String → Array String → Array (String × Option String) → m (Except String String))
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (childRawStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → RawHandle)
    (streamOfHandle : RawHandle → Stream)
    (openHandle : System.FilePath → IO.FS.Mode → m Handle)
    (pumpStream : Stream → Handle → m Unit)
    (waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (refGet : Ref → m Nat)
    (refSet : Ref → Nat → m Unit) :
    TaskAgentHooks m Child Handle Stream Ref where
  createDir := createDir
  writeFile := writeFile
  git := git
  spawn := spawn
  childStdout := fun child => streamOfHandle (childRawStdout child)
  openAppend := fun p => openHandle ⟨p⟩ .append
  pumpStream := pumpStream
  waitChild := waitChild
  readEnd := readEnd
  refGet := refGet
  refSet := refSet

/-- `headOf` over `TaskAgentHooks`, delegating to `headOfGitM`. -/
def headOfHooksM {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (h : TaskAgentHooks m Child Handle Stream Ref) (workdir : String) : m (Option String) :=
  headOfGitM h.git workdir

/-- `runPort` over `TaskAgentHooks` and `LungSpec.OrchestrateMainRead.AgentSpec`, delegating to `runTaskPortM`, forwarding `sp.isDirectPlanSubmit`. -/
def runTaskAgentHooksM {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (h : TaskAgentHooks m Child Handle Stream Ref) (sp : LungSpec.OrchestrateMainRead.AgentSpec)
    (prev : Ref) (round : Nat) (mode : AgentMode) : m Event :=
  runTaskPortM h.createDir h.writeFile h.git h.spawn h.childStdout h.openAppend h.pumpStream h.waitChild h.readEnd h.refGet h.refSet
    sp.command sp.cwd sp.env sp.workdir sp.journal sp.scratch sp.taskId sp.prompt sp.session prev round mode sp.isDirectPlanSubmit

/-! ## What is proved -/

/-- A first run is given the prompt, alone. -/
theorem argsOf_first (prompt journal : String) : argsOf prompt journal none = #[prompt] := rfl

/-- A resume continues THIS journal, with the feedback file named. -/
theorem argsOf_resume (prompt journal f : String) : argsOf prompt journal (some f) = #["--continue", journal, "--message-file", f] := rfl

/-- A resume's arguments carry the journal and the file verbatim, and not the prompt. -/
theorem argsOf_resume_file (prompt journal f : String) : journal ∈ (argsOf prompt journal (some f)).toList ∧ f ∈ (argsOf prompt journal (some f)).toList := by
  simp [argsOf]

/-- A first `scripts/task` run is given the task id and the prompt. -/
theorem taskArgsOf_first (taskId prompt : String) : taskArgsOf taskId prompt none = #[taskId, prompt] := rfl

/-- A `scripts/task` resume continues the task id with the feedback file named. -/
theorem taskArgsOf_resume (taskId prompt f : String) : taskArgsOf taskId prompt (some f) = #["--continue", taskId, f] := rfl

/-- A `scripts/task` resume's arguments carry the task id and the file verbatim, and not the prompt. -/
theorem taskArgsOf_resume_file (taskId prompt f : String) :
    taskId ∈ (taskArgsOf taskId prompt (some f)).toList ∧ f ∈ (taskArgsOf taskId prompt (some f)).toList := by
  simp [taskArgsOf]

/-- With no binary the launcher prefix is the whole command. -/
theorem argv_noBin (launch args : Array String) : argv launch "" args = launch ++ args := by
  simp [argv]

/-- A binary comes right after the launcher prefix. -/
theorem argv_bin (launch args : Array String) (bin : String) (h : bin.isEmpty = false) : argv launch bin args = launch ++ #[bin] ++ args := by
  simp [argv, h]

/-- The arguments of the agent are the vector's last members, verbatim. -/
theorem argv_args (launch : Array String) (bin : String) (args : Array String) : ∃ pre, (argv launch bin args).toList = pre ++ args.toList :=
  ⟨(launch ++ (if bin.isEmpty then #[] else #[bin])).toList, by simp [argv]⟩

/-- The command is `sh -c 'exec "$@" 2>&1' sh` followed by the vector, which is carried whole. -/
theorem command_eq (launch : Array String) (bin : String) (args : Array String) :
    (command launch bin args).toList = ["-c", "exec \"$@\" 2>&1", "sh"] ++ (argv launch bin args).toList := by
  simp [command]

/-- The launcher prefix is carried verbatim, first in the vector. -/
theorem command_launch (launch : Array String) (bin : String) (args : Array String) :
    ∃ post, (command launch bin args).toList = ["-c", "exec \"$@\" 2>&1", "sh"] ++ launch.toList ++ post :=
  ⟨((if bin.isEmpty then #[] else #[bin]) ++ args).toList, by simp [command, argv]⟩

/-- The arguments are carried verbatim, last in the command. -/
theorem command_args (launch : Array String) (bin : String) (args : Array String) : ∃ pre, (command launch bin args).toList = pre ++ args.toList := by
  obtain ⟨p, h⟩ := argv_args launch bin args
  exact ⟨["-c", "exec \"$@\" 2>&1", "sh"] ++ p, by rw [command_eq, h, List.append_assoc]⟩

/-- A first run writes no feedback file. -/
theorem feedbackOf_first (scratch : String) (round : Nat) : feedbackOf scratch round .first = none := rfl

/-- A resume writes the failure, whole, to a file of its round in the evidence directory. -/
theorem feedbackOf_resume (scratch : String) (round : Nat) (fb : Feedback) : feedbackOf scratch round (.resume fb) = some (feedbackPath scratch round, framed fb) := rfl

/-- The path is the evidence directory, `/feedback-`, the round and `.txt`, each verbatim. -/
theorem feedbackPath_eq (scratch : String) (round : Nat) : feedbackPath scratch round = scratch ++ "/feedback-" ++ toString round ++ ".txt" := by
  simp [feedbackPath, String.append_assoc]
  rfl

/-- The signing key home is the evidence directory followed by `/home`, verbatim. -/
theorem keyHomeOf_eq (scratch : String) : keyHomeOf scratch = scratch ++ "/home" := by
  simp [keyHomeOf]
  rfl

/-- `revParseHeadArgs` asks `git` for `HEAD` with `rev-parse`. -/
theorem revParseHeadArgs_eq : revParseHeadArgs = #["rev-parse", "HEAD"] := rfl

/-- `taskCommandArgs` wraps the launcher prefix and `taskArgsOf` in the shell command, with no separate agent binary. -/
theorem taskCommandArgs_eq (launch : Array String) (taskId prompt : String) (feedback : Option String) :
    taskCommandArgs launch taskId prompt feedback =
      #["-c", "exec \"$@\" 2>&1", "sh"] ++ launch ++ taskArgsOf taskId prompt feedback := by
  simp [taskCommandArgs, command, argv]

/-- `taskCommandArgs` carries the launcher prefix verbatim, first in the vector. -/
theorem taskCommandArgs_launch (launch : Array String) (taskId prompt : String) (feedback : Option String) :
    ∃ post, (taskCommandArgs launch taskId prompt feedback).toList = ["-c", "exec \"$@\" 2>&1", "sh"] ++ launch.toList ++ post :=
  ⟨(taskArgsOf taskId prompt feedback).toList, by simp [taskCommandArgs_eq]⟩

/-- A first `taskCommandArgs` carries the task id and prompt last in the command. -/
theorem taskCommandArgs_first (launch : Array String) (taskId prompt : String) :
    (taskCommandArgs launch taskId prompt none).toList = ["-c", "exec \"$@\" 2>&1", "sh"] ++ launch.toList ++ [taskId, prompt] := by
  simp [taskCommandArgs_eq, taskArgsOf]

/-- A resumed `taskCommandArgs` carries `--continue`, the task id, and the feedback file last in the command. -/
theorem taskCommandArgs_resume (launch : Array String) (taskId prompt f : String) :
    (taskCommandArgs launch taskId prompt (some f)).toList = ["-c", "exec \"$@\" 2>&1", "sh"] ++ launch.toList ++ ["--continue", taskId, f] := by
  simp [taskCommandArgs_eq, taskArgsOf]

/-- The running spend never falls and never loses what the journal reports. -/
theorem roundCost_spent_ge (before spent : Nat) : before ≤ (roundCost before spent).1 ∧ spent ≤ (roundCost before spent).1 := by
  simp only [roundCost]; omega

/-- A journal that spent less than before (a lower bound where a reply went unpriced) costs this round nothing: never a negative, never a wrap. -/
theorem roundCost_cost_zero (before spent : Nat) (h : spent ≤ before) : (roundCost before spent).2 = 0 := by
  simp only [roundCost]; omega

/-- The costs of the rounds add up to the journal's spend: what was spent before plus this round's cost is the spend now. -/
theorem roundCost_add (before spent : Nat) (h : before ≤ spent) : before + (roundCost before spent).2 = spent ∧ (roundCost before spent).1 = spent := by
  simp only [roundCost]; omega

/-- A run that left no end is reported as the typed `noEnd`, with no commit. -/
theorem afterEnd_none (code cost : Nat) : afterEnd code none cost = .error (.agentFinished (LungSpec.AgentEnd.noEnd code) none cost) := rfl

/-- A blocked end is reported as it stands, with no commit. -/
theorem afterEnd_blocked (code cost : Nat) (k : VbmWork.Kind) (r : String) (cs : List VbmWork.Citation) :
    afterEnd code (some (.blocked k r cs)) cost = .error (.agentFinished (.blocked k r cs) none cost) := rfl

/-- A done end is committed. -/
theorem afterEnd_done (code cost : Nat) (cs : List VbmWork.Citation) : afterEnd code (some (.done cs)) cost = .ok (.done cs) := rfl

/-- **Only a done-type end is ever committed.** -/
theorem afterEnd_commit_done (code cost : Nat) (e : Option VbmWork.Outcome) (o : VbmWork.Outcome) (h : afterEnd code e cost = .ok o) :
    o.tag = .done ∨ o.tag = .doneWithAssumptions := by
  unfold afterEnd at h
  cases hp : LungSpec.AgentEnd.planOf code e with
  | report x => rw [hp] at h; simp at h
  | commit x =>
    rw [hp] at h
    have hx : x = o := by simpa using h
    subst hx
    exact LungSpec.AgentEnd.planOf_commit_done code e x hp

/-- A commit that succeeded reports the outcome as it was, with the commit (or none). -/
theorem finished_ok (cost : Nat) (o : VbmWork.Outcome) (c : Option String) : finished cost o (.ok c) = .agentFinished o c cost := rfl

/-- **A commit that failed is a typed `runFailed` and reports no commit.** -/
theorem finished_error (cost : Nat) (o : VbmWork.Outcome) (e : String) :
    ∃ r, finished cost o (.error e) = .agentFinished (.blocked .runFailed r []) none cost := ⟨_, rfl⟩

/-- A `scripts/task` round that left no typed end is reported as `noEnd`. -/
theorem taskOutcome_none (code : Nat) : taskOutcome code none = LungSpec.AgentEnd.noEnd code := rfl

/-- A `scripts/task` round that left a typed end reports it verbatim. -/
theorem taskOutcome_some (code : Nat) (o : VbmWork.Outcome) : taskOutcome code (some o) = o := rfl

/-- Outside `directPlanSubmit` mode, `taskCommit` delegates to `roundCommit`. -/
theorem taskCommit_false (o : VbmWork.Outcome) (mode : AgentMode) (headBefore head : Option String) :
    taskCommit false o mode headBefore head = roundCommit mode headBefore head := rfl

/-- In `directPlanSubmit` mode, `taskCommit` reports `some directPlanSubmitCommit` for done-type outcomes without running git commit. -/
theorem taskCommit_directPlanSubmit_done (o : VbmWork.Outcome) (mode : AgentMode) (headBefore head : Option String)
    (h : LungSpec.AgentEnd.commits o.tag = true) :
    taskCommit true o mode headBefore head = some directPlanSubmitCommit := by
  simp [taskCommit, h]

/-- In `directPlanSubmit` mode, `taskCommit` reports `none` for non-done outcomes (`blocked` / `needsClarification`). -/
theorem taskCommit_directPlanSubmit_nonDone (o : VbmWork.Outcome) (mode : AgentMode) (headBefore head : Option String)
    (h : LungSpec.AgentEnd.commits o.tag = false) :
    taskCommit true o mode headBefore head = none := by
  simp [taskCommit, h]

/-- Without a fresh outcome even an existing branch head is not a delivery. -/
theorem taskFinished_none (code cost : Nat) (mode : AgentMode) (headBefore head : Option String) (plan : Bool) :
    taskFinished code none mode headBefore head cost plan = .agentFinished (LungSpec.AgentEnd.noEnd code) none cost := rfl

/-- A `scripts/task` round with a typed end reports it verbatim with the round's commit and cost. -/
theorem taskFinished_some (code cost : Nat) (o : VbmWork.Outcome) (mode : AgentMode) (headBefore head : Option String) :
    taskFinished code (some o) mode headBefore head cost = .agentFinished o (roundCommit mode headBefore head) cost := rfl

/-- In `directPlanSubmit` mode, `taskFinished` on a done-type outcome reports `some directPlanSubmitCommit` even when git `HEAD` did not move. -/
theorem taskFinished_directPlanSubmit_done (code cost : Nat) (o : VbmWork.Outcome) (mode : AgentMode) (headBefore head : Option String)
    (h : LungSpec.AgentEnd.commits o.tag = true) :
    taskFinished code (some o) mode headBefore head cost true = .agentFinished o (some directPlanSubmitCommit) cost := by
  simp [taskFinished, taskOutcome, taskCommit, h]

/-- The end of the stream stops the copy. -/
theorem pumpStep_empty : pumpStep ByteArray.empty = none := by
  decide

/-- A chunk is written, and flushed exactly when its first byte is a newline. -/
theorem pumpStep_nonempty (b : ByteArray) (h : b.isEmpty = false) : pumpStep b = some (b.get! 0 == 10) := by
  simp [pumpStep, h]

/-- A newline is written and flushed. -/
theorem pumpStep_newline : pumpStep (ByteArray.mk #[10]) = some true := by
  decide

/-- Any other byte is written and not flushed. -/
theorem pumpStep_other : pumpStep (ByteArray.mk #[97]) = some false := by
  decide

/-- On a `.first` round, `runPortM` never writes a feedback file and passes `taskCommandArgs command taskId prompt none` to `runTask`, emitting `taskFinished` with the resulting outcome, commit, and cost. -/
theorem runPortM_first {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDir : String → m Unit)
    (writeFile : String → String → m Unit)
    (headOf : String → m (Option String))
    (runTask : Array String → String → m Nat)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (getPrev : m Nat)
    (setPrev : Nat → m Unit)
    (command : Array String) (workdir journal scratch taskId prompt : String) (session : Bool)
    (round : Nat) (directPlanSubmit : Bool := false) :
    runPortM createDir writeFile headOf runTask readEnd getPrev setPrev
      command workdir journal scratch taskId prompt session round .first directPlanSubmit =
    (do
      createDir scratch
      let headBefore ← headOf workdir
      let code ← runTask (taskCommandArgs command taskId prompt none) (outFile scratch)
      let e ← readEnd journal session (some (keyHomeOf scratch))
      let before ← getPrev
      let (after, cost) := roundCost before e.spent
      setPrev after
      let head ← headOf workdir
      pure (taskFinished code e.outcome .first headBefore head cost directPlanSubmit)) := by
  simp [runPortM, feedbackOf]

/-- On a `.resume fb` round, `runPortM` writes `framed fb` to `feedbackPath scratch round` and passes `some (feedbackPath scratch round)` to `taskCommandArgs`. -/
theorem runPortM_resume {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDir : String → m Unit)
    (writeFile : String → String → m Unit)
    (headOf : String → m (Option String))
    (runTask : Array String → String → m Nat)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (getPrev : m Nat)
    (setPrev : Nat → m Unit)
    (command : Array String) (workdir journal scratch taskId prompt : String) (session : Bool)
    (round : Nat) (fb : Feedback) (directPlanSubmit : Bool := false) :
    runPortM createDir writeFile headOf runTask readEnd getPrev setPrev
      command workdir journal scratch taskId prompt session round (.resume fb) directPlanSubmit =
    (do
      createDir scratch
      writeFile (feedbackPath scratch round) (framed fb)
      let headBefore ← headOf workdir
      let code ← runTask (taskCommandArgs command taskId prompt (some (feedbackPath scratch round))) (outFile scratch)
      let e ← readEnd journal session (some (keyHomeOf scratch))
      let before ← getPrev
      let (after, cost) := roundCost before e.spent
      setPrev after
      let head ← headOf workdir
      pure (taskFinished code e.outcome (.resume fb) headBefore head cost directPlanSubmit)) := by
  simp [runPortM, feedbackOf]

/-- With pure `Id` ports, `runPortM` on a first round returns `taskFinished` with `roundCommit .first headVal headVal` and `(roundCost before endData.spent).2`. -/
theorem runPortM_id_first
    (headVal : Option String) (code before : Nat) (endData : LungSpec.AgentEnd.End)
    (command : Array String) (workdir journal scratch taskId prompt : String) (session : Bool) (round : Nat) :
    runPortM (m := Id) (fun _ => ()) (fun _ _ => ())
      (fun _ => headVal)
      (fun _ _ => code) (fun _ _ _ => endData) (pure before) (fun _ => ())
      command workdir journal scratch taskId prompt session round .first =
    taskFinished code endData.outcome .first headVal headVal (roundCost before endData.spent).2 := by
  rfl

/-- With `StateM` ports tracking `prev`, `runPortM` updates `prev` to `(roundCost before endData.spent).1` and returns `taskFinished` with `(roundCost before endData.spent).2`. -/
theorem runPortM_state_updates_prev
    (headVal : Option String) (code before : Nat) (endData : LungSpec.AgentEnd.End)
    (command : Array String) (workdir journal scratch taskId prompt : String) (session : Bool) (round : Nat) (mode : AgentMode) :
    (runPortM (m := StateM Nat) (fun _ => pure ()) (fun _ _ => pure ())
      (fun _ => pure headVal) (fun _ _ => pure code) (fun _ _ _ => pure endData)
      get set command workdir journal scratch taskId prompt session round mode).run before =
    (taskFinished code endData.outcome mode headVal headVal (roundCost before endData.spent).2,
     (roundCost before endData.spent).1) := by
  cases mode <;> rfl

/-- When `runGit` succeeds with `s`, `headOfM` returns `some s.trimAscii.toString`. -/
theorem headOfM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (runGit : String → Array String → m (Except String String))
    (workdir s : String) (h : runGit workdir revParseHeadArgs = pure (.ok s)) :
    headOfM runGit workdir = pure (some s.trimAscii.toString) := by
  simp [headOfM, h]

/-- When `runGit` fails with `e`, `headOfM` returns `none`. -/
theorem headOfM_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (runGit : String → Array String → m (Except String String))
    (workdir e : String) (h : runGit workdir revParseHeadArgs = pure (.error e)) :
    headOfM runGit workdir = pure none := by
  simp [headOfM, h]

/-- `headOfM` always passes `revParseHeadArgs` to `runGit`. -/
theorem headOfM_args (workdir : String) :
    headOfM (m := Id) (fun _ args => .ok (String.intercalate " " args.toList)) workdir =
      some ("rev-parse HEAD".trimAscii.toString) := by
  rfl

/-- `taskSpawnArgs` uses `cmd := "sh"`, `cwd := some cwd`, `stdout := .piped`, `stdin := .null`, and the given `args` and `env`. -/
theorem taskSpawnArgs_fields (args : Array String) (cwd : String) (env : Array (String × Option String)) :
    (taskSpawnArgs args cwd env).cmd = "sh" ∧
    (taskSpawnArgs args cwd env).args = args ∧
    (taskSpawnArgs args cwd env).cwd = some cwd ∧
    (taskSpawnArgs args cwd env).env = env ∧
    (taskSpawnArgs args cwd env).stdout = .piped ∧
    (taskSpawnArgs args cwd env).stdin = .null :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `runCommandM` spawns `taskSpawnArgs args cwd env`, opens `outFile`, pumps `child.stdout` into it, and returns `(← waitChild child).toNat`. -/
theorem runCommandM_eq {m : Type → Type} [Monad m] [LawfulMonad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream : Type}
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (childStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → Stream)
    (openAppend : String → m Handle)
    (pumpStream : Stream → Handle → m Unit)
    (waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32)
    (cwd : String) (env : Array (String × Option String))
    (args : Array String) (outFile : String) :
    runCommandM spawn childStdout openAppend pumpStream waitChild cwd env args outFile = (do
      let child ← spawn (taskSpawnArgs args cwd env)
      let out ← openAppend outFile
      pumpStream (childStdout child) out
      return (← waitChild child).toNat) :=
  rfl

/-- With pure `Id` ports, `runCommandM` returns `exitCode.toNat`. -/
theorem runCommandM_exitCode
    (cwd : String) (env : Array (String × Option String))
    (args : Array String) (outFile : String) (exitCode : UInt32) :
    runCommandM (m := Id) (Child := fun _ => Unit) (Handle := Unit) (Stream := Unit)
      (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ()) (fun _ => exitCode)
      cwd env args outFile = exitCode.toNat :=
  rfl

/-- `runProcessM` spawns `taskSpawnArgs (command launch bin args) cwd env`, opens `outFile`, pumps `child.stdout` into it, and returns `← waitChild child`. -/
theorem runProcessM_eq {m : Type → Type} [Monad m] [LawfulMonad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream : Type}
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (childStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → Stream)
    (openAppend : String → m Handle)
    (pumpStream : Stream → Handle → m Unit)
    (waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32)
    (launch : Array String) (bin cwd : String) (env : Array (String × Option String))
    (args : Array String) (outFile : String) :
    runProcessM spawn childStdout openAppend pumpStream waitChild launch bin cwd env args outFile = (do
      let child ← spawn (taskSpawnArgs (command launch bin args) cwd env)
      let out ← openAppend outFile
      pumpStream (childStdout child) out
      waitChild child) :=
  rfl

/-- With pure `Id` ports, `runProcessM` returns `exitCode`. -/
theorem runProcessM_exitCode
    (launch : Array String) (bin cwd : String) (env : Array (String × Option String))
    (args : Array String) (outFile : String) (exitCode : UInt32) :
    runProcessM (m := Id) (Child := fun _ => Unit) (Handle := Unit) (Stream := Unit)
      (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ()) (fun _ => exitCode)
      launch bin cwd env args outFile = exitCode :=
  rfl

/-- `runAgentPortM` on a `.first` round never writes a feedback file and passes `argsOf prompt journal none` to `runProc`. -/
theorem runAgentPortM_first {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDir : String → m Unit)
    (writeFile : String → String → m Unit)
    (runProc : Array String → String → m UInt32)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (getPrev : m Nat)
    (setPrev : Nat → m Unit)
    (commitWork : m (Except String (Option String)))
    (journal scratch prompt : String) (session : Bool) (round : Nat) :
    runAgentPortM createDir writeFile runProc readEnd getPrev setPrev commitWork
      journal scratch prompt session round .first =
    (do
      createDir scratch
      let code ← runProc (argsOf prompt journal none) (outFile scratch)
      let e ← readEnd journal session (some (keyHomeOf scratch))
      let before ← getPrev
      let (after, cost) := roundCost before e.spent
      setPrev after
      match afterEnd code.toNat e.outcome cost with
      | .error ev => pure ev
      | .ok o =>
        let r ← commitWork
        pure (finished cost o r)) := by
  simp [runAgentPortM, feedbackOf]

/-- `runAgentPortM` on a `.resume fb` round writes `framed fb` to `feedbackPath scratch round` and passes `argsOf prompt journal (some (feedbackPath scratch round))` to `runProc`. -/
theorem runAgentPortM_resume {m : Type → Type} [Monad m] [LawfulMonad m]
    (createDir : String → m Unit)
    (writeFile : String → String → m Unit)
    (runProc : Array String → String → m UInt32)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (getPrev : m Nat)
    (setPrev : Nat → m Unit)
    (commitWork : m (Except String (Option String)))
    (journal scratch prompt : String) (session : Bool) (round : Nat) (fb : Feedback) :
    runAgentPortM createDir writeFile runProc readEnd getPrev setPrev commitWork
      journal scratch prompt session round (.resume fb) =
    (do
      createDir scratch
      writeFile (feedbackPath scratch round) (framed fb)
      let code ← runProc (argsOf prompt journal (some (feedbackPath scratch round))) (outFile scratch)
      let e ← readEnd journal session (some (keyHomeOf scratch))
      let before ← getPrev
      let (after, cost) := roundCost before e.spent
      setPrev after
      match afterEnd code.toNat e.outcome cost with
      | .error ev => pure ev
      | .ok o =>
        let r ← commitWork
        pure (finished cost o r)) := by
  simp [runAgentPortM, feedbackOf]

/-- With `StateM` ports, when `afterEnd` returns `.error ev`, `runAgentPortM` updates `prev` via `roundCost` and returns `ev` without invoking `commitWork`. -/
theorem runAgentPortM_error_noCommit
    (code : UInt32) (before : Nat) (endData : LungSpec.AgentEnd.End)
    (commitRes : Except String (Option String))
    (journal scratch prompt : String) (session : Bool) (round : Nat) (mode : AgentMode)
    (ev : Event)
    (hErr : afterEnd code.toNat endData.outcome (roundCost before endData.spent).2 = .error ev) :
    (runAgentPortM (m := StateM Nat) (fun _ => pure ()) (fun _ _ => pure ())
      (fun _ _ => pure code) (fun _ _ _ => pure endData)
      get set (pure commitRes) journal scratch prompt session round mode).run before =
    (ev, (roundCost before endData.spent).1) := by
  cases mode <;>
    (simp only [runAgentPortM, feedbackOf, StateT.run, StateT.bind, StateT.pure, get, MonadState.get, getThe, MonadStateOf.get, StateT.get, set, pure, bind, StateT.set]
     rw [hErr]; rfl)

/-- With `StateM` ports, when `afterEnd` returns `.ok o`, `runAgentPortM` updates `prev` via `roundCost` and returns `finished (roundCost before endData.spent).2 o commitRes`. -/
theorem runAgentPortM_ok_commits
    (code : UInt32) (before : Nat) (endData : LungSpec.AgentEnd.End)
    (commitRes : Except String (Option String))
    (journal scratch prompt : String) (session : Bool) (round : Nat) (mode : AgentMode)
    (o : VbmWork.Outcome)
    (hOk : afterEnd code.toNat endData.outcome (roundCost before endData.spent).2 = .ok o) :
    (runAgentPortM (m := StateM Nat) (fun _ => pure ()) (fun _ _ => pure ())
      (fun _ _ => pure code) (fun _ _ _ => pure endData)
      get set (pure commitRes) journal scratch prompt session round mode).run before =
    (finished (roundCost before endData.spent).2 o commitRes, (roundCost before endData.spent).1) := by
  cases mode <;>
    (simp only [runAgentPortM, feedbackOf, StateT.run, StateT.bind, StateT.pure, get, MonadState.get, getThe, MonadStateOf.get, StateT.get, set, pure, bind, StateT.set]
     rw [hOk]; rfl)

/-- `headOfGitM` delegates to `headOfM` with an empty environment array `#[]`. -/
theorem headOfGitM_eq {m : Type → Type} [Monad m]
    (git : String → Array String → Array (String × Option String) → m (Except String String))
    (workdir : String) :
    headOfGitM git workdir = headOfM (fun dir args => git dir args #[]) workdir := rfl

/-- When `git` succeeds with `s`, `headOfGitM` returns `some s.trimAscii.toString`. -/
theorem headOfGitM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (git : String → Array String → Array (String × Option String) → m (Except String String))
    (workdir s : String) (h : git workdir revParseHeadArgs #[] = pure (.ok s)) :
    headOfGitM git workdir = pure (some s.trimAscii.toString) :=
  headOfM_ok (fun dir args => git dir args #[]) workdir s h

/-- When `git` fails with `e`, `headOfGitM` returns `none`. -/
theorem headOfGitM_error {m : Type → Type} [Monad m] [LawfulMonad m]
    (git : String → Array String → Array (String × Option String) → m (Except String String))
    (workdir e : String) (h : git workdir revParseHeadArgs #[] = pure (.error e)) :
    headOfGitM git workdir = pure none :=
  headOfM_error (fun dir args => git dir args #[]) workdir e h

/-- `runTaskPortM` delegates to `runPortM` with `headOfGitM` and `runCommandM`. -/
theorem runTaskPortM_eq {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (createDir : System.FilePath → m Unit)
    (writeFile : System.FilePath → String → m Unit)
    (git : String → Array String → Array (String × Option String) → m (Except String String))
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (childStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → Stream)
    (openAppend : String → m Handle)
    (pumpStream : Stream → Handle → m Unit)
    (waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (refGet : Ref → m Nat)
    (refSet : Ref → Nat → m Unit)
    (command : Array String) (cwd : String) (env : Array (String × Option String))
    (workdir journal scratch taskId prompt : String) (session : Bool)
    (prev : Ref) (round : Nat) (mode : AgentMode) :
    runTaskPortM createDir writeFile git spawn childStdout openAppend pumpStream waitChild readEnd refGet refSet
      command cwd env workdir journal scratch taskId prompt session prev round mode =
    runPortM (fun dir => createDir dir) (fun p text => writeFile p text) (headOfGitM git)
      (runCommandM spawn childStdout openAppend pumpStream waitChild cwd env)
      readEnd (refGet prev) (refSet prev)
      command workdir journal scratch taskId prompt session round mode := rfl

/-- On a `.first` round, `runTaskPortM` never writes a feedback file and passes `taskCommandArgs command taskId prompt none` to `runCommandM`, returning `taskFinished` with `roundCommit .first`. -/
theorem runTaskPortM_first {m : Type → Type} [Monad m] [LawfulMonad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (createDir : System.FilePath → m Unit)
    (writeFile : System.FilePath → String → m Unit)
    (git : String → Array String → Array (String × Option String) → m (Except String String))
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (childStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → Stream)
    (openAppend : String → m Handle)
    (pumpStream : Stream → Handle → m Unit)
    (waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (refGet : Ref → m Nat)
    (refSet : Ref → Nat → m Unit)
    (command : Array String) (cwd : String) (env : Array (String × Option String))
    (workdir journal scratch taskId prompt : String) (session : Bool)
    (prev : Ref) (round : Nat) :
    runTaskPortM createDir writeFile git spawn childStdout openAppend pumpStream waitChild readEnd refGet refSet
      command cwd env workdir journal scratch taskId prompt session prev round .first =
    (do
      createDir scratch
      let headBefore ← headOfGitM git workdir
      let code ← runCommandM spawn childStdout openAppend pumpStream waitChild cwd env (taskCommandArgs command taskId prompt none) (outFile scratch)
      let e ← readEnd journal session (some (keyHomeOf scratch))
      let before ← refGet prev
      let (after, cost) := roundCost before e.spent
      refSet prev after
      let head ← headOfGitM git workdir
      pure (taskFinished code e.outcome .first headBefore head cost)) :=
  runPortM_first (fun dir => createDir dir) (fun p text => writeFile p text) (headOfGitM git)
    (runCommandM spawn childStdout openAppend pumpStream waitChild cwd env)
    readEnd (refGet prev) (refSet prev)
    command workdir journal scratch taskId prompt session round

/-- With `StateM` ports tracking `prev`, `runTaskPortM` updates `prev` to `(roundCost before endData.spent).1` and returns `taskFinished` with `(roundCost before endData.spent).2`. -/
theorem runTaskPortM_state_updates_prev
    (headVal : String) (exitCode : UInt32) (before : Nat) (endData : LungSpec.AgentEnd.End)
    (command : Array String) (cwd : String) (env : Array (String × Option String))
    (workdir journal scratch taskId prompt : String) (session : Bool) (round : Nat) (mode : AgentMode) :
    (runTaskPortM (m := StateM Nat) (Child := fun _ => Unit) (Handle := Unit) (Stream := Unit) (Ref := Unit)
      (fun _ => pure ()) (fun _ _ => pure ())
      (fun _ _ _ => pure (.ok headVal))
      (fun _ => pure ()) (fun _ => ()) (fun _ => pure ()) (fun _ _ => pure ()) (fun _ => pure exitCode)
      (fun _ _ _ => pure endData) (fun _ => get) (fun _ n => set n)
      command cwd env workdir journal scratch taskId prompt session () round mode).run before =
    (taskFinished exitCode.toNat endData.outcome mode (some headVal.trimAscii.toString) (some headVal.trimAscii.toString) (roundCost before endData.spent).2,
     (roundCost before endData.spent).1) := by
  cases mode <;> simp [runTaskPortM, headOfGitM, runCommandM, runPortM, feedbackOf, headOfM, StateT.run, StateT.bind, StateT.pure, get, MonadState.get, getThe, MonadStateOf.get, StateT.get, set, pure, bind, StateT.set]

/-- `mkTaskAgentHooksProcessM` wraps `childRawStdout` with `streamOfHandle` and opens files in `.append` mode. -/
theorem mkTaskAgentHooksProcessM_adapters {m : Type → Type} {Child : IO.Process.StdioConfig → Type} {RawHandle Handle Stream Ref : Type}
    (createDir : System.FilePath → m Unit)
    (writeFile : System.FilePath → String → m Unit)
    (git : String → Array String → Array (String × Option String) → m (Except String String))
    (spawn : (sa : IO.Process.SpawnArgs) → m (Child sa.toStdioConfig))
    (childRawStdout : Child { stdin := .null, stdout := .piped, stderr := .inherit } → RawHandle)
    (streamOfHandle : RawHandle → Stream)
    (openHandle : System.FilePath → IO.FS.Mode → m Handle)
    (pumpStream : Stream → Handle → m Unit)
    (waitChild : Child { stdin := .null, stdout := .piped, stderr := .inherit } → m UInt32)
    (readEnd : String → Bool → Option String → m LungSpec.AgentEnd.End)
    (refGet : Ref → m Nat)
    (refSet : Ref → Nat → m Unit)
    (child : Child { stdin := .null, stdout := .piped, stderr := .inherit }) (p : String) :
    let h := mkTaskAgentHooksProcessM createDir writeFile git spawn childRawStdout streamOfHandle openHandle pumpStream waitChild readEnd refGet refSet
    h.childStdout child = streamOfHandle (childRawStdout child) ∧
    h.openAppend p = openHandle ⟨p⟩ .append :=
  ⟨rfl, rfl⟩

/-- `headOfHooksM` delegates to `headOfGitM h.git`. -/
theorem headOfHooksM_eq {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (h : TaskAgentHooks m Child Handle Stream Ref) (workdir : String) :
    headOfHooksM h workdir = headOfGitM h.git workdir := rfl

/-- When `h.git` succeeds with `s`, `headOfHooksM` returns `some s.trimAscii.toString`. -/
theorem headOfHooksM_ok {m : Type → Type} [Monad m] [LawfulMonad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (h : TaskAgentHooks m Child Handle Stream Ref) (workdir s : String)
    (hOk : h.git workdir revParseHeadArgs #[] = pure (.ok s)) :
    headOfHooksM h workdir = pure (some s.trimAscii.toString) :=
  headOfGitM_ok h.git workdir s hOk

/-- When `h.git` fails with `e`, `headOfHooksM` returns `none`. -/
theorem headOfHooksM_error {m : Type → Type} [Monad m] [LawfulMonad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (h : TaskAgentHooks m Child Handle Stream Ref) (workdir e : String)
    (hErr : h.git workdir revParseHeadArgs #[] = pure (.error e)) :
    headOfHooksM h workdir = pure none :=
  headOfGitM_error h.git workdir e hErr

/-- `runTaskAgentHooksM` delegates to `runTaskPortM` with the hook bundle's callbacks and `sp`'s fields. -/
theorem runTaskAgentHooksM_eq {m : Type → Type} [Monad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (h : TaskAgentHooks m Child Handle Stream Ref) (sp : LungSpec.OrchestrateMainRead.AgentSpec)
    (prev : Ref) (round : Nat) (mode : AgentMode) :
    runTaskAgentHooksM h sp prev round mode =
      runTaskPortM h.createDir h.writeFile h.git h.spawn h.childStdout h.openAppend h.pumpStream h.waitChild h.readEnd h.refGet h.refSet
        sp.command sp.cwd sp.env sp.workdir sp.journal sp.scratch sp.taskId sp.prompt sp.session prev round mode sp.isDirectPlanSubmit := rfl

/-- On a `.first` round, `runTaskAgentHooksM` never writes a feedback file and passes `taskCommandArgs sp.command sp.taskId sp.prompt none` to `runCommandM`. -/
theorem runTaskAgentHooksM_first {m : Type → Type} [Monad m] [LawfulMonad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (h : TaskAgentHooks m Child Handle Stream Ref) (sp : LungSpec.OrchestrateMainRead.AgentSpec)
    (prev : Ref) (round : Nat) :
    runTaskAgentHooksM h sp prev round .first =
      (do
        h.createDir sp.scratch
        let headBefore ← headOfGitM h.git sp.workdir
        let code ← runCommandM h.spawn h.childStdout h.openAppend h.pumpStream h.waitChild sp.cwd sp.env
          (taskCommandArgs sp.command sp.taskId sp.prompt none) (outFile sp.scratch)
        let e ← h.readEnd sp.journal sp.session (some (keyHomeOf sp.scratch))
        let before ← h.refGet prev
        let (after, cost) := roundCost before e.spent
        h.refSet prev after
        let head ← headOfGitM h.git sp.workdir
        pure (taskFinished code e.outcome .first headBefore head cost sp.isDirectPlanSubmit)) := by
  simpa [runTaskAgentHooksM, runTaskPortM] using
    runPortM_first (fun dir => h.createDir dir) (fun p text => h.writeFile p text) (headOfGitM h.git)
      (runCommandM h.spawn h.childStdout h.openAppend h.pumpStream h.waitChild sp.cwd sp.env)
      h.readEnd (h.refGet prev) (h.refSet prev)
      sp.command sp.workdir sp.journal sp.scratch sp.taskId sp.prompt sp.session round sp.isDirectPlanSubmit

/-- On a `.resume fb` round, `runTaskAgentHooksM` writes `framed fb` to `feedbackPath sp.scratch round` and passes `some (feedbackPath sp.scratch round)` to `taskCommandArgs`. -/
theorem runTaskAgentHooksM_resume {m : Type → Type} [Monad m] [LawfulMonad m] {Child : IO.Process.StdioConfig → Type} {Handle Stream Ref : Type}
    (h : TaskAgentHooks m Child Handle Stream Ref) (sp : LungSpec.OrchestrateMainRead.AgentSpec)
    (prev : Ref) (round : Nat) (fb : Feedback) :
    runTaskAgentHooksM h sp prev round (.resume fb) =
      (do
        h.createDir sp.scratch
        h.writeFile (feedbackPath sp.scratch round) (framed fb)
        let headBefore ← headOfGitM h.git sp.workdir
        let code ← runCommandM h.spawn h.childStdout h.openAppend h.pumpStream h.waitChild sp.cwd sp.env
          (taskCommandArgs sp.command sp.taskId sp.prompt (some (feedbackPath sp.scratch round))) (outFile sp.scratch)
        let e ← h.readEnd sp.journal sp.session (some (keyHomeOf sp.scratch))
        let before ← h.refGet prev
        let (after, cost) := roundCost before e.spent
        h.refSet prev after
        let head ← headOfGitM h.git sp.workdir
        pure (taskFinished code e.outcome (.resume fb) headBefore head cost sp.isDirectPlanSubmit)) := by
  simpa [runTaskAgentHooksM, runTaskPortM] using
    runPortM_resume (fun dir => h.createDir dir) (fun p text => h.writeFile p text) (headOfGitM h.git)
      (runCommandM h.spawn h.childStdout h.openAppend h.pumpStream h.waitChild sp.cwd sp.env)
      h.readEnd (h.refGet prev) (h.refSet prev)
      sp.command sp.workdir sp.journal sp.scratch sp.taskId sp.prompt sp.session round fb sp.isDirectPlanSubmit

/-- With `StateM Nat` ports tracking `prev`, `runTaskAgentHooksM` updates `prev` to `(roundCost before endData.spent).1` and returns `taskFinished` with `(roundCost before endData.spent).2`. -/
theorem runTaskAgentHooksM_state_updates_prev
    (headVal : String) (exitCode : UInt32) (before : Nat) (endData : LungSpec.AgentEnd.End)
    (sp : LungSpec.OrchestrateMainRead.AgentSpec) (round : Nat) (mode : AgentMode) :
    (runTaskAgentHooksM
      (mkTaskAgentHooksProcessM (m := StateM Nat) (Child := fun _ => Unit) (RawHandle := Unit) (Handle := Unit) (Stream := Unit) (Ref := Unit)
        (fun _ => pure ()) (fun _ _ => pure ())
        (fun _ _ _ => pure (.ok headVal))
        (fun _ => pure ()) (fun _ => ()) (fun _ => ()) (fun _ _ => pure ()) (fun _ _ => pure ()) (fun _ => pure exitCode)
        (fun _ _ _ => pure endData) (fun _ => get) (fun _ n => set n))
      sp () round mode).run before =
    (taskFinished exitCode.toNat endData.outcome mode (some headVal.trimAscii.toString) (some headVal.trimAscii.toString) (roundCost before endData.spent).2 sp.isDirectPlanSubmit,
     (roundCost before endData.spent).1) := by
  cases mode <;> simp [runTaskAgentHooksM, runTaskPortM, headOfGitM, runCommandM, runPortM, feedbackOf, headOfM,
    mkTaskAgentHooksProcessM, StateT.run, StateT.bind, StateT.pure, get, MonadState.get, getThe, MonadStateOf.get,
    StateT.get, set, pure, bind, StateT.set]

/-! ### Non-vacuity: concrete cases -/

example : argsOf "p" "j" none = #["p"] := rfl
example : argsOf "p" "j" (some "/s/f") = #["--continue", "j", "--message-file", "/s/f"] := rfl
example : taskArgsOf "t-1" "p" none = #["t-1", "p"] := rfl
example : taskArgsOf "t-1" "p" (some "/s/f") = #["--continue", "t-1", "/s/f"] := rfl
example : keyHomeOf "/s" = "/s/home" := rfl
example : revParseHeadArgs = #["rev-parse", "HEAD"] := rfl
example : taskCommandArgs #["scripts/task"] "t-1" "p" none = #["-c", "exec \"$@\" 2>&1", "sh", "scripts/task", "t-1", "p"] := by decide
example : taskCommandArgs #["scripts/task"] "t-1" "p" (some "/s/f") = #["-c", "exec \"$@\" 2>&1", "sh", "scripts/task", "--continue", "t-1", "/s/f"] := by decide
example : taskOutcome 137 none = LungSpec.AgentEnd.noEnd 137 := rfl
example : taskOutcome 0 (some (.done [])) = .done [] := rfl
example : taskFinished 0 (some (.done [])) .first (some "a") (some "b") 5 = .agentFinished (.done []) (some "b") 5 := rfl
example : argv #["doppler", "run"] "agent" #["p"] = #["doppler", "run", "agent", "p"] := by decide
example : argv #["scripts/task"] "" #["id", "p"] = #["scripts/task", "id", "p"] := by decide
example : command #[] "a" #["p"] = #["-c", "exec \"$@\" 2>&1", "sh", "a", "p"] := by decide
example : feedbackOf "/s" 2 (.resume (.checks "boom")) = some ("/s/feedback-2.txt", framed (.checks "boom")) := rfl
example : feedbackOf "/s" 2 .first = none := rfl
example : roundCost 12 12 = (12, 0) ∧ roundCost 12 15 = (15, 3) ∧ roundCost 12 9 = (12, 0) := by decide
example : (match afterEnd 0 (some (.done [])) 4 with | .ok _ => true | .error _ => false) = true := rfl
example : (match afterEnd 0 (some (.blocked .budget "spent" [])) 4 with | .ok _ => false | .error _ => true) = true := rfl
example : (match afterEnd 137 none 0 with | .ok _ => false | .error _ => true) = true := rfl
example : (match finished 3 (.done []) (.error "git failed") with | .agentFinished (.blocked .runFailed _ _) none 3 => true | _ => false) = true := rfl
example : headOfM (m := Id) (fun _ _ => .ok "abc123\n") "/wt" = some ("abc123\n".trimAscii.toString) := rfl
example : headOfM (m := Id) (fun _ _ => .error "no git") "/wt" = none := rfl
example : (taskSpawnArgs #["-c", "true"] "/wt" #[]).cmd = "sh" ∧ (taskSpawnArgs #["-c", "true"] "/wt" #[]).cwd = some "/wt" := ⟨rfl, rfl⟩
example : runCommandM (m := Id) (Child := fun _ => Unit) (Handle := Unit) (Stream := Unit) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ()) (fun _ => 7) "/wt" #[] #[] "out" = 7 := rfl
example : runProcessM (m := Id) (Child := fun _ => Unit) (Handle := Unit) (Stream := Unit) (fun _ => ()) (fun _ => ()) (fun _ => ()) (fun _ _ => ()) (fun _ => (7 : UInt32)) #[] "a" "/wt" #[] #[] "out" = (7 : UInt32) := rfl
example : (runAgentPortM (m := StateM Nat) (fun _ => pure ()) (fun _ _ => pure ()) (fun _ _ => pure (0 : UInt32)) (fun _ _ _ => pure ⟨some (.done []), 15, true⟩) get set (pure (.ok (some "sha1"))) "j" "/s" "p" true 1 .first).run 12 = (.agentFinished (.done []) (some "sha1") 3, 15) := rfl
example : (runAgentPortM (m := StateM Nat) (fun _ => pure ()) (fun _ _ => pure ()) (fun _ _ => pure (137 : UInt32)) (fun _ _ _ => pure ⟨none, 5, true⟩) get set (pure (.ok (some "sha1"))) "j" "/s" "p" true 1 .first).run 2 = (.agentFinished (LungSpec.AgentEnd.noEnd 137) none 3, 5) := rfl
example : pumpM (m := Id) ByteArray.empty (fun _ => ()) () = () := rfl
example : headOfGitM (m := Id) (fun _ _ _ => .ok "abc123\n") "/wt" = some ("abc123\n".trimAscii.toString) := rfl
example : headOfGitM (m := Id) (fun _ _ _ => .error "no git") "/wt" = none := rfl
example : (runTaskPortM (m := StateM Nat) (Child := fun _ => Unit) (Handle := Unit) (Stream := Unit) (Ref := Unit)
    (fun _ => pure ()) (fun _ _ => pure ())
    (fun _ _ _ => pure (.ok "sha1\n"))
    (fun _ => pure ()) (fun _ => ()) (fun _ => pure ()) (fun _ _ => pure ()) (fun _ => pure (0 : UInt32))
    (fun _ _ _ => pure ⟨some (.done []), 15, true⟩) (fun _ => get) (fun _ n => set n)
    #["scripts/task"] "/wt" #[] "/wt" "j" "/s" "t-1" "p" true () 1 .first).run 12 =
  (.agentFinished (.done []) none 3, 15) := by
  simp [runTaskPortM, headOfGitM, runCommandM, runPortM, feedbackOf, headOfM, StateT.run, StateT.bind, StateT.pure, get, MonadState.get, getThe, MonadStateOf.get, StateT.get, set, pure, bind, StateT.set, taskFinished, taskOutcome, taskCommit, roundCommit, roundCost]

private def sampleTaskAgentHooks (headVal : String) :
    TaskAgentHooks (StateM Nat) (fun _ => Unit) Unit Unit Unit :=
  mkTaskAgentHooksProcessM
    (fun _ => pure ()) (fun _ _ => pure ())
    (fun _ _ _ => pure (.ok headVal))
    (fun _ => pure ()) (fun _ => ()) (fun _ => ()) (fun _ _ => pure ()) (fun _ _ => pure ()) (fun _ => pure (0 : UInt32))
    (fun _ _ _ => pure ⟨some (.done []), 15, true⟩) (fun _ => get) (fun _ n => set n)

private def sampleAgentSpec : LungSpec.OrchestrateMainRead.AgentSpec :=
  { command := #["scripts/task"], cwd := "/wt", env := #[], workdir := "/wt", journal := "j", scratch := "/s", taskId := "t-1", prompt := "p", session := true }

example : (headOfHooksM (sampleTaskAgentHooks "abc123\n") "/wt").run' 0 = some ("abc123\n".trimAscii.toString) := rfl
example : (runTaskAgentHooksM (sampleTaskAgentHooks "sha1\n") sampleAgentSpec () 1 .first).run 12 =
    (.agentFinished (.done []) none 3, 15) := by
  simp [sampleAgentSpec, LungSpec.OrchestrateMainRead.AgentSpec.isDirectPlanSubmit, sampleTaskAgentHooks, mkTaskAgentHooksProcessM, runTaskAgentHooksM, runTaskPortM, headOfGitM, runCommandM, runPortM, feedbackOf, headOfM, StateT.run, StateT.bind, StateT.pure, get, MonadState.get, getThe, MonadStateOf.get, StateT.get, set, pure, bind, StateT.set, taskFinished, taskOutcome, taskCommit, roundCommit, roundCost]
example : (runTaskAgentHooksM (sampleTaskAgentHooks "sha1\n") sampleAgentSpec () 2 (.resume (.checks "boom"))).run 12 =
    (.agentFinished (.done []) (some "sha1\n".trimAscii.toString) 3, 15) := by
  simp [sampleAgentSpec, LungSpec.OrchestrateMainRead.AgentSpec.isDirectPlanSubmit, sampleTaskAgentHooks, mkTaskAgentHooksProcessM, runTaskAgentHooksM, runTaskPortM, headOfGitM, runCommandM, runPortM, feedbackOf, headOfM, StateT.run, StateT.bind, StateT.pure, get, MonadState.get, getThe, MonadStateOf.get, StateT.get, set, pure, bind, StateT.set, taskFinished, taskOutcome, taskCommit, roundCommit, roundCost]

private def sampleDirectPlanSpec : LungSpec.OrchestrateMainRead.AgentSpec :=
  { sampleAgentSpec with taskKind := some "plan_wave", directPlanSubmit := true }

example : taskCommit true (.done []) .first (some "a") (some "a") = some directPlanSubmitCommit := by decide
example : taskCommit true (.blocked .budget "spent" []) .first (some "a") (some "a") = none := by decide
example : (runTaskAgentHooksM (sampleTaskAgentHooks "sha1\n") sampleDirectPlanSpec () 1 .first).run 12 =
    (.agentFinished (.done []) (some directPlanSubmitCommit) 3, 15) := by
  simp [sampleDirectPlanSpec, sampleAgentSpec, LungSpec.OrchestrateMainRead.AgentSpec.isDirectPlanSubmit, LungSpec.AgentEnd.commits, VbmWork.Outcome.tag, sampleTaskAgentHooks, mkTaskAgentHooksProcessM, runTaskAgentHooksM, runTaskPortM, headOfGitM, runCommandM, runPortM, feedbackOf, headOfM, StateT.run, StateT.bind, StateT.pure, get, MonadState.get, getThe, MonadStateOf.get, StateT.get, set, pure, bind, StateT.set, taskFinished, taskOutcome, taskCommit, roundCost]

/-! ## IO-specialized hook-bundle assembly and wrappers (`ioTaskAgentHooks`, `ioHeadOf`, `ioRunTaskAgent`) -/

/-- Assemble `TaskAgentHooks` in `IO` from the task agent's `git`, `pumpStream`, and `readEnd` callbacks,
keeping all `IO.FS`, `IO.Process`, and `ST.Ref` wiring in `LungSpec.OrchestrateAgentRead`. -/
def ioTaskAgentHooks
    (git : String → Array String → Array (String × Option String) → IO (Except String String))
    (pumpStream : IO.FS.Stream → IO.FS.Handle → IO Unit)
    (readEnd : String → Bool → Option String → IO LungSpec.AgentEnd.End) :
    TaskAgentHooks IO IO.Process.Child IO.FS.Handle IO.FS.Stream (IO.Ref Nat) :=
  mkTaskAgentHooksProcessM
    IO.FS.createDirAll
    IO.FS.writeFile
    git
    IO.Process.spawn
    IO.Process.Child.stdout
    IO.FS.Stream.ofHandle
    IO.FS.Handle.mk
    pumpStream
    IO.Process.Child.wait
    readEnd
    ST.Ref.get
    ST.Ref.set

/-- `headOf` in `IO` over `ioTaskAgentHooks`. -/
def ioHeadOf
    (git : String → Array String → Array (String × Option String) → IO (Except String String))
    (pumpStream : IO.FS.Stream → IO.FS.Handle → IO Unit)
    (readEnd : String → Bool → Option String → IO LungSpec.AgentEnd.End)
    (workdir : String) : IO (Option String) :=
  headOfHooksM (ioTaskAgentHooks git pumpStream readEnd) workdir

/-- `runPort` in `IO` over `ioTaskAgentHooks` and `LungSpec.OrchestrateMainRead.AgentSpec`. -/
def ioRunTaskAgent
    (git : String → Array String → Array (String × Option String) → IO (Except String String))
    (pumpStream : IO.FS.Stream → IO.FS.Handle → IO Unit)
    (readEnd : String → Bool → Option String → IO LungSpec.AgentEnd.End)
    (sp : LungSpec.OrchestrateMainRead.AgentSpec)
    (prev : IO.Ref Nat) (round : Nat) (mode : AgentMode) : IO Event :=
  runTaskAgentHooksM (ioTaskAgentHooks git pumpStream readEnd) sp prev round mode

/-- `ioTaskAgentHooks` is `mkTaskAgentHooksProcessM` specialized to `IO`, `IO.FS`, `IO.Process`, and `ST.Ref`. -/
theorem ioTaskAgentHooks_eq
    (git : String → Array String → Array (String × Option String) → IO (Except String String))
    (pumpStream : IO.FS.Stream → IO.FS.Handle → IO Unit)
    (readEnd : String → Bool → Option String → IO LungSpec.AgentEnd.End) :
    ioTaskAgentHooks git pumpStream readEnd =
      mkTaskAgentHooksProcessM
        IO.FS.createDirAll
        IO.FS.writeFile
        git
        IO.Process.spawn
        IO.Process.Child.stdout
        IO.FS.Stream.ofHandle
        IO.FS.Handle.mk
        pumpStream
        IO.Process.Child.wait
        readEnd
        ST.Ref.get
        ST.Ref.set := rfl

/-- `ioHeadOf` delegates to `headOfHooksM` with `ioTaskAgentHooks` (and hence `headOfGitM git`). -/
theorem ioHeadOf_eq
    (git : String → Array String → Array (String × Option String) → IO (Except String String))
    (pumpStream : IO.FS.Stream → IO.FS.Handle → IO Unit)
    (readEnd : String → Bool → Option String → IO LungSpec.AgentEnd.End)
    (workdir : String) :
    ioHeadOf git pumpStream readEnd workdir =
      headOfHooksM (ioTaskAgentHooks git pumpStream readEnd) workdir := rfl

/-- `ioRunTaskAgent` delegates to `runTaskAgentHooksM` with `ioTaskAgentHooks`. -/
theorem ioRunTaskAgent_eq
    (git : String → Array String → Array (String × Option String) → IO (Except String String))
    (pumpStream : IO.FS.Stream → IO.FS.Handle → IO Unit)
    (readEnd : String → Bool → Option String → IO LungSpec.AgentEnd.End)
    (sp : LungSpec.OrchestrateMainRead.AgentSpec)
    (prev : IO.Ref Nat) (round : Nat) (mode : AgentMode) :
    ioRunTaskAgent git pumpStream readEnd sp prev round mode =
      runTaskAgentHooksM (ioTaskAgentHooks git pumpStream readEnd) sp prev round mode := rfl

/-- Non-vacuity: `ioTaskAgentHooks`, `ioHeadOf`, and `ioRunTaskAgent` witness concrete IO callbacks. -/
example :
    let git : String → Array String → Array (String × Option String) → IO (Except String String) :=
      fun _ _ _ => pure (.ok "abc123")
    let pumpStream : IO.FS.Stream → IO.FS.Handle → IO Unit := fun _ _ => pure ()
    let readEnd : String → Bool → Option String → IO LungSpec.AgentEnd.End :=
      fun _ _ _ => pure ⟨none, 0, true⟩
    (ioTaskAgentHooks git pumpStream readEnd).openAppend "/tmp/out" = IO.FS.Handle.mk ⟨"/tmp/out"⟩ .append ∧
      ioHeadOf git pumpStream readEnd "/wt" = headOfGitM git "/wt" ∧
      ioRunTaskAgent git pumpStream readEnd sampleAgentSpec =
        runTaskAgentHooksM (ioTaskAgentHooks git pumpStream readEnd) sampleAgentSpec :=
  ⟨rfl, rfl, rfl⟩


/-! ## Direct-agent `IO` wrappers (`DirectAgentSpec`, `ioPump`, `ioRunProcess`, `ioRunAgentPort`) -/

/-- Everything `Lung.OrchestrateAgent` needs, as data (the host profile and the workspace supply it). -/
structure DirectAgentSpec where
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

/-- Copy an `IO.FS.Stream` to an `IO.FS.Handle` one byte at a time via `pumpM`, flushing on every newline and at EOF. -/
def ioPump (src : IO.FS.Stream) (dst : IO.FS.Handle) : IO Unit :=
  pumpM (src.read 1) dst.write dst.flush

/-- Run the agent in `IO` via `runProcessM`, merging stderr into stdout and appending output to `outFile` via `ioPump`. -/
def ioRunProcess (sp : DirectAgentSpec) (args : Array String) (outFile : String) : IO UInt32 :=
  runProcessM (Child := IO.Process.Child)
    IO.Process.spawn
    (fun child => IO.FS.Stream.ofHandle child.stdout)
    (fun p => IO.FS.Handle.mk p .append)
    ioPump
    IO.Process.Child.wait
    sp.launch sp.bin sp.cwd sp.env args outFile

/-- One round of the direct agent in `IO` via `runAgentPortM`, using `ioRunProcess`, `LungSpec.AgentEnd.ioReadEnd`, and the supplied `commitWork` port. -/
def ioRunAgentPort
    (commitWork : String → Option String → String → String → Option String → IO (Except String (Option String)))
    (sp : DirectAgentSpec) (prev : IO.Ref Nat) (round : Nat) (mode : AgentMode) : IO Event :=
  RepairEnd.withReader sp.journal (keyHomeOf sp.scratch) mode fun read =>
  runAgentPortM
    (fun dir => IO.FS.createDirAll dir)
    (fun p text => IO.FS.writeFile p text)
    (ioRunProcess sp)
    read
    prev.get
    prev.set
    (commitWork sp.workdir sp.excludesFile sp.taskId sp.subject sp.agentRun)
    sp.journal sp.scratch sp.prompt sp.session round mode

/-- `ioPump` delegates to `pumpM` reading one byte at a time from `src` and writing/flushing to `dst`. -/
theorem ioPump_eq (src : IO.FS.Stream) (dst : IO.FS.Handle) :
    ioPump src dst = pumpM (src.read 1) dst.write dst.flush := rfl

/-- `ioRunProcess` delegates to `runProcessM` with `IO.Process.spawn`, `IO.FS.Stream.ofHandle`, `.append`, `ioPump`, and `IO.Process.Child.wait`. -/
theorem ioRunProcess_eq (sp : DirectAgentSpec) (args : Array String) (outFile : String) :
    ioRunProcess sp args outFile =
      runProcessM (Child := IO.Process.Child)
        IO.Process.spawn
        (fun child => IO.FS.Stream.ofHandle child.stdout)
        (fun p => IO.FS.Handle.mk p .append)
        ioPump
        IO.Process.Child.wait
        sp.launch sp.bin sp.cwd sp.env args outFile := rfl

/-- `ioRunAgentPort` delegates to `runAgentPortM` with `ioRunProcess`, `LungSpec.AgentEnd.ioReadEnd`, `prev`, and `commitWork`. -/
theorem ioRunAgentPort_eq
    (commitWork : String → Option String → String → String → Option String → IO (Except String (Option String)))
    (sp : DirectAgentSpec) (prev : IO.Ref Nat) (round : Nat) (mode : AgentMode) :
    ioRunAgentPort commitWork sp prev round mode =
      RepairEnd.withReader sp.journal (keyHomeOf sp.scratch) mode fun read =>
      runAgentPortM
        (fun dir => IO.FS.createDirAll dir)
        (fun p text => IO.FS.writeFile p text)
        (ioRunProcess sp)
        read
        prev.get
        prev.set
        (commitWork sp.workdir sp.excludesFile sp.taskId sp.subject sp.agentRun)
        sp.journal sp.scratch sp.prompt sp.session round mode := rfl

/-- On a `.first` round, `ioRunAgentPort` never writes a feedback file and passes `argsOf sp.prompt sp.journal none` to `ioRunProcess sp`. -/
theorem ioRunAgentPort_first
    (commitWork : String → Option String → String → String → Option String → IO (Except String (Option String)))
    (sp : DirectAgentSpec) (prev : IO.Ref Nat) (round : Nat) :
    ioRunAgentPort commitWork sp prev round .first =
      (do
        IO.FS.createDirAll sp.scratch
        let feedback ← pure none
        let code ← ioRunProcess sp (argsOf sp.prompt sp.journal feedback) (outFile sp.scratch)
        let e ← LungSpec.AgentEnd.ioReadEnd sp.journal sp.session (some (keyHomeOf sp.scratch))
        let before ← prev.get
        let (after, cost) := roundCost before e.spent
        prev.set after
        match afterEnd code.toNat e.outcome cost with
        | .error ev => pure ev
        | .ok o =>
          let r ← commitWork sp.workdir sp.excludesFile sp.taskId sp.subject sp.agentRun
          pure (finished cost o r)) := by
  simp [ioRunAgentPort, RepairEnd.first, runAgentPortM, feedbackOf]

/-- On a `.resume fb` round, `ioRunAgentPort` writes `framed fb` to `feedbackPath sp.scratch round` and passes `argsOf sp.prompt sp.journal (some (feedbackPath sp.scratch round))` to `ioRunProcess sp`. -/
theorem ioRunAgentPort_resume
    (commitWork : String → Option String → String → String → Option String → IO (Except String (Option String)))
    (sp : DirectAgentSpec) (prev : IO.Ref Nat) (round : Nat) (fb : Feedback) :
    ioRunAgentPort commitWork sp prev round (.resume fb) =
      (do
        let (_, prior) ← AgentEnd.ioOpenReadOnly sp.journal (some (keyHomeOf sp.scratch))
        IO.FS.createDirAll sp.scratch
        let feedback ← do
          IO.FS.writeFile (feedbackPath sp.scratch round) (framed fb)
          pure (some (feedbackPath sp.scratch round))
        let code ← ioRunProcess sp (argsOf sp.prompt sp.journal feedback) (outFile sp.scratch)
        let read : IO AgentEnd.End := do
          let (_, es) ← AgentEnd.ioOpenReadOnly sp.journal (some (keyHomeOf sp.scratch))
          pure (RepairEnd.since prior.size sp.session es.toList)
        let e ← read
        let before ← prev.get
        let (after, cost) := roundCost before e.spent
        prev.set after
        match afterEnd code.toNat e.outcome cost with
        | .error ev => pure ev
        | .ok o =>
          let r ← commitWork sp.workdir sp.excludesFile sp.taskId sp.subject sp.agentRun
          pure (finished cost o r)) := by
  simp [ioRunAgentPort, RepairEnd.resume, runAgentPortM, feedbackOf]

private def sampleDirectAgentSpec : DirectAgentSpec :=
  { bin := "lung-agent", cwd := "/wt", workdir := "/wt", journal := "j", scratch := "/s",
    prompt := "p", taskId := "t-1", subject := "s" }

private def sampleCommitWork :
    String → Option String → String → String → Option String → IO (Except String (Option String)) :=
  fun _ _ _ _ _ => pure (.ok none)

/-- Non-vacuity: `ioPump_eq`, `ioRunProcess_eq`, and `ioRunAgentPort_eq` hold for concrete inputs. -/
example (src : IO.FS.Stream) (dst : IO.FS.Handle) (prev : IO.Ref Nat) :
    ioPump src dst = pumpM (src.read 1) dst.write dst.flush ∧
      ioRunProcess sampleDirectAgentSpec #["p"] "/s/agent.out" =
        runProcessM (Child := IO.Process.Child)
          IO.Process.spawn
          (fun child => IO.FS.Stream.ofHandle child.stdout)
          (fun p => IO.FS.Handle.mk p .append)
          ioPump
          IO.Process.Child.wait
          #[] "lung-agent" "/wt" #[] #["p"] "/s/agent.out" ∧
      ioRunAgentPort sampleCommitWork sampleDirectAgentSpec prev 1 .first =
        runAgentPortM
          (fun dir => IO.FS.createDirAll dir)
          (fun p text => IO.FS.writeFile p text)
          (ioRunProcess sampleDirectAgentSpec)
          @LungSpec.AgentEnd.ioReadEnd
          prev.get
          prev.set
          (sampleCommitWork "/wt" none "t-1" "s" none)
          "j" "/s" "p" true 1 .first :=
  ⟨ioPump_eq src dst, ioRunProcess_eq sampleDirectAgentSpec #["p"] "/s/agent.out",
    ioRunAgentPort_eq sampleCommitWork sampleDirectAgentSpec prev 1 .first⟩

end LungSpec.OrchestrateAgentRead
