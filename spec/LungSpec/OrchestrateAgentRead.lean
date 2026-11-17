import VbmOrchestrator
import LungSpec.AgentEnd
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

/-! ## The agent's arguments and the command line -/

/-- The agent's arguments: a first run takes the prompt; a resume continues THIS journal with the failure read whole from a file. -/
def argsOf (prompt journal : String) : Option String → Array String
  | none => #[prompt]
  | some f => #["--continue", journal, "--message-file", f]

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

/-- The feedback file of a round: none for a first run; for a resume, its path and the failure, whole. -/
def feedbackOf (scratch : String) (round : Nat) : AgentMode → Option (String × String)
  | .first => none
  | .resume fb => some (feedbackPath scratch round, fb.text)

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

/-- One step of the copy of the agent's output: `none` when the stream ended (flush and stop); `some nl` for a chunk to write, `nl` saying the file is flushed after it (the chunk starts with a newline: it is read one byte at a time). -/
def pumpStep (bytes : ByteArray) : Option Bool :=
  if bytes.isEmpty then none else some (bytes.get! 0 == 10)

/-! ## What is proved -/

/-- A first run is given the prompt, alone. -/
theorem argsOf_first (prompt journal : String) : argsOf prompt journal none = #[prompt] := rfl

/-- A resume continues THIS journal, with the feedback file named. -/
theorem argsOf_resume (prompt journal f : String) : argsOf prompt journal (some f) = #["--continue", journal, "--message-file", f] := rfl

/-- A resume's arguments carry the journal and the file verbatim, and not the prompt. -/
theorem argsOf_resume_file (prompt journal f : String) : journal ∈ (argsOf prompt journal (some f)).toList ∧ f ∈ (argsOf prompt journal (some f)).toList := by
  simp [argsOf]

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
theorem feedbackOf_resume (scratch : String) (round : Nat) (fb : Feedback) : feedbackOf scratch round (.resume fb) = some (feedbackPath scratch round, fb.text) := rfl

/-- The path is the evidence directory, `/feedback-`, the round and `.txt`, each verbatim. -/
theorem feedbackPath_eq (scratch : String) (round : Nat) : feedbackPath scratch round = scratch ++ "/feedback-" ++ toString round ++ ".txt" := by
  simp [feedbackPath, String.append_assoc]
  rfl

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

/-! ### Non-vacuity: concrete cases -/

example : argsOf "p" "j" none = #["p"] := rfl
example : argsOf "p" "j" (some "/s/f") = #["--continue", "j", "--message-file", "/s/f"] := rfl
example : argv #["doppler", "run"] "agent" #["p"] = #["doppler", "run", "agent", "p"] := by decide
example : argv #["scripts/task"] "" #["id", "p"] = #["scripts/task", "id", "p"] := by decide
example : command #[] "a" #["p"] = #["-c", "exec \"$@\" 2>&1", "sh", "a", "p"] := by decide
example : feedbackOf "/s" 2 (.resume (.checks "boom")) = some ("/s/feedback-2.txt", (Feedback.checks "boom").text) := rfl
example : feedbackOf "/s" 2 .first = none := rfl
example : roundCost 12 12 = (12, 0) ∧ roundCost 12 15 = (15, 3) ∧ roundCost 12 9 = (12, 0) := by decide
example : (match afterEnd 0 (some (.done [])) 4 with | .ok _ => true | .error _ => false) = true := rfl
example : (match afterEnd 0 (some (.blocked .budget "spent" [])) 4 with | .ok _ => false | .error _ => true) = true := rfl
example : (match afterEnd 137 none 0 with | .ok _ => false | .error _ => true) = true := rfl
example : (match finished 3 (.done []) (.error "git failed") with | .agentFinished (.blocked .runFailed _ _) none 3 => true | _ => false) = true := rfl

end LungSpec.OrchestrateAgentRead
