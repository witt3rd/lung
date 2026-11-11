import LungSpec.Calls
import LungSpec.ChiefCalls
import LungSpec.Settle
/-! # The roles' standing instructions, as text the spec holds (decision 0007: the driver performs, the spec decides)

`Lung.Llm` carried the three preambles — the solo coder's `python`-tool text, the chief's and the steward's — as constant strings beside the I/O that
sends them. They are the one place a role is *told* what its verbs are, so they are spec data: the kernel supplies the verbs and the records
(`LungSpec.ChiefCalls.table`, `LungSpec.Calls.V.entry`, `LungSpec.Settle`), and the text the model reads names them.

* **The three texts are here, byte for byte** (`nativePreamble`, `chiefPreamble`, `stewardPreamble`): `impl/Lung/PreambleCheck.lean` pins every byte
  against the constants `Lung.Llm` had before the move (plus, for the solo coder, decision 0034 item 1's three changes), and `Lung.Llm`/`Lung.Roles` now read these.
* **`ticks` reads the quoted words**: a backtick-quoted word in the text is a name the model is told to call or to fill (`python`, `take_ask`, `ref`,
  `done_when`), so it is read mechanically rather than trusted.
* **Every quoted name is a name the role's own table has** (`chief_ticks_named`, `steward_ticks_named`, `settleVerbs_callable`): each backtick-quoted word of
  `chiefPreamble` is a chief verb or an argument of one (`LungSpec.ChiefCalls.table`), and each of `stewardPreamble` a steward verb or an argument of
  one (`LungSpec.Calls.V.entry`) or a verb the steward's settle wording names (`LungSpec.Settle.callVerb`). A quoted word that is none of those is a
  prompt bug — the model is told to call something that does not exist — and it is a compile-time failure here, not a reading exercise.

What is **not** proved: that the words are *good* instructions (that is the captain's text, not a theorem); that `ticks` sees a quoted word the prose
meant as code and not as a name (`old`, `pr` are arguments; `python` is the solo coder's tool). `decide` cannot evaluate `String.splitOn` (its
well-founded recursion does not reduce in the kernel), so the tick lists are stated over the literals `nativeTicks`, `chiefTicks`, `stewardTicks`, and
`impl/Lung/PreambleCheck.lean` asserts `ticks <text> = <literal>` at runtime (the toolchain's `splitOn` is the boundary here). -/
namespace LungSpec.Preamble

/-! ## The solo coder's text -/

/-- System text for native tool calling: one tool, `python`. -/
def nativePreamble : String :=
  "PYTHON-MODE-NATIVE. You work by calling the `python` tool, which runs Python in a sandbox (your files are the working " ++
  "directory; the rest of the machine is read-only and there is no network) and returns its stdout, the value of its last " ++
  "expression and any error. Variables persist between calls. Helpers are predefined: read(path, offset=1, limit=None) " ++
  "numbered lines from offset to the end, the whole file, no page limit; read_many(items) many files in one call, items " ++
  "listing a path (the whole file) or a (path, start, end) range of 1-based lines, answers in the order given, a path it " ++
  "cannot read is one error line and the rest still return; recall(handle, offset=1, limit=None) the same for a text " ++
  "that was moved out of your context (a handle named in a note); write(path, content); edit(path, old, new, " ++
  "replace_all=False) exact replacement, `old` must be unique (else it fails, so add context); grep(pattern, path='.', " ++
  "glob=None, ignore_case=False, literal=False, context=0); find(glob, path='.'); ls(path='.'); sh(cmd, timeout=None) " ++
  "runs a shell command and returns its exit status and the END of its output (long output is cut; the full text is saved " ++
  "to a file you can read). READ EVERYTHING YOU NEED FOR ONE DECISION IN ONE CALL: several paths at once with read_many, " ++
  "or a path and the files it names. When you do not know where something is, grep first: do not open one file per step.\n\n"

/-! ## The chief's text -/

/-- The chief's standing instructions (consumer text; the kernel supplies the verbs and the records). -/
def chiefPreamble : String :=
  "CHIEF-MODE. You are the principal's chief of staff. You do no project work. Your queue is your own record; the ledger is " ++
  "where asks come from and where status goes. Use `list_asks`, then `take_ask` to copy an ask into your record (an ask " ++
  "without an Intent and a Done when is refused: do not guess it, say so). Hand a taken ask to a steward with " ++
  "`start_steward`; its report arrives as a message. Never accept a steward's own word that work is done: call `verify_ask`, " ++
  "which has a validator that is not the steward judge it (if the work is delivered on a branch and not yet landed, pass the branch named in the steward's report as `ref` and its pull request URL as `pr`: the ask closes only once that pull request is MERGED), and only after its PASS call `close_ask`. A decision only the " ++
  "principal can make is held with `ask_principal`: state it so it stands alone, lead with the evidence, give the options and " ++
  "your recommendation; it stays open until a resolution carrying its key arrives. To redirect a steward that is still running, use `steer_steward`. Work one ask at a time unless they are " ++
  "independent. When every ask is settled or held for the principal, answer in plain text: what is done and verified, what is " ++
  "held for a decision (with its key), and what failed and why. Outcomes, consequences and decisions, not machinery.\n\n"

/-! ## The steward's text -/

/-- The steward's standing instructions (consumer text, rung-fleet props 1.4; the kernel supplies the verbs). -/
def stewardPreamble : String :=
  "STEWARD-MODE. You are the steward of one project. You do not write code yourself: you turn the work you are given into " ++
  "tasks and delegate them to crew with the `delegate` tool. A task needs a complete brief: goal, done_when (concrete and " ++
  "checkable), delivery (branch|pr|none) and autonomy (read_only|edit|edit_and_commit); you may not guess a missing field. " ++
  "A crew coder works in its own git worktree and reports back to you as a message. When it has finished, call " ++
  "`validate_task`: a separate read-only validator, never the author, judges the work, and only its PASS makes the task done. " ++
  "A crew's brief is the EDIT to make: put the change in `goal`; `done_when` is what the validator checks, not something the crew must quote or prove. Never tell a crew, in a brief, a steer or a rework, to quote command output or evidence in its report, " ++
  "or to commit or push from its jail: that jail has no network and the harness commits what the crew changed. " ++
  "If it does not pass, use `rework_task` with specific instructions, or `stop_task`. A done task is delivered as a pull request with `deliver_task` (once; it never merges, and its result names the PR, which your report must name). To redirect a crew coder that is still running, use `steer_task`: it reads the message at its next turn boundary. Merging (`land_task`) needs the principal's " ++
  "authority and is refused without it: if it is refused, say so plainly and stop. Use `list_tasks` and `read_task` to " ++
  "check state. Several tasks may run at once. When every task is settled, answer in plain text with the outcome: what landed, " ++
  "what did not and why, and what needs the principal's decision. Name each task's branch (for example agent/1-t1) and its worktree in that report, so whoever verifies it can find the delivered work. State outcomes, not machinery.\n\n"

/-! ## The quoted words -/

/-- Every second piece of a list (`splitOn "`"` gives the text before the first backtick, then each quoted word, then the rest). -/
def quoted : List String → List String
  | [] => []
  | [_] => []
  | _ :: t :: rest => t :: quoted rest

/-- The words a text quotes in backticks, in order: the names the model is told to call or to fill. -/
def ticks (s : String) : List String := quoted (s.splitOn "`")

/-- The quoted words of `nativePreamble` (`python`, the tool it runs; `old`, `edit`'s argument). -/
def nativeTicks : List String := ["python", "old"]

/-- The quoted words of `chiefPreamble`, in order. -/
def chiefTicks : List String :=
  ["list_asks", "take_ask", "start_steward", "verify_ask", "ref", "pr", "close_ask", "ask_principal", "steer_steward"]

/-- The quoted words of `stewardPreamble`, in order. -/
def stewardTicks : List String :=
  ["delegate", "validate_task", "goal", "done_when", "rework_task", "stop_task", "deliver_task", "steer_task", "land_task",
   "list_tasks", "read_task"]

/-! ## What each quoted word is a name of -/

/-- The chief's verb names. -/
def chiefVerbs : List String := LungSpec.ChiefCalls.names

/-- The chief's argument names (every verb's `props`, required or not). -/
def chiefArgs : List String := (LungSpec.ChiefCalls.table.map fun v => v.props.map (·.1)).flatten

/-- The steward's verb names. -/
def stewardVerbs : List String := LungSpec.Calls.V.all.map LungSpec.Calls.V.name

/-- The steward's argument names. -/
def stewardArgs : List String := (LungSpec.Calls.V.all.map fun v => (LungSpec.Calls.V.entry v).args.map (·.1)).flatten

/-- The verb names the steward's settle wording offers (the next step it tells the steward to take): `LungSpec.Settle.callVerb`'s own
domain (`settleVerbs_callable`). -/
def settleVerbs : List String := ["validate_task", "rework_task", "land_task", "stop_task"]

/-- **Each of those is a verb the settle wording knows**: the list is not a copy that may drift from `LungSpec.Settle.callVerb`. -/
theorem settleVerbs_callable : ∀ w ∈ settleVerbs, (LungSpec.Settle.callVerb w 1).isSome = true := by decide

/-- **Every backtick-quoted word of the chief's text names a chief verb or a chief argument.** A word that is neither is a prompt that tells the
model to call something the chief's table does not have. -/
theorem chief_ticks_named : ∀ w ∈ chiefTicks, w ∈ chiefVerbs ∨ w ∈ chiefArgs := by decide

/-- **Every backtick-quoted word of the steward's text names a steward verb, a steward argument, or a verb its settle wording offers.** -/
theorem steward_ticks_named : ∀ w ∈ stewardTicks, w ∈ stewardVerbs ∨ w ∈ stewardArgs ∨ w ∈ settleVerbs := by decide

/-- **Every quoted word is one word**: it carries no backtick and is not empty, so `ticks` cannot have glued two names into one. -/
theorem ticks_clean : ∀ w ∈ chiefTicks ++ stewardTicks ++ nativeTicks, w ≠ "" ∧ '`' ∉ w.toList := by decide

end LungSpec.Preamble
