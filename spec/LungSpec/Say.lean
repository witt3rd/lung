import LungSpec.Refusal
import LungSpec.Records
/-! # What the steward's verbs say (decision 0007: the wording leaves the handler)

`Fleet.call` still wrote, in I/O code, the words of every verb that succeeded ("task 3 assigned to crew coder #1006; ..."), the listing of every
task, the display of one task, and the prompts it sends a crew coder. `LungSpec.Refusal` already worded the refusals. Here are the rest, as `Seg` lists:
with it `words` is **total over the steward's replies** (`words_bracketed`): a verb's answer is always one bracketed statement, whichever constructor the
step returned.

* **Always a statement, always about its task** (`words_bracketed`, `ok_names_task`): every reply is bracketed `[...]`, and a verb that succeeded names the task
  it is about.
* **The listing shows every slot once, and nothing else** (`list_has_one_line_per_slot`): the text has exactly one line per task (a newline in a goal, which is
  the model's own text, can no longer end a line early and forge another task's line: this is the one change of bytes, see below), `list_line_mentions`: each line
  carries its task's id and stage. `(no tasks)` only for an empty record.
* **The prompts carry the brief** (`prompt_mentions`): the crew coder's prompt names all four fields of the brief.

**One behaviour change.** A task's goal went into the listing as it was (cut to 70 characters). The goal is text the model wrote, so one holding a
newline made the listing longer than the record, and a goal ending `\n7  done  ...` made a task appear that was not there. A newline in the excerpt is
a space now. Every other byte is pinned by `impl/Lung/SayCheck.lean`. -/
namespace LungSpec.Say
open LungSpec LungSpec.Steward LungSpec.Refusal LungSpec.Records

/-! ## A verb that succeeded -/

/-- The words of a reply that is not a refusal (`fresh`: a steer that was not already queued). A refusal gets the generic statement here: its words are
`Refusal.fleetBody`'s. -/
def okBody (fresh : Bool) : Reply → List Seg
  | .assigned id author ex =>
    [.lit "task ", .num id, .lit " assigned to crew coder #", .num author, .lit "; it runs in its own worktree. Its result arrives as a message."] ++
      (if ex.isEmpty then []
       else [.lit " Not included: blocked(", .lit (Feasibility.tagOf ex), .lit "); a crew cannot write ", .lit (if ex.length == 1 then "that path" else "those paths"),
             .lit " and stops at its first write there. What to do: give that part to a lane that can write it."])
  | .validating id vid author =>
    [.lit "validator #", .num vid, .lit " (disjoint from author #", .num author, .lit ", read-only) is judging task ", .num id, .lit ". Its verdict arrives as a message."]
  | .reworking id => [.lit "task ", .num id, .lit " sent back to its crew coder. Its result arrives as a message."]
  | .steerQueued id =>
    [.lit "steer queued for task ", .num id, .lit "'s crew coder", .lit (if fresh then "" else " (already queued)"), .lit "; it reads it at its next turn boundary."]
  | .landing id => [.lit "landing task ", .num id, .lit " (the project's lander: rebase onto main, its checks, fast-forward push). Its result arrives as a message."]
  | .delivering id => [.lit "delivering task ", .num id, .lit ": opening its pull request. Its result (the PR url) arrives as a message."]
  | .stopped id => [.lit "task ", .num id, .lit " stopped and recorded as failed; its worktree is kept (nothing is discarded)"]
  | .listed | .shown _ | .refusedCap | .refusedBrief | .refusedInfeasible _ | .noSuchTask _ | .refusedStage _ _ | .refusedNotFinished _ | .refusedNotRunning _
  | .refusedAuthority _ | .refusedDelivered _ => generic

/-- The task a successful reply is about. -/
def okTask : Reply → Option Nat
  | .assigned id _ _ | .validating id _ _ | .reworking id | .steerQueued id | .landing id | .delivering id | .stopped id => some id
  | _ => none

/-- Every reply, in words: a successful verb's (`okBody`) or the refusal's (`Refusal.fleetBody`), bracketed. -/
def words (c : FleetCtx) (fresh : Bool) (r : Reply) : String :=
  if fleetIsOk r then render (bracket (okBody fresh r)) else fleetWording c r

theorem words_bracketed (c : FleetCtx) (fresh : Bool) (r : Reply) : ∃ b : String, words c fresh r = "[" ++ b ++ "]" := by
  unfold words
  split
  · exact ⟨render (okBody fresh r), render_bracket _⟩
  · exact fleet_wording_bracketed c r

/-- **A verb that succeeded names its task.** -/
theorem ok_names_task (c : FleetCtx) (fresh : Bool) (r : Reply) (id : Nat) (h : okTask r = some id) :
    ∃ a b : String, words c fresh r = a ++ toString id ++ b := by
  have hok : fleetIsOk r = true := by cases r <;> simp_all [okTask, fleetIsOk]
  have hm : Seg.num id ∈ bracket (okBody fresh r) := by
    apply bracket_mem
    cases r <;> simp_all [okTask, okBody]
  obtain ⟨a, b, e⟩ := render_mentions hm
  exact ⟨a, b, by simpa [words, hok, Seg.text] using e⟩

/-! ## The task table, and one task -/

/-- A task's goal as the listing shows it: the first 70 characters, a newline read as a space (a goal is the model's own text). -/
def excerpt (goal : String) : String := String.ofList ((goal.toList.take 70).map fun c => if c == '\n' then ' ' else c)

/-- The one line of the listing for a task. -/
def line (r : Rec) : String := toString r.id ++ "  " ++ stageName r.stage ++ "  " ++ excerpt r.goal

/-- The listing: one line per task, or that there are none. -/
def list (rs : List Rec) : String := if rs.isEmpty then "(no tasks)" else "\n".intercalate (rs.map line)

/-- How many lines a text has: its newlines and one. -/
def lines (s : String) : Nat := s.toList.count '\n' + 1

theorem excerpt_no_newline (g : String) : (excerpt g).toList.count '\n' = 0 := by
  simp only [excerpt, String.toList_ofList, List.count_eq_zero]
  intro hc
  obtain ⟨c, _, hc⟩ := List.mem_map.mp hc
  by_cases h : c = '\n' <;> simp_all

theorem line_no_newline (r : Rec) : (line r).toList.count '\n' = 0 := by
  have h1 : (Nat.toDigits 10 r.id).count '\n' = 0 := by
    rw [List.count_eq_zero]
    intro hc
    have := Nat.isDigit_of_mem_toDigits (b := 10) (n := r.id) (by omega) (by omega) hc
    simp [Char.isDigit] at this
  have h2 : ∀ st, (stageName st).toList.count '\n' = 0 := by intro st; cases st <;> decide
  simp [line, List.count_append, h1, h2 r.stage, excerpt_no_newline]

/-- The listing's newlines separate lines: a listing of tasks none of whose lines holds a newline has as many lines as tasks. -/
theorem list_count (rs : List Rec) (h : rs ≠ []) : (list rs).toList.count '\n' + 1 = rs.length := by
  have hne : ¬ rs.isEmpty = true := by simpa using h
  simp only [list, hne, Bool.false_eq_true, ite_false]
  induction rs with
  | nil => exact absurd rfl h
  | cons r rest ih =>
    cases rest with
    | nil => simp [String.intercalate_singleton, line_no_newline]
    | cons r2 rest2 =>
      rw [List.map_cons, String.intercalate_cons_of_ne_nil (by simp)]
      have := ih (by simp) (by simp)
      simp only [String.toList_append, List.count_append, line_no_newline] at this ⊢
      simp at this ⊢
      omega

/-- **The listing has one line per task.** Exactly as many lines as the record has tasks: none hidden, none invented (a goal cannot end a line and forge another). -/
theorem list_has_one_line_per_slot (rs : List Rec) (h : rs ≠ []) : lines (list rs) = rs.length := list_count rs h

/-- No tasks: it says so. -/
theorem list_nil : list [] = "(no tasks)" := rfl

/-- **Each line carries its task:** the id and the stage, as the model reads them. -/
theorem line_mentions (r : Rec) : ∃ a b : String, line r = a ++ toString r.id ++ b ∧ ∃ c d : String, line r = c ++ stageName r.stage ++ d :=
  ⟨"", "  " ++ stageName r.stage ++ "  " ++ excerpt r.goal, by simp [line, String.append_assoc],
   toString r.id ++ "  ", "  " ++ excerpt r.goal, by simp [line, String.append_assoc]⟩

/-! ## The brief, as the crew coder reads it, and one task, as the steward does -/

/-- The brief of a task, as the steward reads it back (`read_task`). -/
def briefSegs (r : Rec) : List Seg :=
  [.lit "Goal: ", .lit r.goal, .lit "\nDone when: ", .lit r.doneWhen, .lit "\nDelivery: ", .lit r.delivery, .lit "\nAutonomy: ", .lit r.autonomy]

/-- **The brief as the crew coder reads it: the EDIT to make.** The goal leads and is the work; the done-when is what the *validator* checks, said as such (the crew is not asked to quote greps or prove it in its report, and never runs the repository's Tier 1: the first observed run ran it three times, 508 s; those
steers were obeyed as orders and cost the edit, `unproductive-calls` H4); delivery says, of this jail only, that it has no network and the harness commits, so the crew does not commit or push from it (a push in a jail with no route is a wasted probe; a repository with a network and `edit_and_commit` is not contradicted). -/
def crewSegs (r : Rec) : List Seg :=
  [.lit "Your task (make the edit; do not describe it): ", .lit r.goal, .lit "\nThe validator will check: ", .lit r.doneWhen,
   .lit ". You do not prove this in your report: the edit is the work. Do not run the repository's Tier 1 or its test suite yourself: the harness runs the finish check and the validator judges the rest.\nDelivery: ", .lit r.delivery, .lit ". This jail has no network and the harness commits what you change, so do not commit or push from it.\nAutonomy: ", .lit r.autonomy]

def briefPrompt (r : Rec) : String := render (crewSegs r)

/-- The crew coder's prompt when its task is sent back: the brief, what the validator said, and the steward's instructions. -/
def reworkPrompt (r : Rec) (instructions : String) : String :=
  render (crewSegs r ++ [.lit "\n\nRework requested. Validator said: ", .lit r.verdict, .lit "\nInstructions: ", .lit instructions])

/-- **The prompt carries the whole brief.** -/
theorem prompt_mentions (r : Rec) : ∀ f ∈ [r.goal, r.doneWhen, r.delivery, r.autonomy], ∃ a b : String, briefPrompt r = a ++ f ++ b := by
  intro f hf
  have : Seg.lit f ∈ crewSegs r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [crewSegs]
  simpa [briefPrompt, Seg.text] using render_mentions this

/-- **A sent-back task's prompt carries the verdict and the instructions** (and so the brief). -/
theorem rework_mentions (r : Rec) (i : String) : ∀ f ∈ [r.goal, r.verdict, i], ∃ a b : String, reworkPrompt r i = a ++ f ++ b := by
  intro f hf
  have : Seg.lit f ∈ crewSegs r ++ [.lit "\n\nRework requested. Validator said: ", .lit r.verdict, .lit "\nInstructions: ", .lit i] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> simp [crewSegs]
  simpa [reworkPrompt, Seg.text] using render_mentions this

/-- One task, shown: its id, stage, brief, author, worktree, verdict, pull request and last report. -/
def readSegs (r : Rec) : List Seg :=
  [.lit "task ", .num r.id, .lit " (", .stage r.stage, .lit ")\n"] ++ briefSegs r ++
    [.lit "\nauthor #", .num r.author, .lit ", worktree ", .lit r.worktree, .lit "\nverdict: ", .lit r.verdict, .lit "\npr: ", .lit r.pr,
     .lit "\nlast report:\n", .lit r.report]

def read (r : Rec) : String := render (readSegs r)

/-- **The display names its task and says where it stands.** -/
theorem read_mentions (r : Rec) : ∀ f ∈ [Seg.num r.id, .stage r.stage, .num r.author, .lit r.verdict, .lit r.pr, .lit r.report, .lit r.goal],
    ∃ a b : String, read r = a ++ f.text ++ b := by
  intro f hf
  have : f ∈ readSegs r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readSegs, briefSegs]
  simpa [read] using render_mentions this

end LungSpec.Say
