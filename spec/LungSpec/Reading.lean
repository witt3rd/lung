import LungSpec.Chief
import LungSpec.Steward
/-! # Reading what a member printed (decision 0007: the interpretation leaves the handler)

A member (crew coder, validator, landing, delivery; for the chief a steward or a validator) ends with an exit code and two texts. What
those texts *mean* (did the crew commit, did the validator pass, did the landing merge, which pull request was opened, did the steward die
without a report) used to be decided inside `Fleet.settle`, `Chief.settle` and `Members.verdict`, by scanning strings in I/O code. The spec
already proved "only a validator's pass makes a task done" (`Steward.memberDone_done`), but what counted as a pass was text scanning in
a handler. Here the scan is a total function of the text, and the theorem is about the whole chain:

* `pass_iff_last_VERDICT_line_passes`: a pass is exactly "the last line that contains `VERDICT:` says PASS", and that line is the last one
  in the text, not an earlier one; `no_verdict_never_passes`: no such line, no pass.
* `landed_needs_rc0`: a landing counts as merged only when the process exited 0 (and printed `Merged to main`).
* `validator_output_done_iff_pass`: end to end, through `Steward.memberDone`: after a validator's output is read, the task is `done` iff the
  output's last verdict line passes (given the task was active and its author is not the validator).

The handler reads the bytes from the process and the record; it applies `read` and does what the result says. -/
namespace LungSpec.Reading
open LungSpec LungSpec.Steward

/-- The last `n` non-blank lines of a text. -/
def lastLines (s : String) (n : Nat) : String :=
  let ls := (s.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)
  "\n".intercalate (ls.drop (ls.length - n))

/-- What follows `pre` on the line after its first occurrence, trimmed (`""` when `pre` does not occur). -/
def between (s pre : String) : String :=
  match (s.splitOn pre).drop 1 |>.head? with
  | some rest => ((rest.splitOn "\n").headD "").trimAscii.toString
  | none => ""

/-- The last line of a member's output that carries a verdict. -/
def verdictLine (out : String) : Option String := (out.splitOn "\n").reverse.find? (·.contains "VERDICT:")
/-- A verdict line passes when it says PASS. -/
def passes (l : String) : Bool := l.contains "VERDICT: PASS" || l.contains "VERDICT:PASS"

/-- What a validator's output says: whether it passes, and the verdict line (`""` and false when it gave none). One reading, for the steward and
the chief. -/
def verdict (out : String) : Bool × String :=
  let line := (verdictLine out).getD ""
  (passes line, line.trimAscii.toString)

/-- What the recorded verdict is when a validator did not pass: its line, or that there was none and the output's tail. -/
def said (out : String) (line : String) : String := if line.isEmpty then "no VERDICT line: " ++ lastLines out 3 else line

/-- The steward's member kinds, by the name the spawner records (`"land"` is the one that is none of the other three). -/
def kindOf : String → Member
  | "crew" => .crew | "validator" => .validator | "deliver" => .deliver | _ => .land

/-- What a member's run told the steward: the event for `memberDone`, and what to record. -/
structure Reading where
  ev       : MemberEv
  worktree : String := ""   -- the worktree a crew coder printed (`""`: it printed none)
  report   : String := ""   -- a crew coder's last lines
  verdict  : String := ""   -- a validator's recorded verdict

/-- Read a steward's member. A crew coder committed when it printed that it did; a landing merged when it exited 0 and printed `Merged to main`
(its progress is on stderr, so both texts are read); a delivery opened the pull request whose URL follows `PR: `. -/
def read (id : Nat) (kind : Member) (rc : UInt32) (out err : String) : Reading :=
  match kind with
  | .crew =>
    if out.contains "committed on agent/" then
      { ev := .crewDone id true, worktree := between out "task: worktree ", report := lastLines out 6 }
    else { ev := .crewDone id false, report := lastLines out 8 }
  | .validator =>
    let (pass, line) := verdict out
    { ev := .validatorDone id pass, verdict := if pass then line else said out line }
  | .deliver => { ev := .deliverDone id (between out "PR: ") }
  | .land => { ev := .landDone id (rc == 0 && (out ++ "\n" ++ err).contains "Merged to main") }

/-- What a member's run told the chief. -/
structure ChiefReading where
  ev      : Chief.MemberEv
  report  : String      -- a steward's last 12 lines
  line    : String      -- a validator's verdict line
  said    : String      -- what to record when the validator did not pass

/-- Read a chief's member: a steward that exited non-zero without a report died; a validator is read as the steward's validator is. -/
def readChief (issue : Nat) (steward : Bool) (rc : UInt32) (out : String) : ChiefReading :=
  let rep := lastLines out 12
  let (pass, line) := verdict out
  if steward then { ev := .stewardDone issue (rc != 0 && rep.isEmpty), report := rep, line := "", said := "" }
  else { ev := .validatorDone issue pass, report := "", line := line, said := said out line }

/-! ## What the readings prove -/

/-- The empty text carries no verdict line and passes nothing. -/
theorem passes_empty : passes "" = false := by
  simp [passes]

/-- **The line that decides is the last one.** If the output has a verdict line, it is one, and no line after it carries a verdict. -/
theorem verdictLine_is_last (out l : String) (h : verdictLine out = some l) :
    l.contains "VERDICT:" = true ∧
      ∃ pre post, out.splitOn "\n" = pre ++ l :: post ∧ ∀ x ∈ post, x.contains "VERDICT:" = false := by
  obtain ⟨hc, as, bs, hs, hn⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨hc, bs.reverse, as.reverse, ?_, fun x hx => ?_⟩
  · have := congrArg List.reverse hs; simpa using this
  · have := hn x (by simpa using hx)
    simpa using this

/-- **A pass is the last verdict line saying PASS.** The reading passes exactly when the output has a verdict line (the last one, by
`verdictLine_is_last`) and it says PASS. -/
theorem pass_iff_last_VERDICT_line_passes (out : String) :
    (verdict out).1 = true ↔ ∃ l, verdictLine out = some l ∧ passes l = true := by
  unfold verdict
  cases h : verdictLine out with
  | none => simp [passes_empty]
  | some l => simp

/-- **No verdict, no pass.** An output with no line that carries a verdict (a crashed validator, a truncated one, an empty one) never passes. -/
theorem no_verdict_never_passes (out : String) (h : ∀ x ∈ out.splitOn "\n", x.contains "VERDICT:" = false) :
    (verdict out).1 = false := by
  have hn : verdictLine out = none := by
    unfold verdictLine
    rw [List.find?_eq_none]
    intro x hx
    simp [h x (by simpa using hx)]
  simp [verdict, hn, passes_empty]

/-- **A landing is merged only when the process exited 0.** -/
theorem landed_needs_rc0 (id : Nat) (rc : UInt32) (out err : String) (h : (read id .land rc out err).ev = .landDone id true) : rc = 0 := by
  simp only [read, MemberEv.landDone.injEq, true_and, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1

/-- A landing that printed no `Merged to main` is not merged, whatever the exit code. -/
theorem landed_needs_merged_line (id : Nat) (rc : UInt32) (out err : String) (h : (read id .land rc out err).ev = .landDone id true) :
    (out ++ "\n" ++ err).contains "Merged to main" = true := by
  simp only [read, MemberEv.landDone.injEq, true_and, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

/-- A steward is read as having died only when it exited non-zero and said nothing. -/
theorem steward_died_iff (issue : Nat) (rc : UInt32) (out : String) :
    (readChief issue true rc out).ev = .stewardDone issue true ↔ rc ≠ 0 ∧ lastLines out 12 = "" := by
  simp [readChief]

/-- Editing the slot of an id leaves the slot found for that id the edit of the old one, when the edit keeps the id. -/
theorem find_modify (s : State) (id : Nat) (f : Slot → Slot) (hf : ∀ x, (f x).id = x.id) (sl : Slot) (h : s.find id = some sl) :
    (s.modify id f).find id = some (f sl) := by
  simp only [State.find, State.modify, modifyBy_eq, List.find?_map] at h ⊢
  have hp : ((fun x : Slot => x.id == id) ∘ fun x : Slot => if (x.id == id) = true then f x else x) = fun x : Slot => x.id == id := by
    funext x
    by_cases hx : (x.id == id) = true
    · simp [Function.comp, hx, hf]
    · simp [Function.comp, hx]
  rw [hp, h]
  have := List.find?_some h
  have hi : sl.id = id := by simpa using this
  simp [hi]

/-- A validator's pass makes the active task of that id done (when the author is not that validator). -/
theorem validated_done (sl : Slot) (ha : sl.task.stage = .active) (hv : sl.task.author ≠ some (validatorOf sl.id)) :
    (Slot.validated sl).task.stage = .done := by
  have : sl.task.step (.complete (validatorOf sl.id) .validator true) = some { sl.task with stage := .done } := by
    simp [Task.step, ha]
    intro h; exact hv h.symm
  simp [Slot.validated, this]

/-- **A task is done exactly when the validator's output passes.** End to end, through the machine's own step: a validator ends, its output is read
(`read`), and `memberDone` moves the task. For an active task whose author is not that validator, the task is `done` afterwards iff the last verdict
line of the output says PASS. (The spec already proved that only a validator's pass makes a task done, `memberDone_done`; this closes the other end:
what counts as a pass is this reading, and a pass does make it done.) -/
theorem validator_output_done_iff_pass (s : State) (id : Nat) (rc : UInt32) (out err : String) (sl : Slot)
    (hf : s.find id = some sl) (ha : sl.task.stage = .active) (hv : sl.task.author ≠ some (validatorOf id)) :
    ∃ sl', (memberDone s (read id .validator rc out err).ev).find id = some sl' ∧
      (sl'.task.stage = .done ↔ (verdict out).1 = true) := by
  have hid : ∀ x : Slot, (Slot.validated x).id = x.id := fun x => rfl
  have hfin : (s.finish id .validator).find id = some sl := by simpa [State.find, State.finish] using hf
  cases hp : (verdict out).1 with
  | true =>
    have hm : memberDone s (read id .validator rc out err).ev = (s.finish id .validator).modify id Slot.validated := by
      simp [read, memberDone, hp]
    rw [hm]
    refine ⟨_, find_modify _ id _ hid sl hfin, ?_⟩
    have hslid : sl.id = id := by have := List.find?_some hf; simpa using this
    have : sl.task.step (.complete (validatorOf id) .validator true) = some { sl.task with stage := .done } := by
      simp [Task.step, ha]
      intro h; exact hv h.symm
    simp [Slot.validated, hslid, this]
  | false =>
    have hm : memberDone s (read id .validator rc out err).ev = s.finish id .validator := by
      simp [read, memberDone, hp]
    rw [hm]
    exact ⟨sl, hfin, by simp [ha]⟩

end LungSpec.Reading
