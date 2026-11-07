import LungSpec.InterpPlan
import LungSpec.Reply
/-! # The edit-milestone notice: an EXPERIMENT (docs/decisions/0020-typed-outcomes.md, slice 2)

At fixed fractions of the allowance, while the work tree is still untouched, the model is shown one line in the TAIL of that request only: *no edit yet: write your best edit now*. The unproductive-calls study found
crews that read for most of their allowance and ended without an edit; the question this answers is whether a reminder at 40% and 70% moves the edit earlier. It is **measured, not a rule**: behind `LUNG_EDIT_STEER=1`
(off by default), one model, one small task, a live trial of the captain's choosing; nothing here claims it helps.

* **Ephemeral** (`notices.md`, the owner's rule): the line is the request's closing message, built by `Reply.requestMsgs` after the rendered context and never stored in it, so the history the next call extends is
  untouched (`requestMsgs_tail_only`); only the tail can miss the cache. It is shown on the one call that crosses a milestone (`edit_fires_once`), never on the final call or a compaction (their own closing wins).
* **From machine state, never from the model or from text**: the allowance used (`total - left`, the machine's budget), whether the work tree has changed (the handler reads `git status`, `changedOf`, and says
  `edited`), and how many milestones have fired. The words are a function of the milestone's number (`edit_text`): no outside string.
* **Silent when it has nothing to say** (`edit_none_when_edited`, `edit_none_without_total`): an edited tree, an unknown allowance, or no new milestone reached makes no line.

What is **not** proved: that the handler reads the allowance and the tree truthfully (a boundary); that a notice changes what a model does (empirical, the point of the experiment). -/
namespace LungSpec.EditSteer

/-- The milestones, in percent of the allowance used. -/
def fractions : List Nat := [40, 70]

/-- How many milestones the allowance used has reached (`total` units, `left` remaining). -/
def reached (total left : Nat) : Nat :=
  (fractions.filter fun f => decide (f * total ≤ (total - left) * 100)).length

/-- The words of milestone `k` (counted from 1): the percent it stands for, then the ask. -/
def text (pct : Nat) : String :=
  "[harness notice: " ++ toString pct ++ "% of your allowance is used and the work tree has no edit yet. Write your best edit now; you can refine it later. Do not spend the rest reading.]"

/-- **The notice for this call**: the new count of milestones fired and the line, when the tree is unedited, the allowance is known (`0 < total`) and a milestone not yet fired has been reached. -/
def edit (total left fired : Nat) (edited : Bool) : Option (Nat × String) :=
  if edited = true ∨ total = 0 then none
  else
    let r := reached total left
    if fired < r then some (r, text ((fractions.getD (r - 1) 0))) else none

/-- **The notice for a call, from what the handler read**: nothing when the experiment is off or the tree could not be read (not a repository, no jail: unknown says nothing); else `edit`, the tree changed iff `git status --porcelain` printed something. -/
def note (on : Bool) (porcelain : Option String) (total left fired : Nat) : Option (Nat × String) :=
  if on = true then porcelain.bind fun p => edit total left fired (InterpPlan.changedOf p) else none

theorem note_off (porcelain : Option String) (total left fired : Nat) : note false porcelain total left fired = none := by simp [note]

theorem note_unknown (total left fired : Nat) : note true none total left fired = none := by simp [note]

theorem note_tree (p : String) (total left fired : Nat) : note true (some p) total left fired = edit total left fired (InterpPlan.changedOf p) := by simp [note]

theorem edit_none_when_edited (total left fired : Nat) : edit total left fired true = none := by simp [edit]

theorem edit_none_without_total (left fired : Nat) (edited : Bool) : edit 0 left fired edited = none := by simp [edit]

/-- **Fires once per milestone**: a notice raises the count of fired milestones, so the same milestone is never shown twice, and the count never exceeds the milestones there are. -/
theorem edit_fires_once {total left fired n : Nat} {edited : Bool} {s : String} (h : edit total left fired edited = some (n, s)) :
    fired < n ∧ n ≤ fractions.length := by
  unfold edit at h
  split at h
  · simp at h
  · simp only at h
    split at h
    · rename_i hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      refine ⟨hf, ?_⟩
      unfold reached
      exact List.length_filter_le _ _
    · simp at h

/-- The line names the percent of the milestone and is bracketed. -/
theorem edit_text (pct : Nat) : ∃ a b : String, text pct = a ++ toString pct ++ b :=
  ⟨"[harness notice: ", "% of your allowance is used and the work tree has no edit yet. Write your best edit now; you can refine it later. Do not spend the rest reading.]", by simp [text, String.append_assoc]⟩

/-- Nothing is reached before 40% is used. -/
theorem reached_zero (total left : Nat) (h : (total - left) * 100 < 40 * total) : reached total left = 0 := by
  have h2 : ¬ (70 * total ≤ (total - left) * 100) := by omega
  have h1 : ¬ (40 * total ≤ (total - left) * 100) := by omega
  simp [reached, fractions, h1, h2]

/-- **The notice is the request's tail only**: the messages with a closing line are the messages without it, plus that one line last; the context's own messages are unchanged. -/
theorem requestMsgs_tail_only (sys : String) (rendered : Array LungSpec.Stored.Msg) (t : String) :
    LungSpec.ModelPlan.requestMsgs sys rendered (some t) = (LungSpec.ModelPlan.requestMsgs sys rendered none).push (.text "user" t) := by
  simp [LungSpec.ModelPlan.requestMsgs]

end LungSpec.EditSteer
