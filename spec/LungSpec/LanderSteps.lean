import LungSpec.OrchestrateLanderRead
/-! # The lander port's steps: which file the validate port reads next

`impl/Lung/OrchestrateLander.lean` is a sequence of effects: run the lander, read the log file the summary names (if it names one), answer. What the next effect is, is computed here.
* `logPathOf` is the path of the log to read: only a summary that was read and names a `log` has one (`logPathOf_ok`, `logPathOf_error`, `logPathOf_nolog`); an unreadable summary names nothing, never a guessed path.
What is **not** proved: that the file holds what the lander wrote. -/
namespace LungSpec.LanderSteps
open LungSpec.OrchestrateLanderRead

/-- The log file to read after a run: the one a summary that was read names. -/
def logPathOf (r : Except String Summary) : Option String :=
  match r with
  | .ok s => s.log
  | .error _ => none

theorem logPathOf_ok (s : Summary) (p : String) (h : s.log = some p) : logPathOf (.ok s) = some p := by
  simp [logPathOf, h]

theorem logPathOf_nolog (s : Summary) (h : s.log = none) : logPathOf (.ok s) = none := by
  simp [logPathOf, h]

theorem logPathOf_error (why : String) : logPathOf (.error why) = none := rfl

/-- Non-vacuity: a summary that names a log has a path to read. -/
example : logPathOf (.ok { sampleHeld with log := some "/tmp/l" }) = some "/tmp/l" := rfl
example : logPathOf (.ok sampleHeld) = none := rfl
example : logPathOf (.error "x") = none := rfl

end LungSpec.LanderSteps
