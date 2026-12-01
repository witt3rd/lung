import LungSpec.SessionRound
import LungSpec.ReviewTool
import LungSpec.Outcome
/-! # LungSpec.RolesRead: what `Lung.Roles.buildEnv` decided, as pure functions (decision 0043)

`Lung.Roles.buildEnv` builds the environment a run works in: it opens the store, the reasoning log and the journal handles and fills one record. What it DECIDED is here, as total
functions of typed data, so that the handler only reads the environment and moves values:

* `soloKit`: a kit is a solo coder's iff it has no members and has a sandbox (the one `solo` that the session switch and the outcome contract take);
* `sessionOn`, `outcomesOf`: the session switch and the typed-outcome contract as one run reads them (on for every solo coder; a reviewer has neither);
* `workdirOf`: the verifier's working directory (`LUNG_WORKDIR`, default `.`);
* `initialReminders`: the no-finish reminder state a run starts in (none given);
* `cachedPercent`: the share of the prompt tokens served from the cache, whole percent, 0 when there was no prompt;
* `crashAfterOf`: the simulated-crash threshold (`LUNG_CRASH_AFTER`), `none` when unset or not a natural number.

Proved, each beside a non-vacuity witness: `soloKit_iff`, `sessionOn_reviewer`, `sessionOn_iff`, `outcomesOf_reviewer`, `outcomesOf_solo`, `outcomesOf_off`, `workdirOf_unset`,
`workdirOf_set`, `initialReminders_none`, `cachedPercent_zero_prompt`, `cachedPercent_le`, `crashAfterOf_none`, `crashAfterOf_set`, `crashAfterOf_invalid`.

Not proved: that `buildEnv` passes these values to the fields they are named for (`scripts/test_*.sh` runs the binary). -/
namespace LungSpec.RolesRead
open LungSpec

/-- A solo coder's kit: no members, and a sandbox. -/
def soloKit (hasMembers hasSandbox : Bool) : Bool := !hasMembers && hasSandbox

theorem soloKit_iff (m s : Bool) : soloKit m s = true ↔ m = false ∧ s = true := by
  cases m <;> cases s <;> simp [soloKit]

example : soloKit false true = true := by decide
example : soloKit true true = false := by decide

/-- The session mode of a run: `--session` on a solo kit that is not a reviewer. -/
def sessionOn (sessionFlag reviewer hasMembers hasSandbox : Bool) : Bool :=
  SessionRound.on sessionFlag reviewer (soloKit hasMembers hasSandbox)

theorem sessionOn_reviewer (sessionFlag m s : Bool) : sessionOn sessionFlag true m s = false := by
  simp [sessionOn, SessionRound.on, SessionRound.enabled]

theorem sessionOn_iff (sessionFlag reviewer m s : Bool) :
    sessionOn sessionFlag reviewer m s = true ↔ sessionFlag = true ∧ reviewer = false ∧ m = false ∧ s = true := by
  cases sessionFlag <;> cases reviewer <;> cases m <;> cases s <;> simp [sessionOn, SessionRound.on, SessionRound.enabled, soloKit]

example : sessionOn true false false true = true := by decide
example : sessionOn true false true true = false := by decide
example : sessionOn false false false true = false := by decide

/-- The typed-outcome contract of a run: off for a reviewer, else on for a solo kit. -/
def outcomesOf (reviewer hasMembers hasSandbox : Bool) : Bool :=
  ReviewTool.outcomesOn reviewer (soloKit hasMembers hasSandbox)

theorem outcomesOf_reviewer (m s : Bool) : outcomesOf true m s = false := rfl

theorem outcomesOf_solo : outcomesOf false false true = true := rfl

theorem outcomesOf_off (m : Bool) : outcomesOf false m false = false := by
  simp [outcomesOf, ReviewTool.outcomesOn, soloKit, Outcome.enabled]

example : outcomesOf false false true = true := by decide
example : outcomesOf true false true = false := by decide

/-- The verifier's working directory: `LUNG_WORKDIR`, else the current directory `.`. -/
def workdirOf (v : Option String) : String := v.getD "."

theorem workdirOf_unset : workdirOf none = "." := rfl

theorem workdirOf_set (p : String) : workdirOf (some p) = p := rfl

/-- The no-finish reminder state a run starts in: none given. -/
def initialReminders : Outcome.Reminders := .none

theorem initialReminders_none : initialReminders = Outcome.Reminders.none := rfl

example : Outcome.noFinishStep true initialReminders = .remind := by decide

/-- The share of prompt tokens served from the cache, whole percent; 0 when there was no prompt. -/
def cachedPercent (prompt cached : Nat) : Nat := if prompt > 0 then cached * 100 / prompt else 0

theorem cachedPercent_zero_prompt (cached : Nat) : cachedPercent 0 cached = 0 := by simp [cachedPercent]

theorem cachedPercent_le (prompt cached : Nat) (h : cached ≤ prompt) : cachedPercent prompt cached ≤ 100 := by
  unfold cachedPercent
  split
  · rename_i hp
    apply (Nat.div_le_iff_le_mul_add_pred hp).2
    omega
  · omega

example : cachedPercent 200 50 = 25 := by decide

/-- The simulated-crash threshold from `LUNG_CRASH_AFTER`: a natural number when set and decimal, else `none`. -/
def crashAfterOf (v : Option String) : Option Nat := v.bind String.toNat?

theorem crashAfterOf_none : crashAfterOf none = none := rfl

theorem crashAfterOf_set (s : String) (n : Nat) (h : s.toNat? = some n) :
    crashAfterOf (some s) = some n := h

theorem crashAfterOf_invalid (s : String) (h : s.toNat? = none) :
    crashAfterOf (some s) = none := h

example : crashAfterOf (some "3") = some 3 := crashAfterOf_set _ _ (Nat.toNat?_repr 3)
example : crashAfterOf (some "x") = none := by
  apply crashAfterOf_invalid
  rw [← String.toNat?_toSlice, String.Slice.toNat?_eq_none_iff, Bool.eq_false_iff]
  intro h
  rw [String.Slice.isNat_iff] at h
  simp at h

end LungSpec.RolesRead
