import LungSpec.SessionRound
import LungSpec.ReviewTool
import LungSpec.Outcome
/-! # LungSpec.RolesRead: what `Lung.Roles.buildEnv` decided, as pure functions (decision 0043)

`Lung.Roles.buildEnv` builds the environment a run works in: it opens the store, the reasoning log and the journal handles and fills one record. What it DECIDED is here, as total
functions of typed data, so that the handler only reads the environment and moves values:

* `soloKit`: a kit is a solo coder's iff it has no members and has a sandbox (the one `solo` that the session switch and the outcome contract take);
* `sessionOn`, `outcomesOf`: the session switch and the typed-outcome contract as one run reads them (the session turns the contract on; a reviewer has neither);
* `editSteerOn`: the `LUNG_EDIT_STEER` switch;
* `workdirOf`: the verifier's working directory (`LUNG_WORKDIR`, default `.`);
* `initialReminders`: the no-finish reminder state a run starts in (none given);
* `cachedPercent`: the share of the prompt tokens served from the cache, whole percent, 0 when there was no prompt.

Proved, each beside a non-vacuity witness: `soloKit_iff`, `sessionOn_reviewer`, `sessionOn_iff`, `outcomesOf_reviewer`, `outcomesOf_session_on`, `outcomesOf_off`, `editSteerOn_iff`, `workdirOf_unset`,
`workdirOf_set`, `initialReminders_none`, `cachedPercent_zero_prompt`, `cachedPercent_le`.

Not proved: that `buildEnv` passes these values to the fields they are named for (`scripts/test_*.sh` runs the binary). -/
namespace LungSpec.RolesRead
open LungSpec

/-- A solo coder's kit: no members, and a sandbox. -/
def soloKit (hasMembers hasSandbox : Bool) : Bool := !hasMembers && hasSandbox

theorem soloKit_iff (m s : Bool) : soloKit m s = true ↔ m = false ∧ s = true := by
  cases m <;> cases s <;> simp [soloKit]

example : soloKit false true = true := by decide
example : soloKit true true = false := by decide

/-- The session switch of a run: `LUNG_SESSION` on a solo kit that is not a reviewer. -/
def sessionOn (var : Option String) (reviewer hasMembers hasSandbox : Bool) : Bool :=
  SessionRound.on var reviewer (soloKit hasMembers hasSandbox)

theorem sessionOn_reviewer (var : Option String) (m s : Bool) : sessionOn var true m s = false := by
  simp [sessionOn, SessionRound.on, SessionRound.enabled]

theorem sessionOn_iff (var : Option String) (reviewer m s : Bool) :
    sessionOn var reviewer m s = true ↔ var = some "1" ∧ reviewer = false ∧ m = false ∧ s = true := by
  cases reviewer <;> cases m <;> cases s <;> simp [sessionOn, SessionRound.on, SessionRound.enabled, soloKit]

example : sessionOn (some "1") false false true = true := by decide
example : sessionOn (some "1") false true true = false := by decide

/-- The typed-outcome contract of a run: off for a reviewer, else `LUNG_OUTCOMES` read with the session turning it on, on a solo kit. -/
def outcomesOf (session reviewer : Bool) (outcomesVar : Option String) (hasMembers hasSandbox : Bool) : Bool :=
  ReviewTool.outcomesOn reviewer (SessionRound.outcomesVar session outcomesVar) (soloKit hasMembers hasSandbox)

theorem outcomesOf_reviewer (session : Bool) (v : Option String) (m s : Bool) : outcomesOf session true v m s = false := rfl

theorem outcomesOf_session_on (v : Option String) : outcomesOf true false v false true = true := by
  simp [outcomesOf, ReviewTool.outcomesOn, SessionRound.outcomesVar, soloKit, Outcome.enabled]

theorem outcomesOf_off (v : Option String) (m : Bool) : outcomesOf false false v m false = false := by
  simp [outcomesOf, ReviewTool.outcomesOn, SessionRound.outcomesVar, soloKit, Outcome.enabled]

example : outcomesOf false false (some "1") false true = true := by decide
example : outcomesOf false false none false true = false := by decide

/-- `LUNG_EDIT_STEER=1`. -/
def editSteerOn (v : Option String) : Bool := v == some "1"

theorem editSteerOn_iff (v : Option String) : editSteerOn v = true ↔ v = some "1" := by simp [editSteerOn]

example : editSteerOn (some "1") = true := by decide
example : editSteerOn none = false := by decide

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

end LungSpec.RolesRead
