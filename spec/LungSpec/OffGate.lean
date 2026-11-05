import LungSpec.Off
import LungSpec.FleetEntry
import LungSpec.ChiefPlan
/-! # The spawn boundary of the off switch, on the two plans that start members (`LungSpec.Off`)

`Off.spawnAllowed` says when a verb that would start members may go on. The two handlers that start processes (the steward's `Fleet.carry` and the chief's `Chief.call`) used to branch on
it themselves; they now take the gated plan and carry it out as it stands, so the decision is the spec's and the handler has none to make.

* **A steward's call** (`fleetGate`): a plan that would start a process is answered, when the switch is set, with the spec's refusal text instead (`fleetGate_off`): its save, sync, kills
  and inbox note go with it, so nothing is recorded for a member that never started. Every other plan, and every text, is untouched (`fleetGate_on`, `fleetGate_no_start`).
* **A chief's verb** (`chiefGate`): the same for a plan with a `start`: only its reply stays, shown as the refusal, and no effect remains (`chiefGate_off`, `chiefGate_on`). -/
namespace LungSpec.Off
open LungSpec

/-- The steward's call, gated: a plan with processes to start is a text of refusal when the switch is set. -/
def fleetGate (off : Bool) (name : String) : Steward.Entry → Steward.Entry
  | .plan p => if spawnAllowed off p.procs.length then .plan p else .text (spawnRefusal name)
  | e => e

theorem fleetGate_off (name : String) (p : Steward.Plan) (h : 0 < p.procs.length) : fleetGate true name (.plan p) = .text (spawnRefusal name) := by
  simp [fleetGate, spawnAllowed_off _ h]

theorem fleetGate_on (name : String) (e : Steward.Entry) : fleetGate false name e = e := by
  cases e <;> simp [fleetGate, spawnAllowed_on]

/-- Whatever the gate lets through as a plan starts nothing when the switch is set. -/
theorem fleetGate_no_start (off : Bool) (name : String) (e : Steward.Entry) (q : Steward.Plan) (h : (fleetGate off name e).plan? = some q) :
    off = true → q.procs = [] := by
  intro ho
  subst ho
  cases e with
  | text s => simp [fleetGate, Steward.Entry.plan?] at h
  | plan p =>
    by_cases hp : p.procs = []
    · simp [fleetGate, spawnAllowed, hp, Steward.Entry.plan?] at h
      subst h; exact hp
    · simp [fleetGate, spawnAllowed, hp, Steward.Entry.plan?] at h

/-- The chief's verb, gated: a plan that starts a member is, when the switch is set, only its reply shown as the refusal. -/
def chiefGate (off : Bool) (name : String) (p : ChiefPlan.Plan) : ChiefPlan.Plan :=
  if spawnAllowed off p.start.isSome.toNat then p else { reply := p.reply, shown := some (spawnRefusal name) }

theorem chiefGate_on (name : String) (p : ChiefPlan.Plan) : chiefGate false name p = p := by simp [chiefGate, spawnAllowed_on]

theorem chiefGate_off (name : String) (p : ChiefPlan.Plan) (h : p.start.isSome = true) :
    (chiefGate true name p).start = none ∧ (chiefGate true name p).save = none ∧ (chiefGate true name p).sync = none ∧ (chiefGate true name p).inbox = none ∧
    (chiefGate true name p).shown = some (spawnRefusal name) := by
  have h1 : spawnAllowed true p.start.isSome.toNat = false := spawnAllowed_off _ (by simp [h])
  simp [chiefGate, h1]

end LungSpec.Off
