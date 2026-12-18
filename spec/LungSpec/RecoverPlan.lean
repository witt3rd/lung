import LungSpec.Persist
import LungSpec.CliPlan
/-! # What `lung-agent --recover` does after the journal is replayed, and what it says (decision 0007, the plan-record design)

`CoreMain.recover` replayed the machine over a journal and then decided, in the handler, what was left to do: it took the stored note that says a call was
interrupted apart (`match note with | .ref h n | .failure _`), asked the turn which events settle what was in flight, branched on whether there were any, printed
the words of each case and the words of the end (the agent's report, or none). Here that is data: the **plan** of a recovery is the events to settle (none:
nothing to do) and what it says before it does them; the words of the end are a function of the report. The handler is one interpreter: it performs the plan.

* **The note's handle** is the payload's (`handleOf_ref`), `0, 0` for a failure payload: the stored text the settling events name (`handleOf_failure`).
* **Nothing in flight, nothing driven** (`plan_idle`): a turn that settles nothing is not run again; it says so and exits 0.
* **What is in flight is settled once and never run again** (`plan_drive`): the events driven are exactly the turn's `settleEvents`, each admitting no inbox item
  (`queue_src`), and the line says how many.
* **A recovery that settled exits 0** whether the agent reported or not (`endSay_exit`); the report is printed iff there is one (`endSay_report`).
* **A journal that cannot be rebuilt** exits 1 with the cause on stderr (`failedSay_exit`).

What is **not** proved: that the handler performs the plan as written; the world reads (the journal, the stored note, the model). `impl/Lung/CliPlanCheck.lean` pins the words
byte for byte against what `CoreMain.recover` printed. -/
namespace LungSpec.RecoverPlan
open LungSpec LungSpec.System LungSpec.CliPlan

/-- The stored text a payload names: its handle and its size (`0, 0` for a failure). -/
def handleOf : Payload → Nat × Nat
  | .ref h n => (h, n)
  | .failure _ => (0, 0)

theorem handleOf_ref (h n : Nat) : handleOf (.ref h n) = (h, n) := rfl

theorem handleOf_failure (k : FailureKind) : handleOf (.failure k) = (0, 0) := rfl

/-- The words of a journal that cannot be rebuilt. -/
def failedSay (err : String) : Output := { err := [s!"[recover] {err}"], exit := 1 }

theorem failedSay_exit (err : String) : (failedSay err).exit = 1 := rfl

/-- The line after the replay. -/
def replayedSay (events : Nat) (path : String) : String := s!"[recover] {events} event(s) replayed from {path}"

/-- What a recovery does: the events to settle what was in flight (`none`: nothing was), and what it says before. -/
structure Plan where
  drive : Option (List (SEvent × Option String)) := none
  said : Output := {}

/-- **The plan of a recovery**, from the replayed turn and the note's handle and size. -/
def plan (t : Turn) (h n : Nat) : Plan :=
  match t.settleEvents h n with
  | [] => { said := { err := ["[recover] nothing in flight"] } }
  | es => { drive := some (es.map (·, none)), said := { err := [s!"[recover] {es.length} in-flight call(s) settled as interrupted; none is run again. External effects are unknown; check the recipient before retrying."] } }

/-- The words of the end of a settled recovery: the agent's report, or that there was none. -/
def endSay : Option String → Output
  | some r => { out := [s!"report from agent: {r}"] }
  | none => { err := ["[recover] settled; no report"] }

theorem endSay_exit (r : Option String) : (endSay r).exit = 0 := by cases r <;> rfl

theorem endSay_report (r : Option String) : (endSay r).out = r.toList.map (s!"report from agent: {·}") := by cases r <;> rfl

/-- **Nothing in flight, nothing driven.** -/
theorem plan_idle (t : Turn) (h n : Nat) (hs : t.settleEvents h n = []) :
    (plan t h n).drive = none ∧ (plan t h n).said = { err := ["[recover] nothing in flight"] } := by
  simp [plan, hs]

/-- **What is in flight is settled, once, and never run again**: the events driven are the turn's `settleEvents`, none of them admitting an inbox item. -/
theorem plan_drive (t : Turn) (h n : Nat) (q : List (SEvent × Option String)) (hq : (plan t h n).drive = some q) :
    q.map (·.1) = t.settleEvents h n ∧ q ≠ [] ∧ ∀ x ∈ q, x.2 = none := by
  unfold plan at hq
  split at hq
  · cases hq
  · rename_i es hes
    cases hq
    refine ⟨?_, ?_, ?_⟩
    · simp [Function.comp_def]
    · simpa using hes
    · intro x hx; obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx; rfl

/-- A recovery drives iff the turn settles something. -/
theorem plan_drive_iff (t : Turn) (h n : Nat) : (plan t h n).drive.isSome ↔ t.settleEvents h n ≠ [] := by
  unfold plan; split <;> simp_all

/-- What it says before it drives, said once, counts the events settled. -/
theorem plan_count (t : Turn) (h n : Nat) (q : List (SEvent × Option String)) (hq : (plan t h n).drive = some q) :
    (plan t h n).said = { err := [s!"[recover] {q.length} in-flight call(s) settled as interrupted; none is run again. External effects are unknown; check the recipient before retrying."] } := by
  unfold plan at hq ⊢
  split at hq
  · cases hq
  · cases hq; simp_all

end LungSpec.RecoverPlan
