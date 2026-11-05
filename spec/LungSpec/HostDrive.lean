import LungSpec.Host
import LungSpec.Rebuild
/-! # What the host loop's interpreter decides, as functions (decision 0007: the driver performs, the spec decides)

`Interp.drive` performs the actions `hostStep` returns, in order. Four small decisions were still its own: whether the inbox is looked at before a step, which
journal entry a `record` writes, when the simulated crash fires, and what the agent's report is (the first one wins, and a failure is worded). They are here; the
driver calls them and does nothing else.

* **The inbox is polled before a step unless the agent has not been commissioned** (`polls`): an idle agent with something queued has nothing to be steered about,
  its first event is the commission (`polls_commission`); once it runs, or when nothing is queued, the inbox is looked at (`polls_running`, `polls_empty`).
* **A record writes the entry `rebuild` reads** (`recordEntry`): the event with the inbox id it admits, the one shape the writer's `writeBody` has (`writeBody_ev`),
  and what `rebuildBody` collects from it is that event and that id (`rebuild_reads_record`).
* **The crash switch** (`crashesAt`): the simulated death fires after exactly the recorded event that was asked for, never otherwise (`crashesAt_iff`, `crashesAt_none`).
* **The report** (`firstReport`): the first report stays (`firstReport_keeps`); a later one never replaces it; a stored reply is its text, a failure is worded by its kind
  (`reportText_ref`, `reportText_failure`).

What is **not** proved: that the driver calls them in the order `hostStep` gives (the journal-before-effect theorems are about that list); the store read. -/
namespace LungSpec.HostDrive
open LungSpec LungSpec.System

/-- Does the loop look at the inbox before the next step? Not for an agent not yet commissioned that has its commission queued. -/
def polls (h : Host) : Bool := !(h.turn.agent.phase == Phase.idle && !h.queue.isEmpty)

theorem polls_commission (h : Host) (hp : h.turn.agent.phase = .idle) (hq : h.queue ≠ []) : polls h = false := by
  simp [polls, hp, hq]

theorem polls_running (h : Host) (hp : h.turn.agent.phase ≠ .idle) : polls h = true := by
  simp [polls, hp]

theorem polls_empty (h : Host) (hq : h.queue = []) : polls h = true := by
  simp [polls, hq]

/-- The journal entry a `record` action writes: the event and the inbox id it admits. -/
def recordEntry (ev : SEvent) (src : Option String) : Entry := .ev ev src

/-- It is the entry the writer's model (`writeBody`) has for an event. -/
theorem writeBody_ev (n : Nat) (e : SEvent) (src : Option String) (ops : List Op) :
    writeBody n (.ev e src :: ops) = recordEntry e src :: writeBody n ops := rfl

/-- **What `rebuild` takes from a record is the event and the id it admitted.** -/
theorem rebuild_reads_record (ev : SEvent) (src : Option String) (es : List Entry) (s : Array String) (e : Array SEvent) (r : List String) :
    rebuildBody (recordEntry ev src :: es) s e r = rebuildBody es s (e.push ev) (match src with | some i => i :: r | none => r) := rfl

/-- Does the simulated death fire after the `n`th recorded event? -/
def crashesAt (after : Option Nat) (n : Nat) : Bool := after == some n

theorem crashesAt_iff (after : Option Nat) (n : Nat) : crashesAt after n = true ↔ after = some n := by
  simp [crashesAt]

theorem crashesAt_none (n : Nat) : crashesAt none n = false := by
  simp [crashesAt]

/-- The words of a payload that is the agent's report: a stored reply is its text, a failure is worded by its kind. -/
def reportText (store : Array String) : Payload → String
  | .ref h _ => store[h]!
  | .failure k => s!"[failed: {repr k}]"

theorem reportText_ref (store : Array String) (h n : Nat) : reportText store (.ref h n) = store[h]! := rfl

theorem reportText_failure (store : Array String) (k : FailureKind) : reportText store (.failure k) = s!"[failed: {repr k}]" := rfl

/-- The report after a `report` action: the first one stays. -/
def firstReport (store : Array String) (p : Payload) : Option String → Option String
  | some r => some r
  | none => some (reportText store p)

theorem firstReport_keeps (store : Array String) (p : Payload) (r : String) : firstReport store p (some r) = some r := rfl

theorem firstReport_first (store : Array String) (p : Payload) : firstReport store p none = some (reportText store p) := rfl

/-- Whatever has been reported, a report action leaves one. -/
theorem firstReport_isSome (store : Array String) (p : Payload) (cur : Option String) : (firstReport store p cur).isSome = true := by
  cases cur <;> rfl

end LungSpec.HostDrive
