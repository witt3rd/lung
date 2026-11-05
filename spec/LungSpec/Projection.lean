import LungSpec.ChiefSettle
import LungSpec.Continuation
import LungSpec.Records
import LungSpec.Reading
/-! # The record as the machine sees it, and back (decision 0007: the projection leaves the handler)

The steward's task table and the chief's ask queue are lists of records (`LungSpec.Records`); the machine's steps (`Steward.verb`, `Chief.verb`) work on their own state
types. `Fleet.state`/`Fleet.sync`, `Chief.state`/`Chief.sync`, the "still in flight" test (written four times: in both handlers and in both of `Ports`' member
views, with **different sets**: the steward's included `held`, the chief's did not) and the orphan scan at start-up were handler code that chose which fields the
machine sees, which records a step changed, and which work blocks a finish. They are here, pure and total; a handler reads the world, applies these and writes.

* **A projection and its write-back are inverse** (`chiefSync_state_id`, `fleetSync_state_id`): sync after a state with no step in between changes no record, so a
  record is rewritten only when a step changed it (and `chiefState_issues`, `fleetState_ids`: the machine sees exactly the records there are, in order).
* **One definition of "in flight"** (`inFlight`: assigned, active or stalled): this is what blocks a finish (`unsettled_iff`; `finish_blocked` through
  `Continuation.finish_needs_settled`: a record in flight makes `mayFinish` false) and exactly what a fresh process reports as an orphan, since it started none of their
  members (`orphans_length`, `chief_orphan_names_each`, `fleet_orphan_names_each`: one line per record in flight, none for any other). A held ask waits for the principal
  and is settled enough to report (`held_not_in_flight`). The steward's old set included `held`; a steward's own verbs cannot hold (only the chief's `ask_principal`
  does), so no reachable state changes, and the one set is the chief's.
* **An orphan's advice is a verb the machine accepts** (`orphan_hint_legal`): the chief is told to `start_steward N` only when `Chief.verb` would start it in the state
  with nothing running. **This changes bytes where the old text was wrong**: a stalled ask, or an active one already restarted twice, was told to restart and met the
  refusal; it is told to ask the principal now.

What is **not** proved: that the handler's processes list is what is running (that is the spawner's contract); the wording's adequacy. `impl/Lung/ProjectionCheck.lean`
pins every string and the projections against the code this replaces. -/
namespace LungSpec.Projection
open LungSpec LungSpec.Records

/-- Work in flight: handed on and not yet finished, validated or stopped. A held ask is waiting for the principal, a done one for authority: settled enough. -/
def inFlight : Stage → Bool := Chief.inFlightStage

theorem held_not_in_flight : inFlight .held = false := rfl

/-! ## The chief -/

/-- The chief's state as the machine sees it: the queue and the processes alive. -/
def chiefState (maxItems nextKey : Nat) (items : List Item) (procs : List (Nat × String)) : Chief.State :=
  { maxItems, nextKey,
    items := items.map fun i => { issue := i.issue, task := i.task, hasReport := i.report != "", restarts := i.restarts },
    running := procs.map fun (n, kind) => (n, ChiefSettle.memberOfKind kind) }

/-- The records a step changed: the queue's items whose stage, hold key, steward or restarts differ from the state's. -/
def chiefSync (items : List Item) (st : Chief.State) : List Item :=
  st.items.filterMap fun it =>
    match items.find? (·.issue == it.issue) with
    | some i =>
      let key := it.task.key.getD 0
      let steward := it.task.author.getD i.steward
      if i.stage != it.task.stage || i.holdKey != key || i.steward != steward || i.restarts != it.restarts then
        some { i with stage := it.task.stage, holdKey := key, steward := steward, restarts := it.restarts }
      else none
    | none => none

theorem chiefState_issues (m k : Nat) (items : List Item) (procs : List (Nat × String)) :
    (chiefState m k items procs).items.map (·.issue) = items.map (·.issue) := by
  simp [chiefState, List.map_map, Function.comp_def]

/-- The queue holds one record per ask (`Chief.save` replaces, `Chief.open` keeps the last). -/
def UniqueIssues (items : List Item) : Prop := ∀ x ∈ items, ∀ y ∈ items, x.issue = y.issue → x = y

/-- **Sync after a projection writes nothing**: no step, no change, so a record is rewritten only when a step changed it. -/
theorem chiefSync_state_id (m k : Nat) (items : List Item) (procs : List (Nat × String)) (hu : UniqueIssues items) :
    chiefSync items (chiefState m k items procs) = [] := by
  simp only [chiefSync, chiefState, List.filterMap_map, List.filterMap_eq_nil_iff, Function.comp_def]
  intro x hx
  cases hf : items.find? (·.issue == x.issue) with
  | none => rfl
  | some j =>
    have hj : j = x := hu j (List.mem_of_find?_eq_some hf) x hx (by simpa using List.find?_some hf)
    subst hj
    cases hk : j.holdKey == 0 <;> cases hs : j.steward == 0 <;> simp_all [Item.task]

/-- The items that block a finish. -/
def unsettledItems (items : List Item) : List Item := items.filter (inFlight ·.stage)

theorem unsettled_iff (items : List Item) (i : Item) : i ∈ unsettledItems items ↔ i ∈ items ∧ (i.stage = .assigned ∨ i.stage = .active ∨ i.stage = .stalled) := by
  simp only [unsettledItems, List.mem_filter]
  cases h : i.stage <;> simp [inFlight, Chief.inFlightStage_assigned, Chief.inFlightStage_active, Chief.inFlightStage_stalled, Chief.inFlightStage_spawned, Chief.inFlightStage_held, Chief.inFlightStage_done, Chief.inFlightStage_failed, Chief.inFlightStage_retired]

/-- **A record in flight makes a finish impossible** (`Continuation.finish_needs_settled`, with the count of what the handler listed). -/
theorem finish_blocked (items : List Item) (vr vp : Bool) (h : unsettledItems items ≠ []) : mayFinish (unsettledItems items).length vr vp = false := by
  cases hm : mayFinish (unsettledItems items).length vr vp
  · rfl
  · have := finish_needs_settled hm
    exact absurd (List.length_eq_zero_iff.mp this) h

/-- What the verifier is told is still open, one line per ask. -/
def chiefOpenLine (i : Item) : String := "#" ++ toString i.issue ++ " is '" ++ Refusal.stageName i.stage ++ "'"

/-- Would `start_steward` be accepted for this ask by a chief with nothing running? (what a fresh process may tell the model) -/
def orphanOffers (maxItems nextKey : Nat) (items : List Item) (n : Nat) : Bool :=
  ChiefSettle.restartLegal (chiefState maxItems nextKey items []) n

/-- The orphan notice of an ask in flight that a fresh process has no steward for. `restart` says whether `start_steward` would be accepted. -/
def chiefOrphanLine (i : Item) (restart : Bool) : String :=
  "[recovered: ask #" ++ toString i.issue ++ " (" ++ i.title ++ ") is " ++ Refusal.stageName i.stage ++
    " in your record, but no steward of it is running (the process that ran it has stopped)." ++
    (if restart then " Restart it with start_steward " ++ toString i.issue ++ ", or ask the principal.]" else " It cannot be restarted from here: ask the principal.]")

/-- The notices a fresh chief starts with: one per ask in flight, in the queue's order; nothing runs, so a restart is offered where the machine accepts it. -/
def chiefOrphans (maxItems nextKey : Nat) (items : List Item) : List String :=
  (unsettledItems items).map fun i => chiefOrphanLine i (orphanOffers maxItems nextKey items i.issue)

theorem orphans_length (m k : Nat) (items : List Item) : (chiefOrphans m k items).length = (unsettledItems items).length := by
  simp [chiefOrphans]

theorem chiefOrphanLine_names (i : Item) (r : Bool) : ∃ b : String, chiefOrphanLine i r = "[recovered: ask #" ++ toString i.issue ++ b := by
  cases r
  · exact ⟨" (" ++ i.title ++ ") is " ++ Refusal.stageName i.stage ++ " in your record, but no steward of it is running (the process that ran it has stopped)." ++ " It cannot be restarted from here: ask the principal.]", by simp [chiefOrphanLine, String.append_assoc]⟩
  · exact ⟨" (" ++ i.title ++ ") is " ++ Refusal.stageName i.stage ++ " in your record, but no steward of it is running (the process that ran it has stopped)." ++ (" Restart it with start_steward " ++ toString i.issue ++ ", or ask the principal.]"), by simp [chiefOrphanLine, String.append_assoc]⟩

/-- **Every ask in flight is reported, naming its number.** -/
theorem chief_orphan_names_each (m k : Nat) (items : List Item) (i : Item) (h : i ∈ unsettledItems items) :
    ∃ s ∈ chiefOrphans m k items, ∃ b : String, s = "[recovered: ask #" ++ toString i.issue ++ b := by
  obtain ⟨b, hb⟩ := chiefOrphanLine_names i (orphanOffers m k items i.issue)
  exact ⟨_, List.mem_map_of_mem (f := fun i => chiefOrphanLine i (orphanOffers m k items i.issue)) h, b, hb⟩

/-- **The orphan's advice is legal**: it offers `start_steward` only where `Chief.verb` starts the steward with nothing running. -/
theorem orphan_hint_legal (m k : Nat) (items : List Item) (n : Nat) (h : orphanOffers m k items n = true) :
    ∃ n' sid, (Chief.verb (chiefState m k items []) (.startSteward n)).reply = .started n' sid := by
  unfold orphanOffers ChiefSettle.restartLegal at h
  cases hr : (Chief.verb (chiefState m k items []) (.startSteward n)).reply <;> simp [hr] at h
  exact ⟨_, _, rfl⟩

/-- An ask taken and never started, or active and restarted fewer than twice, is offered a restart; a stalled one is not (the machine refuses it). -/
theorem orphanOffers_stalled (m k : Nat) (items : List Item) (i : Item) (hf : items.find? (·.issue == i.issue) = some i) (hs : i.stage = .stalled) :
    orphanOffers m k items i.issue = false := by
  have hc : ((fun x : Chief.Item => x.issue == i.issue) ∘ fun j : Item => ({ issue := j.issue, task := j.task, hasReport := j.report != "", restarts := j.restarts } : Chief.Item))
      = fun j : Item => j.issue == i.issue := rfl
  have hfind : (chiefState m k items []).find i.issue = some { issue := i.issue, task := i.task, hasReport := i.report != "", restarts := i.restarts } := by
    simp only [Chief.State.find, chiefState, List.find?_map, hc, hf, Option.map_some]
  simp only [orphanOffers, ChiefSettle.restartLegal, Chief.verb]
  rw [hfind]
  simp [chiefState, hs, Item.task]

/-! ## The steward -/

/-- The steward's state as the machine sees it: the task slots and the processes alive. -/
def fleetState (maxTasks : Nat) (recs : List Rec) (procs : List (Nat × String)) : Steward.State :=
  { maxTasks,
    slots := recs.map fun r => { id := r.id, task := r.task, crewDone := r.crewDone, pr := r.pr },
    running := procs.map fun (id, kind) => (id, Reading.kindOf kind) }

/-- The records a step changed: the table's tasks whose stage, crew flag or pull request differ from the state's slot. -/
def fleetSync (recs : List Rec) (st : Steward.State) : List Rec :=
  st.slots.filterMap fun sl =>
    match recs.find? (·.id == sl.id) with
    | some r =>
      if r.stage != sl.task.stage || r.crewDone != sl.crewDone || r.pr != sl.pr then some { r with stage := sl.task.stage, crewDone := sl.crewDone, pr := sl.pr }
      else none
    | none => none

theorem fleetState_ids (m : Nat) (recs : List Rec) (procs : List (Nat × String)) : (fleetState m recs procs).slots.map (·.id) = recs.map (·.id) := by
  simp [fleetState, List.map_map, Function.comp_def]

/-- The table holds one record per task. -/
def UniqueIds (recs : List Rec) : Prop := ∀ x ∈ recs, ∀ y ∈ recs, x.id = y.id → x = y

/-- **Sync after a projection writes nothing.** -/
theorem fleetSync_state_id (m : Nat) (recs : List Rec) (procs : List (Nat × String)) (hu : UniqueIds recs) :
    fleetSync recs (fleetState m recs procs) = [] := by
  simp only [fleetSync, fleetState, List.filterMap_map, List.filterMap_eq_nil_iff, Function.comp_def]
  intro x hx
  cases hf : recs.find? (·.id == x.id) with
  | none => rfl
  | some j =>
    have hj : j = x := hu j (List.mem_of_find?_eq_some hf) x hx (by simpa using List.find?_some hf)
    subst hj
    simp [Rec.task]

/-- The tasks that block a finish: the same set as the chief's (`inFlight`). -/
def unsettledRecs (recs : List Rec) : List Rec := recs.filter (inFlight ·.stage)

theorem unsettledRecs_iff (recs : List Rec) (r : Rec) : r ∈ unsettledRecs recs ↔ r ∈ recs ∧ (r.stage = .assigned ∨ r.stage = .active ∨ r.stage = .stalled) := by
  simp only [unsettledRecs, List.mem_filter]
  cases h : r.stage <;> simp [inFlight, Chief.inFlightStage_assigned, Chief.inFlightStage_active, Chief.inFlightStage_stalled, Chief.inFlightStage_spawned, Chief.inFlightStage_held, Chief.inFlightStage_done, Chief.inFlightStage_failed, Chief.inFlightStage_retired]

theorem fleet_finish_blocked (recs : List Rec) (vr vp : Bool) (h : unsettledRecs recs ≠ []) : mayFinish (unsettledRecs recs).length vr vp = false := by
  cases hm : mayFinish (unsettledRecs recs).length vr vp
  · rfl
  · exact absurd (List.length_eq_zero_iff.mp (finish_needs_settled hm)) h

def fleetOpenLine (r : Rec) : String := "task " ++ toString r.id ++ " is '" ++ Refusal.stageName r.stage ++ "'"

/-- The orphan notice of a task in flight that a fresh process has no crew for. -/
def fleetOrphanLine (r : Rec) : String :=
  "[recovered: task #" ++ toString r.id ++ " is " ++ Refusal.stageName r.stage ++
    " in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task " ++ toString r.id ++
    ", then rework_task it or stop_task it.]"

def fleetOrphans (recs : List Rec) : List String := (unsettledRecs recs).map fleetOrphanLine

theorem fleet_orphans_length (recs : List Rec) : (fleetOrphans recs).length = (unsettledRecs recs).length := by
  simp [fleetOrphans]

theorem fleet_orphan_names_each (recs : List Rec) (r : Rec) (h : r ∈ unsettledRecs recs) :
    ∃ s ∈ fleetOrphans recs, ∃ b : String, s = "[recovered: task #" ++ toString r.id ++ b :=
  ⟨fleetOrphanLine r, List.mem_map_of_mem (f := fleetOrphanLine) h,
    " is " ++ Refusal.stageName r.stage ++ " in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task " ++ toString r.id ++
      ", then rework_task it or stop_task it.]", by simp [fleetOrphanLine, String.append_assoc]⟩

end LungSpec.Projection
