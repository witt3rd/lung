import LungSpec
/-! # The record and the machine, and the work in flight, byte for byte (decision 0007: the projection moved into the spec)

`LungSpec.Projection` decides which fields of the chief's queue and the steward's table the machine sees, which records a step changed, which work blocks a finish and what a fresh
process tells the model about the work its predecessor left in flight. The theorems there say a projection and its write-back are inverse, "in flight" is one set, every record
in flight is reported once, and an orphan's advice is a verb the machine accepts. They do not say the words are the old words, or that the old code decided as the spec does. This
suite pins both: the strings below were produced by the old handlers' expressions (copied, run by a script); the old write-back conditions are kept verbatim as `oldChiefChanged`
and `oldFleetChanged` and compared on every single-field change of a record; and the cases where behaviour changed are pinned as changes. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ProjectionCheck
open LungSpec LungSpec.Records LungSpec.Projection

def wild : String := "q\"uote \\ back\n\ttab é 日本 end"

/-- (issue, title, stage, the old orphan notice) -/
def chiefOrphanGolden : List (Nat × String × Stage × String) := [
  (7, "title", .spawned, "[recovered: ask #7 (title) is spawned in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 7, or ask the principal.]"),
  (123456789012, "q\"uote \\ back\n\u0009tab é 日本 end", .spawned, "[recovered: ask #123456789012 (q\"uote \\ back\n\u0009tab é 日本 end) is spawned in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 123456789012, or ask the principal.]"),
  (7, "title", .assigned, "[recovered: ask #7 (title) is assigned in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 7, or ask the principal.]"),
  (123456789012, "q\"uote \\ back\n\u0009tab é 日本 end", .assigned, "[recovered: ask #123456789012 (q\"uote \\ back\n\u0009tab é 日本 end) is assigned in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 123456789012, or ask the principal.]"),
  (7, "title", .active, "[recovered: ask #7 (title) is active in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 7, or ask the principal.]"),
  (123456789012, "q\"uote \\ back\n\u0009tab é 日本 end", .active, "[recovered: ask #123456789012 (q\"uote \\ back\n\u0009tab é 日本 end) is active in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 123456789012, or ask the principal.]"),
  (7, "title", .held, "[recovered: ask #7 (title) is held in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 7, or ask the principal.]"),
  (123456789012, "q\"uote \\ back\n\u0009tab é 日本 end", .held, "[recovered: ask #123456789012 (q\"uote \\ back\n\u0009tab é 日本 end) is held in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 123456789012, or ask the principal.]"),
  (7, "title", .stalled, "[recovered: ask #7 (title) is stalled in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 7, or ask the principal.]"),
  (123456789012, "q\"uote \\ back\n\u0009tab é 日本 end", .stalled, "[recovered: ask #123456789012 (q\"uote \\ back\n\u0009tab é 日本 end) is stalled in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 123456789012, or ask the principal.]"),
  (7, "title", .done, "[recovered: ask #7 (title) is done in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 7, or ask the principal.]"),
  (123456789012, "q\"uote \\ back\n\u0009tab é 日本 end", .done, "[recovered: ask #123456789012 (q\"uote \\ back\n\u0009tab é 日本 end) is done in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 123456789012, or ask the principal.]"),
  (7, "title", .failed, "[recovered: ask #7 (title) is failed in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 7, or ask the principal.]"),
  (123456789012, "q\"uote \\ back\n\u0009tab é 日本 end", .failed, "[recovered: ask #123456789012 (q\"uote \\ back\n\u0009tab é 日本 end) is failed in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 123456789012, or ask the principal.]"),
  (7, "title", .retired, "[recovered: ask #7 (title) is retired in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 7, or ask the principal.]"),
  (123456789012, "q\"uote \\ back\n\u0009tab é 日本 end", .retired, "[recovered: ask #123456789012 (q\"uote \\ back\n\u0009tab é 日本 end) is retired in your record, but no steward of it is running (the process that ran it has stopped). Restart it with start_steward 123456789012, or ask the principal.]")
]

/-- (id, stage, the old orphan notice) -/
def fleetOrphanGolden : List (Nat × Stage × String) := [
  (7, .spawned, "[recovered: task #7 is spawned in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 7, then rework_task it or stop_task it.]"),
  (123456789012, .spawned, "[recovered: task #123456789012 is spawned in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 123456789012, then rework_task it or stop_task it.]"),
  (7, .assigned, "[recovered: task #7 is assigned in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 7, then rework_task it or stop_task it.]"),
  (123456789012, .assigned, "[recovered: task #123456789012 is assigned in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 123456789012, then rework_task it or stop_task it.]"),
  (7, .active, "[recovered: task #7 is active in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 7, then rework_task it or stop_task it.]"),
  (123456789012, .active, "[recovered: task #123456789012 is active in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 123456789012, then rework_task it or stop_task it.]"),
  (7, .held, "[recovered: task #7 is held in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 7, then rework_task it or stop_task it.]"),
  (123456789012, .held, "[recovered: task #123456789012 is held in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 123456789012, then rework_task it or stop_task it.]"),
  (7, .stalled, "[recovered: task #7 is stalled in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 7, then rework_task it or stop_task it.]"),
  (123456789012, .stalled, "[recovered: task #123456789012 is stalled in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 123456789012, then rework_task it or stop_task it.]"),
  (7, .done, "[recovered: task #7 is done in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 7, then rework_task it or stop_task it.]"),
  (123456789012, .done, "[recovered: task #123456789012 is done in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 123456789012, then rework_task it or stop_task it.]"),
  (7, .failed, "[recovered: task #7 is failed in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 7, then rework_task it or stop_task it.]"),
  (123456789012, .failed, "[recovered: task #123456789012 is failed in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 123456789012, then rework_task it or stop_task it.]"),
  (7, .retired, "[recovered: task #7 is retired in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 7, then rework_task it or stop_task it.]"),
  (123456789012, .retired, "[recovered: task #123456789012 is retired in your record, but no crew process of it is running (the one that ran it has stopped). Look at it with read_task 123456789012, then rework_task it or stop_task it.]")
]

def chiefLines : List (Nat × Stage × String) := [
  (7, .spawned, "#7 is 'spawned'"),
  (123456789012, .spawned, "#123456789012 is 'spawned'"),
  (7, .assigned, "#7 is 'assigned'"),
  (123456789012, .assigned, "#123456789012 is 'assigned'"),
  (7, .active, "#7 is 'active'"),
  (123456789012, .active, "#123456789012 is 'active'"),
  (7, .held, "#7 is 'held'"),
  (123456789012, .held, "#123456789012 is 'held'"),
  (7, .stalled, "#7 is 'stalled'"),
  (123456789012, .stalled, "#123456789012 is 'stalled'"),
  (7, .done, "#7 is 'done'"),
  (123456789012, .done, "#123456789012 is 'done'"),
  (7, .failed, "#7 is 'failed'"),
  (123456789012, .failed, "#123456789012 is 'failed'"),
  (7, .retired, "#7 is 'retired'"),
  (123456789012, .retired, "#123456789012 is 'retired'")
]

def fleetLines : List (Nat × Stage × String) := [
  (7, .spawned, "task 7 is 'spawned'"),
  (123456789012, .spawned, "task 123456789012 is 'spawned'"),
  (7, .assigned, "task 7 is 'assigned'"),
  (123456789012, .assigned, "task 123456789012 is 'assigned'"),
  (7, .active, "task 7 is 'active'"),
  (123456789012, .active, "task 123456789012 is 'active'"),
  (7, .held, "task 7 is 'held'"),
  (123456789012, .held, "task 123456789012 is 'held'"),
  (7, .stalled, "task 7 is 'stalled'"),
  (123456789012, .stalled, "task 123456789012 is 'stalled'"),
  (7, .done, "task 7 is 'done'"),
  (123456789012, .done, "task 123456789012 is 'done'"),
  (7, .failed, "task 7 is 'failed'"),
  (123456789012, .failed, "task 123456789012 is 'failed'"),
  (7, .retired, "task 7 is 'retired'"),
  (123456789012, .retired, "task 123456789012 is 'retired'")
]

/-- The old write-back conditions, verbatim (`Chief.sync`, `Fleet.sync`). -/
def oldChiefChanged (i : Item) (it : Chief.Item) : Bool :=
  let key := it.task.key.getD 0
  let steward := it.task.author.getD i.steward
  i.stage != it.task.stage || i.holdKey != key || i.steward != steward || i.restarts != it.restarts
def oldFleetChanged (r : Rec) (sl : Steward.Slot) : Bool := r.stage != sl.task.stage || r.crewDone != sl.crewDone || r.pr != sl.pr

def item (n : Nat) (st : Stage) (restarts : Nat := 0) (holdKey : Nat := 0) (steward : Nat := 0) (title := "t") : Item :=
  { issue := n, title, intent := "i", doneWhen := "d", stage := st, restarts, holdKey, steward }

def rec (n : Nat) (st : Stage) (crewDone := false) (pr := "") (author := 0) : Rec :=
  { id := n, goal := "g", doneWhen := "d", delivery := "pr", autonomy := "edit", stage := st, author, crewDone, pr }

def selfTest : IO UInt32 := do
  let mut bad := 0
  for (n, t, st, want) in chiefOrphanGolden do
    let i := item n st (title := t)
    if chiefOrphanLine i true != want then IO.eprintln s!"[projection] chief orphan #{n} {Refusal.stageName st}: wanted {want}, got {chiefOrphanLine i true}"; bad := bad + 1
  for (n, st, want) in fleetOrphanGolden do
    if fleetOrphanLine (rec n st) != want then IO.eprintln s!"[projection] fleet orphan #{n} {Refusal.stageName st}"; bad := bad + 1
  for (n, st, want) in chiefLines do
    if chiefOpenLine (item n st) != want then IO.eprintln s!"[projection] chief open line #{n}"; bad := bad + 1
  for (n, st, want) in fleetLines do
    if fleetOpenLine (rec n st) != want then IO.eprintln s!"[projection] fleet open line #{n}"; bad := bad + 1
  -- what is in flight: the chief's old set, and the steward's old set without `held` (a steward's own verbs cannot hold)
  let chiefOld (st : Stage) := st == .assigned || st == .active || st == .stalled
  let fleetOld (st : Stage) := st == .assigned || st == .active || st == .held || st == .stalled
  for st in Stage.all do
    if inFlight st != chiefOld st then IO.eprintln s!"[projection] in flight {Refusal.stageName st}"; bad := bad + 1
    if inFlight st != (fleetOld st && st != .held) then IO.eprintln s!"[projection] steward in flight {Refusal.stageName st}"; bad := bad + 1
  -- the fresh chief's notices: unchanged where the restart is legal, the ask the principal where it is not (stalled; active, restarted twice)
  let items := [item 1 .assigned, item 2 .active 0, item 3 .active 1, item 4 .active 2, item 5 .stalled, item 6 .held 0 3, item 7 .done, item 8 .failed, item 9 .retired, item 10 .spawned]
  let notices := chiefOrphans 5 4 items
  let same (i : Item) := chiefOrphanLine i true
  let changed (i : Item) := chiefOrphanLine i false
  let want := [same (item 1 .assigned), same (item 2 .active), same (item 3 .active), changed (item 4 .active), changed (item 5 .stalled)]
  if notices != want then IO.eprintln s!"[projection] the fresh chief's notices: {notices}"; bad := bad + 1
  if changed (item 5 .stalled) != "[recovered: ask #5 (t) is stalled in your record, but no steward of it is running (the process that ran it has stopped). It cannot be restarted from here: ask the principal.]" then
    IO.eprintln "[projection] the notice that changed"; bad := bad + 1
  -- the steward's fresh notices and what blocks a finish
  let recs := [rec 1 .assigned, rec 2 .active, rec 3 .held, rec 4 .stalled, rec 5 .done, rec 6 .failed, rec 7 .retired, rec 8 .spawned]
  if (fleetOrphans recs) != [fleetOrphanLine (rec 1 .assigned), fleetOrphanLine (rec 2 .active), fleetOrphanLine (rec 4 .stalled)] then
    IO.eprintln "[projection] the steward's fresh notices"; bad := bad + 1
  if (unsettledRecs recs).map (·.id) != [1, 2, 4] || (unsettledItems items).map (·.issue) != [1, 2, 3, 4, 5] then IO.eprintln "[projection] unsettled"; bad := bad + 1
  -- the projection and its write-back against the old conditions, on every single-field change of a record
  let its := [item 1 .assigned, item 2 .active 1 0 21, item 3 .held 0 5 31, item 4 .done 2 5 41]
  let st := chiefState 5 6 its [(1, "steward"), (2, "validator")]
  if st.running != [(1, .steward), (2, .validator)] || st.nextKey != 6 || st.maxItems != 5 then IO.eprintln "[projection] chief state"; bad := bad + 1
  if (chiefSync its st).length != 0 then IO.eprintln "[projection] sync after state wrote"; bad := bad + 1
  let tweak (f : Chief.Item → Chief.Item) : Chief.State := { st with items := st.items.map f }
  let variants : List (Chief.Item → Chief.Item) := [
    id, fun x => { x with task := { x.task with stage := .done } }, fun x => { x with task := { x.task with key := some 9 } }, fun x => { x with task := { x.task with key := none } },
    fun x => { x with task := { x.task with author := some 99 } }, fun x => { x with task := { x.task with author := none } }, fun x => { x with restarts := x.restarts + 1 },
    fun x => { x with hasReport := !x.hasReport }]
  for f in variants do
    let st2 := tweak f
    let got := chiefSync its st2
    let wantSaved := its.filterMap fun i => (st2.items.find? (·.issue == i.issue)).bind fun it => if oldChiefChanged i it then some i.issue else none
    if got.map (·.issue) != wantSaved then IO.eprintln s!"[projection] chief sync saved {got.map (·.issue)}, the old condition {wantSaved}"; bad := bad + 1
  let rs := [rec 1 .assigned, rec 2 .active true "https://h/p/1" 21, rec 3 .done false "" 31]
  let fst := fleetState 3 rs [(1, "crew"), (2, "validator"), (3, "land"), (4, "deliver"), (5, "anything")]
  if fst.running != [(1, .crew), (2, .validator), (3, .land), (4, .deliver), (5, .land)] || fst.maxTasks != 3 then IO.eprintln "[projection] steward state"; bad := bad + 1
  if (fleetSync rs fst).length != 0 then IO.eprintln "[projection] steward sync after state wrote"; bad := bad + 1
  let fvariants : List (Steward.Slot → Steward.Slot) := [id, fun x => { x with task := { x.task with stage := .done } }, fun x => { x with crewDone := !x.crewDone }, fun x => { x with pr := x.pr ++ "x" }]
  for f in fvariants do
    let st2 : Steward.State := { fst with slots := fst.slots.map f }
    let got := fleetSync rs st2
    let wantSaved := rs.filterMap fun r => (st2.slots.find? (·.id == r.id)).bind fun sl => if oldFleetChanged r sl then some r.id else none
    if got.map (·.id) != wantSaved then IO.eprintln s!"[projection] steward sync saved {got.map (·.id)}, the old condition {wantSaved}"; bad := bad + 1
  if bad == 0 then IO.println s!"projection: {chiefOrphanGolden.length + fleetOrphanGolden.length + chiefLines.length + fleetLines.length} notices and lines, the in-flight set, the write-back against the old conditions and the changed advice: ok"
  return if bad == 0 then 0 else 1

end Lung.ProjectionCheck
