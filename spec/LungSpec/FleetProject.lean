import LeanJson.Compat
import LungSpec.FleetView
import LungSpec.PoolRowsRead
import LungSpec.Charter
import LungSpec.Requeue
import LungSpec.PoolEvent
/-! # LungSpec.FleetProject: the projection from the pool's rows to the console's `FleetView` sections (decisions 0054 principle 2, 0055 consequence 4), as a pure spec

`FleetView` says what a view IS (keyed sections, a delta between two views); this module says what the pool's rows MAKE of it, as
proved functions of typed rows, a charter and a time that is a PARAMETER (`now`): nothing here reads a clock, a file or a word of prose.

THE ROW THE BOARD NEEDS (agreed with the console's TypeScript contract; names are the JSON keys): `QueueRow` = `id`, `project`, `title`, `state` (`ready` | `held` | `claimed` | `landed` | `blocked` | `cancelled`), `priority`,
`class`, `holder` (or null), `deps`, `block_kind` (or null), `at` (epoch seconds of the last state change), `spent_pico`, `wall_seconds`, `landed_sha` (each or null); key = `id`. `DigestLine` = `project`, `line`; key = `project`.

THE INPUTS (typed; the readers `liveOf` and `finishedOf` build them from the store's JSON rows, by `PoolRowsRead`'s own readers plus the fields below):
* `Live`: a snapshot row (`PoolRowsRead.Snap`, whose body already carries id, deps, class and priority) plus `project` and `intent` of the body, and an optional `Run` (instance, phase, spend so far, claim time) that the caller merges from the
  host's run record. The title is the first line of `intent`, DISPLAY ONLY: no state, count or alert is ever computed from it.
* `Finished`: an outcome row (`PoolRowsRead.Out`) with its `Fate` (`landed sha` | `blocked kind` | `cancelled`) and the typed numbers its body carries (`spentPico`, `wallS`) and `project`.
EXTENSION (marked): `PoolRowsRead.Body` does not read `project` or `intent`, and `PoolRowsRead.Out` does not read `kind`, `landedSha`, `spentPico`, `wallS` or `project`. Rather than change those records (their theorems and the impl that
re-exports them), `liveOf` and `finishedOf` read the extra fields beside them, optional where the store may omit them, by the same `PoolRowsRead.text?` and `number?` readers.

THE MAPPING OF STATES (total: `ofPool` is a function on EVERY `VbmDispatcher.Pool.State`, so each pool state has exactly one board state): `pending` is `ready` when every dependency has landed and nothing holds it, else `held`; `claimed`, `running` and `gated`
are `claimed`; `landed` is `landed`; `blocked k` and `needsClarification` are `blocked`; `cancelled` is `cancelled`. A finished item that ended `done` (not landed) or `needsClarification` is `blocked`, its kind the row's own `kind` word or else the ending's own
name. A `pending` item with a dependency that ended blocked or cancelled is `blocked` with kind `depFailed` (one hop: the dependency's own row). A delayed row with no holder is `held`; an exhausted row is `blocked` with kind `lost`.

Proved (each beside a witness): `uniq_nodup`, `mem_uniq` (the dedup of ids); `queueRows_ids`, `queueRows_nodup`, `queueRows_length` (exactly one row per distinct item id; keys distinct); `mem_itemIds` (every live id and every finished id has its row);
`QState.name_injective`, `ofPool_total`, `ofPool_landed_iff`, `stateKind_ofPool`, `fateState_ofPool` (the state mapping is total, one board state each, and the board's states are the pool's); `tally_get`, `tally_total`, `projectRow_counts`,
`portfolio_total` (the counts of a `ProjectRow` are exactly the counts of that project's rows, and the six counts add up to the number of its rows); `queueRows_finished_sha`, `queueRows_landed_row`, `queueRows_sha_landed`, `queueRows_ready_no_sha`,
`queueRows_blocked_kind` (a landed row carries the outcome's sha, or a null one when the outcome has none: outcomes recorded before `landedSha` existed; only a landed row has a sha, a ready row none, a blocked row a kind); `workerRows_length`, `workerRows_claimed` (one worker row per claimed item); `spentOf_budget`, `spentOf_no_budget`, `budgetPicoOf_charter` (spend within the
charter's period, in pico-dollars); `trendRows_length`, `trendRows_whole` (a trend point per whole bucket, the bucket an input); `digestRows_lines` (one line per project, `FleetView.digestLine`); `view_congr`, `view_queue_ignores_now` (the view
is a function of its inputs); `view_nodupKeys` (each section's keys are distinct, `FleetView.nodupKeys`); `view_delta_apply` (the delta between two successive views is `FleetView.diff`, and applying it to the old view gives the new one by lookup:
`FleetView.diff_apply`).
WHAT AN ALERT MEANS (`needsPerson`, `alertOf`, `alertRows`; decided HERE, the console only renders): an alert is a blocked item that needs a person NOW, or a stale lease. A block is NOT an alert when it is superseded (a landed `<id>-retry`, or REPLACED: a later row of the same project and non-empty title that landed or is in flight, `replaced`; the item resubmitted under a new id; `superseded`),
when a retry of it is `ready` or `claimed` (`retryInFlight`), when its kind is in the profile's `fleet_auto_retry_kinds` and a retry row of it exists (`retryExists`; absent key means the EMPTY list; a block of such a kind with NO retry row IS an alert, and a retry that blocks again is its own alert), when it is older than `fleet_alert_window_seconds`
(`recent`; absent means NO window) or when it is cancelled. Each alert row carries `kind`, `subject`, `since`, `title` and `project`. Proved: `alertOf_blocked`, `alertOf_unblocked`, `alertOf_cancelled`, `needsPerson_landedRetry`, `needsPerson_landedSameTitle`, `replaced_iff`, `needsPerson_replaced`, `replaced_empty_title`, `replaced_not_later`, `replaced_other_project`, `alertOf_title` (the alert's title is its row's), `needsPerson_inFlight`, `needsPerson_autoRetried`, `needsPerson_stale`, `needsPerson_iff`,
`needsPerson_no_retry`, `recent_no_window`, `recent_in_window`, `alertRows_subjects`; `projectRow_counts` (a portfolio row's `alerts` is exactly the number of alert rows naming its project); WORKERS: `workerRows_idle` (`idle_seconds` is `now` minus the activity time the I/O read for the item, null when none was), `workerRows_spent` (the spend is the run record's, null when not recorded), `claimedItems_workers`.
`Extras` carries the profile's two keys and the activity times as DATA. `view_congr` and `view_delta_apply` hold with them.
REFUSED ROWS (an unreadable row is an alert, never the end of the view): `readLine`/`readAll` read each line, `accepted` and `refused` split them; `readAll_length`, `accepted_refused_length` (every line is accepted or refused, once), `accepted_readAll_filter` and `viewOfParsed_refusal_irrelevant` (refusing a row changes nothing about the
other rows' keys or values: the accepted rows and the queue, workers and trend are exactly those of the input without the refused lines), `refused_pos`, `refused_pos_nodup`, `Unreadable.subject_injective`, `viewOfParsed_alerts_nodupKeys` (each refused row is exactly one `unreadableRow` alert, with distinct keys),
`viewBad_mem`, `viewBad_alerts`, `viewBad_alerts_length`, `viewBad_rows`, `viewBad_nil`, `viewBad_only_bad` (a view of only refused rows has empty queue sections and one alert per row), `portfolioWith_alerts`, `portfolioWith_projects`, `portfolioWith_unnamed` (a refused row that names its project is counted in that project's portfolio row, one that names none is in the alerts section only);
`fateOfEnding_landed`, `fateOfEnding_landed_iff`, `fateState_ofPool` (a landed ending carries the outcome's sha or none; the reader refuses nothing for want of one). The alert row's extra fields `reason`, `message_id` and `project` are ignored by the console's decoder; the delta of the alerts section is `FleetView.diff` as for every section (`view_delta_apply`).

Not proved: that the store's rows are the rows the readers are given, that the caller's `Run` is the host's run record, and `Faithful` (a hypothesis of `diff_apply`, true of any row built once). Honest gaps, each a typed field the store does not yet write:
the snapshot has no claim time (`lung.hold.at`), so a claimed row's `at` and a worker's seconds since the claim fall back on the enqueue time unless a `Run` says; a finished item with no live row has no `class`, `priority`, `deps` or `title`. -/
namespace LungSpec.FleetProject
open LeanJson.Compat LungSpec.PoolRowsRead LungSpec.FleetView

/-! ## The board's states and the mapping from the pool's -/

/-- The six states of the board. -/
inductive QState where
  | ready | held | claimed | landed | blocked | cancelled
  deriving DecidableEq, Repr

/-- The word the console reads. -/
def QState.name : QState → String
  | .ready => "ready" | .held => "held" | .claimed => "claimed" | .landed => "landed" | .blocked => "blocked" | .cancelled => "cancelled"

theorem QState.name_injective (a b : QState) (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- THE MAPPING, total: every pool state is exactly one board state. `met` says every dependency has landed, `held` that a hold keeps a pending item back. -/
def ofPool (met held : Bool) : VbmDispatcher.Pool.State → QState
  | .pending => if met && !held then .ready else .held
  | .claimed _ => .claimed
  | .running _ => .claimed
  | .gated _ _ => .claimed
  | .landed _ => .landed
  | .blocked _ => .blocked
  | .needsClarification => .blocked
  | .cancelled => .cancelled

/-- Total: every pool state lands on one of the six words, and a word names one board state. -/
theorem ofPool_total (met held : Bool) (s : VbmDispatcher.Pool.State) :
    (ofPool met held s).name ∈ ["ready", "held", "claimed", "landed", "blocked", "cancelled"] := by
  cases s <;> simp only [ofPool] <;> (try split) <;> simp [QState.name]

/-- Only a landed pool state is a landed board state. -/
theorem ofPool_landed_iff (met held : Bool) (s : VbmDispatcher.Pool.State) :
    ofPool met held s = .landed ↔ ∃ ev, s = .landed ev := by
  cases s <;> simp only [ofPool] <;> (try split) <;> simp

example : ofPool true false .pending = .ready ∧ ofPool false false .pending = .held ∧ ofPool true true .pending = .held := by decide
example : ofPool true false .needsClarification = .blocked ∧ ofPool true false .cancelled = .cancelled ∧ ofPool true false (.blocked .lost) = .blocked := by decide
example : ofPool true false (.claimed ⟨0⟩) = .claimed ∧ ofPool true false (.landed ⟨[]⟩) = .landed := by decide

/-! ## The typed inputs and their readers (the marked extension) -/

/-- What the host's run record says about a claimed item: its instance, the phase it is in, what it has spent so far (pico-dollars) and when it was claimed (epoch seconds). The caller merges it; the snapshot does not carry it. -/
structure Run where
  «instance» : String
  phase : String
  spentPico : Nat
  claimedAt : Nat
  deriving DecidableEq, Repr

/-- A live message of the queue: the snapshot row, the project and the intent of its body, and the run record when the caller has one. -/
structure Live where
  snap : Snap
  project : String
  intent : String
  run : Option Run := none
  deriving DecidableEq, Repr

/-- How an item ended: a finding (not a code delivery), landed, blocked, or cancelled. -/
inductive Fate where
  | finding
  | landed (sha : Option String)
  | blocked (kind : String)
  | cancelled
  deriving DecidableEq, Repr

/-- A finished item: the outcome row's own fields and the typed numbers its body carries (`none` when the worker did not report one). -/
structure Finished where
  msg : Nat
  id : Option String
  host : String
  tick : Nat
  fate : Fate
  project : Option String
  spentPico : Option Nat
  wallS : Option Nat
  /-- What the item was, when the outcome's body carries it: the `what` the claim records (the item's intent), else an `intent` (display only: its first line is the row's title, so that an alert says WHAT the item was and a resubmission is recognised). `none` when the outcome has none. -/
  intent : Option String := none
  /-- Where the wall time went, when the outcome's body carries `stagesS` (`PoolEvent.Stages`); `none` for an outcome of before the field. -/
  stages : Option PoolEvent.Stages := none
  deriving DecidableEq, Repr

/-- The fate an ending and its two typed words give, TOTAL. A landed ending carries the sha the outcome named, or none: outcomes recorded before the `landedSha` field existed are landed rows with a null sha (the contract's `landed_sha` is `string | null`), never a refusal. `done` and `needsClarification` are not landed: blocked, the row's own kind or else the ending's own name. -/
def fateOfEnding : Ending → Option String → Option String → Fate
  | .landed, _, sha => .landed sha
  | .blocked, kind, _ => .blocked (kind.getD "blocked")
  | .done, kind, _ => .blocked (kind.getD "done")
  | .finding, _, _ => .finding
  | .needsClarification, kind, _ => .blocked (kind.getD "needsClarification")
  | .cancelled, _, _ => .cancelled

/-- A number that may be absent or null (the store writes null for "not reported"); a present non-number is refused. -/
def number? (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok _ => (number j k).map some

/-- A live row, typed: `PoolRowsRead.snapOf` and the body's `project` (required) and `intent` (display only: absent is empty). -/
def liveOf (j : Json) : Except String Live := do
  let s ← snapOf j
  let b ← record j "body"
  return { snap := s, project := ← text b "project", intent := (← text? b "intent").getD "" }

/-- A finished row, typed: `PoolRowsRead.outOf` and the body's `kind`, `landedSha`, `project`, `spentPico`, `wallS` and `what` (or `intent`; optional). A landed outcome with no `landedSha` is a landed fate with no sha. -/
def finishedOf (j : Json) : Except String Finished := do
  let o ← outOf j
  let b ← record j "body"
  let kind ← text? b "kind"
  let sha ← text? b "landedSha"
  let what ← text? b "what"
  let intent ← text? b "intent"
  return { msg := o.msg, id := o.id, host := o.host, tick := o.tick, fate := fateOfEnding o.ending kind sha, project := ← text? b "project",
           spentPico := ← number? b "spentPico", wallS := ← number? b "wallS", intent := what.orElse fun _ => intent, stages := PoolEvent.Stages.ofBody b }

/-- A landed ending carries exactly the sha the outcome named, present or absent: the reader refuses nothing for want of one. -/
theorem fateOfEnding_landed (k : Option String) (sha : Option String) : fateOfEnding .landed k sha = .landed sha := rfl

/-- Only a landed ending has a landed fate. -/
theorem fateOfEnding_landed_iff (e : Ending) (k s : Option String) : (∃ x, fateOfEnding e k s = .landed x) ↔ e = .landed := by
  cases e <;> simp [fateOfEnding]

/-! ## One row per item -/

/-- The ids without repeats, first occurrence first. -/
def uniq : List String → List String
  | [] => []
  | x :: xs => x :: (uniq xs).filter (fun y => y != x)

theorem mem_uniq (y : String) : ∀ l : List String, y ∈ uniq l ↔ y ∈ l
  | [] => by simp [uniq]
  | x :: xs => by
    by_cases h : y = x
    · subst h; simp [uniq]
    · simp [uniq, h, mem_uniq y xs]

theorem uniq_nodup : ∀ l : List String, (uniq l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    refine List.nodup_cons.2 ⟨by simp [List.mem_filter], (uniq_nodup xs).filter _⟩

example : uniq ["a", "b", "a", "c", "b"] = ["a", "b", "c"] := by decide +kernel

/-- The first line of a text, for display only. -/
def firstLine (s : String) : String := String.ofList (s.toList.takeWhile (fun c => c != '\n'))

example : firstLine "fix it\nmore words" = "fix it" := by decide +kernel
example : firstLine "" = "" := by decide +kernel

/-- An item as the rows say it, before its dependencies are looked at. -/
inductive PState where
  | finding
  | pending (delayed : Bool)
  | claimed (host : String)
  | landed (sha : Option String)
  | blocked (kind : String)
  | cancelled
  deriving DecidableEq, Repr

def PState.isLanded : PState → Bool
  | .landed _ => true
  | _ => false

/-- Ended blocked or cancelled: a dependent of it cannot run. -/
def PState.isFailed : PState → Bool
  | .blocked _ => true
  | .cancelled => true
  | _ => false

def PState.holder : PState → Option String
  | .claimed h => some h
  | _ => none

def PState.sha : PState → Option String
  | .landed s => s
  | _ => none

def PState.delayed : PState → Bool
  | .pending d => d
  | _ => false

/-- The pool state this stands for (a blocked row's kind is carried beside it: `stateOf` too keeps none). -/
def PState.toPool : PState → VbmDispatcher.Pool.State
  | .finding => .needsClarification
  | .pending _ => .pending
  | .claimed _ => .claimed ⟨0⟩
  | .landed _ => .landed ⟨[]⟩
  | .blocked _ => .blocked .lost
  | .cancelled => .cancelled

def Fate.toP : Fate → PState
  | .finding => .finding
  | .landed s => .landed s
  | .blocked k => .blocked k
  | .cancelled => .cancelled

/-- An item before dependencies: everything a row of the board says except `state` and `block_kind` of a pending item. -/
structure Pre where
  id : String
  project : String
  title : String
  priority : Nat
  cls : String
  deps : List String
  st : PState
  «at» : Nat
  spentPico : Option Nat
  wallS : Option Nat
  /-- The lease's expiry, when the lease lapsed and nobody took the item again. -/
  stale : Option Nat
  claimedAt : Nat
  run : Option Run
  stages : Option PoolEvent.Stages := none
  deriving DecidableEq, Repr

/-- The item a live row is, by the snapshot's own columns (`Row.entry?`: visible and not exhausted is pending, visible and exhausted is a lost block, not visible with a holder is claimed, not visible with none is a delayed send). -/
def preOfLive (l : Live) : Pre :=
  let s := l.snap
  let claimed := (l.run.map (·.claimedAt)).getD s.enq
  { id := s.body.id, project := l.project, title := firstLine l.intent, priority := s.body.priority, cls := s.body.cls.name, deps := s.body.deps,
    st := if s.visible then (if s.exhausted then .blocked "lost" else .pending false) else (match s.host with | some h => .claimed h | none => .pending true),
    «at» := if s.visible then (if s.gen = 0 then s.enq else s.vt) else (match s.host with | some _ => claimed | none => s.enq),
    spentPico := l.run.map (·.spentPico), wallS := none,
    stale := if s.visible && !s.exhausted && decide (0 < s.gen) && s.host.isSome then some s.vt else none,
    claimedAt := claimed, run := l.run }

/-- The item a finished row is (its id given; no live row, so no class, priority or deps; its title is the first line of the intent the outcome carries, empty when it carries none). -/
def preOfFin (id : String) : Option Finished → Pre
  | some f => { id := id, project := f.project.getD "", title := firstLine (f.intent.getD ""), priority := 0, cls := "", deps := [], st := f.fate.toP, «at» := f.tick,
                spentPico := f.spentPico, wallS := f.wallS, stale := none, claimedAt := f.tick, run := none, stages := f.stages }
  | none => { id := id, project := "", title := "", priority := 0, cls := "", deps := [], st := .cancelled, «at» := 0,
              spentPico := none, wallS := none, stale := none, claimedAt := 0, run := none }

/-- The ids of all items: every live row's and every finished row's, once each. -/
def itemIds (lives : List Live) (fins : List Finished) : List String :=
  uniq (lives.map (·.snap.body.id) ++ fins.filterMap (·.id))

/-- The item of an id: its live row if it has one, else its last finished row (as `pool/pool-fold`: the last says how it ended). -/
def preFor (lives : List Live) (fins : List Finished) (id : String) : Pre :=
  match lives.find? (fun l => l.snap.body.id == id) with
  | some l => { preOfLive l with id := id }
  | none => preOfFin id (fins.filter (fun f => f.id == some id)).getLast?

def pres (lives : List Live) (fins : List Finished) : List Pre := (itemIds lives fins).map (preFor lives fins)

theorem mem_itemIds (lives : List Live) (fins : List Finished) (id : String) :
    id ∈ itemIds lives fins ↔ (∃ l ∈ lives, l.snap.body.id = id) ∨ (∃ f ∈ fins, f.id = some id) := by
  simp only [itemIds, mem_uniq, List.mem_append, List.mem_map, List.mem_filterMap]

theorem preFor_id (lives : List Live) (fins : List Finished) (id : String) : (preFor lives fins id).id = id := by
  unfold preFor
  split
  · rfl
  · cases (fins.filter (fun f => f.id == some id)).getLast? <;> rfl

theorem itemIds_nodup (lives : List Live) (fins : List Finished) : (itemIds lives fins).Nodup := uniq_nodup _

/-- Whether every dependency has landed (a dependency that names no item has not). -/
def landedIn (ps : List Pre) (d : String) : Bool := ps.any fun q => q.id == d && q.st.isLanded

/-- Whether a dependency ended blocked or cancelled. -/
def failedIn (ps : List Pre) (d : String) : Bool := ps.any fun q => q.id == d && q.st.isFailed

/-- The board state and block kind of an item, given whether its dependencies landed and whether one failed. -/
def stateKind (st : PState) (met failed : Bool) : QState × Option String :=
  match st with
  | .pending delayed => if failed then (.blocked, some "depFailed") else if delayed || !met then (.held, none) else (.ready, none)
  | .claimed _ => (.claimed, none)
  | .landed _ => (.landed, none)
  -- The six-state code board has no 'reported' state. This cannot unlock
  -- publication; distinguish it from failed work and omit it from alerts.
  | .finding => (.blocked, some "finding")
  | .blocked k => (.blocked, some k)
  | .cancelled => (.cancelled, none)

/-- The board's mapping IS `ofPool` on the pool state the item stands for (a pending item none of whose dependencies failed). -/
theorem stateKind_ofPool (st : PState) (met : Bool) : (stateKind st met false).1 = ofPool met st.delayed st.toPool := by
  cases st with
  | finding => rfl
  | pending d => cases d <;> cases met <;> simp [stateKind, ofPool, PState.delayed, PState.toPool]
  | claimed h => simp [stateKind, ofPool, PState.toPool]
  | landed h => simp [stateKind, ofPool, PState.toPool]
  | blocked h => simp [stateKind, ofPool, PState.toPool]
  | cancelled => simp [stateKind, ofPool, PState.toPool]

/-- A finished item's board state is the mapping of `PoolRowsRead.stateOf` of its ending (for the endings a fate is made of). -/
theorem fateState_ofPool (e : Ending) (k s : Option String) (met held : Bool) :
    (stateKind (fateOfEnding e k s).toP met false).1 = ofPool met held (stateOf e) := by
  cases e <;> simp_all [fateOfEnding, stateKind, ofPool, stateOf, Fate.toP]

/-- A row of the board. -/
structure QueueRow where
  id : String
  project : String
  title : String
  state : QState
  priority : Nat
  cls : String
  holder : Option String
  deps : List String
  blockKind : Option String
  «at» : Nat
  spentPico : Option Nat
  wallSeconds : Option Nat
  landedSha : Option String
  stages : Option PoolEvent.Stages := none
  deriving DecidableEq, Repr

/-- The board row of an item, its dependencies looked up among all the items. -/
def finalRow (ps : List Pre) (p : Pre) : QueueRow :=
  let sk := stateKind p.st (p.deps.all (landedIn ps)) (p.deps.any (failedIn ps))
  { id := p.id, project := p.project, title := p.title, state := sk.1, priority := p.priority, cls := p.cls, holder := p.st.holder, deps := p.deps,
    blockKind := sk.2, «at» := p.«at», spentPico := p.spentPico, wallSeconds := p.wallS, landedSha := p.st.sha, stages := p.stages }

/-- THE BOARD: one row per distinct item id. -/
def queueRows (lives : List Live) (fins : List Finished) : List QueueRow :=
  let ps := pres lives fins
  ps.map (finalRow ps)

/-! ## What a board row says about itself -/

theorem finalRow_id (ps : List Pre) (p : Pre) : (finalRow ps p).id = p.id := rfl

/-- Exactly one row per distinct item id: the board's ids are the items' ids, in order. -/
theorem queueRows_ids (lives : List Live) (fins : List Finished) :
    (queueRows lives fins).map (·.id) = itemIds lives fins := by
  unfold queueRows pres
  rw [List.map_map, List.map_map]
  calc _ = (itemIds lives fins).map id := by
        apply List.map_congr_left
        intro i _
        simp [Function.comp, finalRow, preFor_id]
    _ = _ := List.map_id _

/-- The keys of the board are distinct: the board has exactly one row per distinct item id. -/
theorem queueRows_nodup (lives : List Live) (fins : List Finished) : ((queueRows lives fins).map (·.id)).Nodup := by
  rw [queueRows_ids]; exact itemIds_nodup lives fins

theorem queueRows_length (lives : List Live) (fins : List Finished) : (queueRows lives fins).length = (itemIds lives fins).length := by
  simpa using congrArg List.length (queueRows_ids lives fins)

/-- Every live id and every finished id has its row. -/
theorem queueRows_mem (lives : List Live) (fins : List Finished) (id : String) :
    (∃ r ∈ queueRows lives fins, r.id = id) ↔ (∃ l ∈ lives, l.snap.body.id = id) ∨ (∃ f ∈ fins, f.id = some id) := by
  rw [← mem_itemIds, ← queueRows_ids]
  simp

theorem stateKind_landed (st : PState) (met failed : Bool) : (stateKind st met failed).1 = .landed ↔ st.isLanded = true := by
  cases st <;> simp [stateKind, PState.isLanded] <;> (try split) <;> (try split) <;> simp

/-- Only a landed item has a sha (a landed item may have none). -/
theorem sha_some_landed (st : PState) (s : String) (h : st.sha = some s) : st.isLanded = true := by
  cases st <;> simp_all [PState.sha, PState.isLanded]

theorem stateKind_blocked_kind (st : PState) (met failed : Bool) :
    ((stateKind st met failed).1 = .blocked → (stateKind st met failed).2.isSome = true) ∧
    ((stateKind st met failed).1 ≠ .blocked → (stateKind st met failed).2 = none) := by
  cases st <;> simp [stateKind] <;> (try split) <;> (try split) <;> simp

theorem stateKind_ready (st : PState) (met failed : Bool) : (stateKind st met failed).1 = .ready → st.sha = none := by
  cases st <;> simp [stateKind, PState.sha] <;> (try split) <;> (try split) <;> simp

/-- Only a landed row has a sha (so a ready row has none). A landed row MAY have none: the outcome was recorded before the field existed (`queueRows_finished_sha`). -/
theorem queueRows_sha_landed (lives : List Live) (fins : List Finished) (r : QueueRow) (h : r ∈ queueRows lives fins)
    (s : String) (hs : r.landedSha = some s) : r.state = .landed := by
  unfold queueRows at h
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
  simp only [finalRow] at hs ⊢
  exact (stateKind_landed _ _ _).2 (sha_some_landed _ _ hs)

/-- A landed row is an item that stands landed, and its sha is that landing's: the outcome's own, present or absent. -/
theorem queueRows_landed_row (lives : List Live) (fins : List Finished) (r : QueueRow) (h : r ∈ queueRows lives fins)
    (hl : r.state = .landed) : ∃ p ∈ pres lives fins, p.id = r.id ∧ ∃ s, p.st = .landed s ∧ r.landedSha = s := by
  unfold queueRows at h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  have hi : p.st.isLanded = true := (stateKind_landed _ _ _).1 hl
  refine ⟨p, hp, rfl, ?_⟩
  cases hs : p.st with
  | landed s => exact ⟨s, rfl, by simp [finalRow, hs, PState.sha]⟩
  | _ => simp [hs, PState.isLanded] at hi

theorem queueRows_ready_no_sha (lives : List Live) (fins : List Finished) (r : QueueRow) (h : r ∈ queueRows lives fins)
    (hr : r.state = .ready) : r.landedSha = none := by
  cases hs : r.landedSha with
  | none => rfl
  | some s => have := queueRows_sha_landed lives fins r h s hs; simp [hr] at this

/-- A row HAS a sha when the outcome has one, and has a null sha when it has none: an item that has no live row and whose last outcome landed is a landed row carrying exactly the outcome's sha (`s : Option String`: both cases). -/
theorem queueRows_finished_sha (lives : List Live) (fins : List Finished) (id : String) (f : Finished) (s : Option String)
    (hl : ∀ l ∈ lives, l.snap.body.id ≠ id) (hf : (fins.filter (fun g => g.id == some id)).getLast? = some f) (hs : f.fate = .landed s) :
    ∃ r ∈ queueRows lives fins, r.id = id ∧ r.state = .landed ∧ r.landedSha = s := by
  have hfm : f ∈ fins.filter (fun g => g.id == some id) := List.mem_of_getLast? hf
  have hf2 := List.mem_filter.1 hfm
  have hid : id ∈ itemIds lives fins := (mem_itemIds lives fins id).2 (Or.inr ⟨f, hf2.1, by simpa using hf2.2⟩)
  have hnone : lives.find? (fun l => l.snap.body.id == id) = none := by
    rw [List.find?_eq_none]
    intro l hm; simpa using hl l hm
  have hpre : preFor lives fins id = preOfFin id (some f) := by simp [preFor, hnone, hf]
  refine ⟨finalRow (pres lives fins) (preFor lives fins id), ?_, ?_, ?_, ?_⟩
  · exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨id, hid, rfl⟩, rfl⟩
  · simp [finalRow, preFor_id]
  · simp [finalRow, hpre, preOfFin, hs, Fate.toP, stateKind]
  · simp [finalRow, hpre, preOfFin, hs, Fate.toP, PState.sha]

/-- Every blocked row has its block kind, and no other row has one. -/
theorem queueRows_blocked_kind (lives : List Live) (fins : List Finished) (r : QueueRow) (h : r ∈ queueRows lives fins) :
    (r.state = .blocked → r.blockKind.isSome = true) ∧ (r.state ≠ .blocked → r.blockKind = none) := by
  unfold queueRows at h
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
  exact stateKind_blocked_kind _ _ _

/-! ## The sections as JSON rows (the keys of `FleetView`) -/

def optStr : Option String → Json
  | none => Json.null
  | some s => Json.str s

/-- The console's row of the board: the agreed field names. Key = `id`. -/
def QueueRow.toRow (r : QueueRow) : String × Json :=
  (r.id, Json.mkObj ([("id", Json.str r.id), ("project", Json.str r.project), ("title", Json.str r.title), ("state", Json.str r.state.name),
    ("priority", num r.priority), ("class", Json.str r.cls), ("holder", optStr r.holder),
    ("deps", Json.arr (r.deps.map Json.str).toArray), ("block_kind", optStr r.blockKind), ("at", num r.«at»),
    ("spent_pico", optNum r.spentPico), ("wall_seconds", optNum r.wallSeconds), ("landed_sha", optStr r.landedSha)] ++ PoolEvent.stageFields r.stages))

/-- One line of the digest, per project. Key = `project`. -/
structure DigestLine where
  project : String
  line : String
  deriving DecidableEq, Repr

def DigestLine.toRow (d : DigestLine) : String × Json :=
  (d.project, Json.mkObj [("project", Json.str d.project), ("line", Json.str d.line)])

/-! ## The portfolio -/

/-- The six counts of one project's rows. -/
structure Tally where
  ready : Nat
  held : Nat
  claimed : Nat
  landed : Nat
  blocked : Nat
  cancelled : Nat
  deriving DecidableEq, Repr

/-- How many rows of a project are in a state. -/
def count (rows : List QueueRow) (p : String) (s : QState) : Nat := rows.countP fun r => r.project == p && decide (r.state = s)

def tallyOf (rows : List QueueRow) (p : String) : Tally :=
  ⟨count rows p .ready, count rows p .held, count rows p .claimed, count rows p .landed, count rows p .blocked, count rows p .cancelled⟩

/-- The six counts add up to the number of the project's rows. -/
theorem tally_total (rows : List QueueRow) (p : String) :
    (tallyOf rows p).ready + (tallyOf rows p).held + (tallyOf rows p).claimed + (tallyOf rows p).landed + (tallyOf rows p).blocked +
      (tallyOf rows p).cancelled = (rows.filter (·.project == p)).length := by
  simp only [tallyOf, count]
  induction rows with
  | nil => simp
  | cons r t ih =>
    by_cases hp : r.project == p <;> cases hs : r.state <;> simp_all <;> omega

/-- Each count is the count of the project's rows in that state. -/
theorem tally_get (rows : List QueueRow) (p : String) (s : QState) :
    count rows p s = (rows.filter (fun r => r.project == p && decide (r.state = s))).length := by
  simp [count, List.countP_eq_length_filter]

/-- The distinct projects: those of the board's rows and those of the charters, each once. -/
def projects (rows : List QueueRow) (cs : List Charter.Charter) : List String := uniq (rows.map (·.project) ++ cs.map (·.project))

def charterOf (cs : List Charter.Charter) (p : String) : Option Charter.Charter := cs.find? (·.project == p)

/-- The budget envelope of a project, in pico-dollars, from its charter; none without a charter or a budget. -/
def budgetPicoOf (cs : List Charter.Charter) (p : String) : Option Nat := ((charterOf cs p).bind (·.budget)).map (·.amountPico)

/-- The spends the outcomes record: each outcome that reported a spend, at its finish instant, under its project. -/
def spendsOf (fins : List Finished) : List Charter.Spend :=
  fins.filterMap fun f => f.spentPico.map fun n => ⟨f.tick, f.project.getD "", n⟩

/-- The project's spend, in pico-dollars: within the charter's budget PERIOD (the half-open window ending `now`, `Charter.sumCounted`) when the charter has a budget; without one there is no period and it is the project's whole record. -/
def spentOf (cs : List Charter.Charter) (p : String) (now : Nat) (fins : List Finished) : Nat :=
  match (charterOf cs p).bind (·.budget) with
  | some b => Charter.sumCounted p b.windowSeconds now (spendsOf fins)
  | none => (((spendsOf fins).filter (·.project == p)).map (·.pico)).sum

theorem spentOf_budget (cs : List Charter.Charter) (c : Charter.Charter) (b : Charter.Budget) (now : Nat) (fins : List Finished)
    (hc : charterOf cs c.project = some c) (hb : c.budget = some b) :
    spentOf cs c.project now fins = Charter.spentInWindow c now (spendsOf fins) := by
  simp [spentOf, hc, hb, Charter.spentInWindow]

theorem spentOf_no_budget (cs : List Charter.Charter) (p : String) (now : Nat) (fins : List Finished)
    (h : (charterOf cs p).bind (·.budget) = none) :
    spentOf cs p now fins = (((spendsOf fins).filter (·.project == p)).map (·.pico)).sum := by
  simp [spentOf, h]

theorem budgetPicoOf_charter (cs : List Charter.Charter) (c : Charter.Charter) (b : Charter.Budget)
    (hc : charterOf cs c.project = some c) (hb : c.budget = some b) : budgetPicoOf cs c.project = some b.amountPico := by
  simp [budgetPicoOf, hc, hb]

/-! ## Alerts and workers -/

/-- What the host profile and the host's files add to the rows, as DATA: `retryKinds` (the profile's `fleet_auto_retry_kinds`: the block kinds the system retries by itself; absent means the EMPTY list), `window` (the profile's `fleet_alert_window_seconds`:
a block older than it is no alert; absent means NO window, every unresolved block is an alert) and `activity` (for a claimed item, the time of its worker's last recorded activity, seconds since the epoch, as the I/O read it from the modification time of the worker's `.beat` file; an item with no entry has no readable record). -/
structure Extras where
  retryKinds : List String := []
  window : Option Nat := none
  activity : List (String × Nat) := []
  deriving DecidableEq, Repr

/-- Some row is the item's retry (`Requeue.retryId`) and landed: the item is superseded by it. -/
def landedRetry (rs : List QueueRow) (r : QueueRow) : Bool := rs.any fun q => q.id == Requeue.retryId r.id && q.state == .landed

/-- Another row of the same project with the same NON-EMPTY title landed later than the item's last change: the title is display data, but this is the one place the owner decided it identifies a re-issued item. -/
def landedSameTitle (rs : List QueueRow) (r : QueueRow) : Bool :=
  r.title != "" && rs.any fun q => q.id != r.id && q.project == r.project && q.title == r.title && q.state == .landed && decide (r.«at» < q.«at»)

/-- REPLACED: another row of the same project with the same NON-EMPTY title, in a state that is landed or in flight (`ready` or `claimed`), that is LATER than the item (its `at` is greater; a tie is not later). Typed data only: equality of fields of the rows, never a match on prose.
A person or an orchestrator who resubmits a blocked item under a new id with the same title replaces it; so does a dependent whose dependency failed and was later re-issued. -/
def replaced (rs : List QueueRow) (r : QueueRow) : Bool :=
  r.title != "" && rs.any fun q =>
    q.id != r.id && q.project == r.project && q.title == r.title && (q.state == .landed || q.state == .ready || q.state == .claimed) && decide (r.«at» < q.«at»)

/-- Superseded: a landed retry, or a replacement of the same titled work (`replaced`: a later landed or in-flight row of the same project and title; it includes a later landing, `landedSameTitle`). -/
def superseded (rs : List QueueRow) (r : QueueRow) : Bool := landedRetry rs r || landedSameTitle rs r || replaced rs r

/-- A retry of the item is still `ready` or `claimed`: it is in flight, so the block is not an alert. -/
def retryInFlight (rs : List QueueRow) (r : QueueRow) : Bool := rs.any fun q => q.id == Requeue.retryId r.id && (q.state == .ready || q.state == .claimed)

/-- A retry row of the item exists, in any state. -/
def retryExists (rs : List QueueRow) (r : QueueRow) : Bool := rs.any fun q => q.id == Requeue.retryId r.id

/-- Recent: no window, or the block's last change is within the window (`at ≥ now - window`). -/
def recent (ex : Extras) (now : Nat) (r : QueueRow) : Bool :=
  match ex.window with
  | none => true
  | some w => decide (now - w ≤ r.«at»)

/-- THE DECISION: a blocked item of kind `k` needs a person NOW: it is not superseded, no retry of it is in flight, it is not a block of a kind the system retries by itself that HAS been retried (a block of such a kind with NO retry row IS an alert: the watcher has not got to it, or it is a retry that blocked again, which is never retried twice), and it is recent. -/
def needsPerson (ex : Extras) (now : Nat) (rs : List QueueRow) (r : QueueRow) (k : String) : Bool :=
  !superseded rs r && !retryInFlight rs r && !(ex.retryKinds.contains k && retryExists rs r) && recent ex now r

/-- The alert of an item: a blocked row is an alert of kind = its block kind, subject = the item, since the row's `at`, when `needsPerson`; any other row whose lease lapsed with nobody taking the item again is a `staleLease` alert, since the lease's expiry.
Both carry the display title and the project. At most one alert per item. -/
def alertOf (ex : Extras) (now : Nat) (rs : List QueueRow) (p : Pre) (r : QueueRow) : Option AlertRow :=
  match r.state with
  | .blocked =>
    r.blockKind.bind fun k =>
      if needsPerson ex now rs r k then some { kind := k, subject := r.id, since := r.«at», title := r.title, project := r.project } else none
  | _ => p.stale.map fun e => { kind := "staleLease", subject := r.id, since := e, title := r.title, project := r.project }

def alertRows (ex : Extras) (now : Nat) (lives : List Live) (fins : List Finished) : List AlertRow :=
  let ps := pres lives fins
  (ps.filter (·.st != .finding)).filterMap fun p => alertOf ex now (queueRows lives fins) p (finalRow ps p)

/-- The worker of a claimed item: its host (the lease's holder), its instance (the run record's, else the item itself: the lease is the only identity then), its phase (the run record's, else `claimed`), its spend so far (the run record's, else NOT RECORDED: none, never 0),
the seconds since the claim (`now` is a parameter; the claim time is the run record's, else the enqueue time) and the seconds since its last recorded activity (`now` minus the activity time the caller read; none when no record is readable: never invented). -/
def workerOf (ex : Extras) (now : Nat) (p : Pre) : Option WorkerRow :=
  match p.st with
  | .claimed h => some { host := h, «instance» := (p.run.map (·.«instance»)).getD p.id, item := p.id, phase := (p.run.map (·.phase)).getD "claimed",
                         spentPico := p.run.map (·.spentPico), sinceSeconds := now - p.claimedAt, idleSeconds := (ex.activity.lookup p.id).map (now - ·) }
  | _ => none

def workerRows (ex : Extras) (now : Nat) (lives : List Live) (fins : List Finished) : List WorkerRow := (pres lives fins).filterMap (workerOf ex now)

/-- The items that are claimed: the ones whose worker's activity the caller must read. -/
def claimedItems (lives : List Live) (fins : List Finished) : List String :=
  (pres lives fins).filterMap fun p => match p.st with | .claimed _ => some p.id | _ => none

theorem workerOf_isSome (ex : Extras) (now : Nat) (p : Pre) : (workerOf ex now p).isSome = true ↔ ∃ h, p.st = .claimed h := by
  cases hs : p.st <;> simp [workerOf, hs]

theorem stateKind_claimed (st : PState) (met failed : Bool) : (stateKind st met failed).1 = .claimed ↔ ∃ h, st = .claimed h := by
  cases st <;> simp [stateKind] <;> (try split) <;> (try split) <;> simp

/-- The worker rows are one per claimed item: as many as the board's claimed rows. -/
theorem workerRows_length (ex : Extras) (now : Nat) (lives : List Live) (fins : List Finished) :
    (workerRows ex now lives fins).length = (queueRows lives fins).countP (fun r => decide (r.state = .claimed)) := by
  unfold workerRows queueRows
  generalize pres lives fins = ps
  have key : ∀ l : List Pre, (l.filterMap (workerOf ex now)).length = (l.map (finalRow ps)).countP (fun r => decide (r.state = .claimed)) := by
    intro l
    induction l with
    | nil => rfl
    | cons p t ih =>
      have h1 : (workerOf ex now p).isSome = true ↔ (finalRow ps p).state = .claimed := by
        rw [workerOf_isSome]; exact (stateKind_claimed _ _ _).symm
      by_cases hc : (finalRow ps p).state = .claimed
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h1.2 hc)
        simp [hw, hc, ih]
      · have : workerOf ex now p = none := by
          cases hw : workerOf ex now p with
          | none => rfl
          | some w => exact absurd (h1.1 (by simp [hw])) hc
        simp [this, hc, ih]
  exact key ps

/-- Each worker row names a claimed item, held by the lease's holder. -/
theorem workerRows_claimed (ex : Extras) (now : Nat) (lives : List Live) (fins : List Finished) (w : WorkerRow) (h : w ∈ workerRows ex now lives fins) :
    ∃ p ∈ pres lives fins, ∃ hst, p.st = .claimed hst ∧ w.item = p.id ∧ w.host = hst := by
  unfold workerRows at h
  obtain ⟨p, hp, hw⟩ := List.mem_filterMap.1 h
  cases hs : p.st with
  | claimed hst =>
    simp [workerOf, hs] at hw
    subst hw
    exact ⟨p, hp, hst, hs, rfl, rfl⟩
  | _ => simp [workerOf, hs] at hw

/-- THE IDLE SECONDS: a worker's are `now` minus the activity time the caller read for its item, and NONE when no record was read for it (never a value of ours). -/
theorem workerRows_idle (ex : Extras) (now : Nat) (lives : List Live) (fins : List Finished) (w : WorkerRow) (h : w ∈ workerRows ex now lives fins) :
    w.idleSeconds = (ex.activity.lookup w.item).map (now - ·) := by
  unfold workerRows at h
  obtain ⟨p, _, hw⟩ := List.mem_filterMap.1 h
  cases hs : p.st with
  | claimed hst =>
    simp only [workerOf, hs, Option.some.injEq] at hw
    subst hw
    rfl
  | _ => simp [workerOf, hs] at hw

/-- The spend so far is the run record's, and NOT RECORDED (none, never 0) when the item has no run record. -/
theorem workerRows_spent (ex : Extras) (now : Nat) (lives : List Live) (fins : List Finished) (w : WorkerRow) (h : w ∈ workerRows ex now lives fins) :
    ∃ p ∈ pres lives fins, p.id = w.item ∧ w.spentPico = p.run.map (·.spentPico) := by
  unfold workerRows at h
  obtain ⟨p, hp, hw⟩ := List.mem_filterMap.1 h
  cases hs : p.st with
  | claimed hst =>
    simp only [workerOf, hs, Option.some.injEq] at hw
    subst hw
    exact ⟨p, hp, rfl, rfl⟩
  | _ => simp [workerOf, hs] at hw

/-- The items whose activity is read are exactly the workers' items. -/
theorem claimedItems_workers (ex : Extras) (now : Nat) (lives : List Live) (fins : List Finished) :
    (workerRows ex now lives fins).map (·.item) = claimedItems lives fins := by
  unfold workerRows claimedItems
  generalize pres lives fins = ps
  induction ps with
  | nil => rfl
  | cons p t ih =>
    cases hs : p.st <;> simp [workerOf, hs, ih]

/-! ## The trend: whole buckets of time, the bucket an input -/

/-- The bucket starts of the whole buckets from the earliest outcome's bucket to `now`: bucket `i` covers `[i*bucket, (i+1)*bucket)` and is whole when `(i+1)*bucket ≤ now`. A bucket of 0 seconds has none. -/
def bucketIdx (bucket now : Nat) (fins : List Finished) : List Nat :=
  match (fins.map (·.tick)).min? with
  | none => []
  | some t => if bucket = 0 then [] else List.range' (t / bucket) (now / bucket - t / bucket)

def inBucket (bucket i : Nat) (f : Finished) : Bool := decide (i * bucket ≤ f.tick) && decide (f.tick < (i + 1) * bucket)

def Fate.isLanded : Fate → Bool
  | .landed _ => true
  | _ => false

/-- The series `landed`: the number of landings that finished in the bucket. -/
def landedPoint (bucket : Nat) (fins : List Finished) (i : Nat) : TrendPoint :=
  { series := "landed", «at» := i * bucket, value := fins.countP fun f => f.fate.isLanded && inBucket bucket i f }

/-- The series `spend`: the pico-dollars the outcomes that finished in the bucket reported. -/
def spendPoint (bucket : Nat) (fins : List Finished) (i : Nat) : TrendPoint :=
  { series := "spend", «at» := i * bucket, value := (((fins.filter (inBucket bucket i)).map fun f => f.spentPico.getD 0)).sum }

def trendRows (bucket now : Nat) (fins : List Finished) : List TrendPoint :=
  (bucketIdx bucket now fins).map (landedPoint bucket fins) ++ (bucketIdx bucket now fins).map (spendPoint bucket fins)

/-- Two series, one point per whole bucket each. -/
theorem trendRows_length (bucket now : Nat) (fins : List Finished) : (trendRows bucket now fins).length = 2 * (bucketIdx bucket now fins).length := by
  simp [trendRows]; omega

/-- Every point is of a whole bucket: it ended by `now`. -/
theorem trendRows_whole (bucket now : Nat) (fins : List Finished) (t : TrendPoint) (h : t ∈ trendRows bucket now fins) :
    t.«at» + bucket ≤ now := by
  have key : ∀ i ∈ bucketIdx bucket now fins, i * bucket + bucket ≤ now := by
    intro i hi
    unfold bucketIdx at hi
    cases hm : (fins.map (·.tick)).min? with
    | none => simp [hm] at hi
    | some t0 =>
      simp only [hm] at hi
      by_cases hb : bucket = 0
      · simp [hb] at hi
      · simp only [hb, ite_false, List.mem_range'_1] at hi
        have h1 : i + 1 ≤ now / bucket := by omega
        calc i * bucket + bucket = (i + 1) * bucket := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ now / bucket * bucket := Nat.mul_le_mul_right _ h1
          _ ≤ now := Nat.div_mul_le_self _ _
  unfold trendRows at h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact key i hi
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact key i hi

/-- Without a bucket length there is no trend (never a default of ours). -/
theorem trendRows_zero_bucket (now : Nat) (fins : List Finished) : trendRows 0 now fins = [] := by
  simp [trendRows, bucketIdx]
  cases (fins.map (·.tick)).min? <;> simp

/-! ## The digest -/

def digestRows (ps : List ProjectRow) : List DigestLine := ps.map fun r => ⟨r.project, digestLine r⟩

/-- One line per project, and the line is `FleetView.digestLine` of its row. -/
theorem digestRows_lines (ps : List ProjectRow) : (digestRows ps).map (·.line) = digestLines ps := by
  simp [digestRows, digestLines, Function.comp_def]

theorem digestRows_length (ps : List ProjectRow) : (digestRows ps).length = ps.length := by simp [digestRows]

/-! ## The view -/

def portfolioRows (ex : Extras) (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) : List ProjectRow :=
  let rows := queueRows lives fins
  let als := alertRows ex now lives fins
  (projects rows cs).map fun p =>
    { project := p, ready := (tallyOf rows p).ready, held := (tallyOf rows p).held, blocked := (tallyOf rows p).blocked,
      running := (tallyOf rows p).claimed, spentPico := spentOf cs p now fins, budgetPico := budgetPicoOf cs p,
      alerts := (als.filter (·.project == p)).length }

/-- All the sections of the console's view, as `FleetView` keyed sections. -/
structure View where
  tenant : String
  queue : Section
  portfolio : Section
  workers : Section
  alerts : Section
  trend : Section
  digest : Section

/-- THE PROJECTION: the pool's rows (`lives`: the queue's snapshot; `fins`: the outcomes) and the charters, at `now`, with trend buckets of `bucket` seconds, as every section of the view. `tenant` is carried, never read. Nothing reads a clock. -/
def view (ex : Extras) (tenant : String) (now bucket : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) : View :=
  { tenant := tenant,
    queue := (queueRows lives fins).map QueueRow.toRow,
    portfolio := (portfolioRows ex now lives fins cs).map ProjectRow.toRow,
    workers := (workerRows ex now lives fins).map WorkerRow.toRow,
    alerts := (alertRows ex now lives fins).map AlertRow.toRow,
    trend := (trendRows bucket now fins).map TrendPoint.toRow,
    digest := (digestRows (portfolioRows ex now lives fins cs)).map DigestLine.toRow }

variable {ex : Extras}

/-- The view is a function of its inputs: the same inputs, the same view. `now` is a parameter. -/
theorem view_congr (t t' : String) (n n' b b' : Nat) (l l' : List Live) (f f' : List Finished) (c c' : List Charter.Charter)
    (h1 : t = t') (h2 : n = n') (h3 : b = b') (h4 : l = l') (h5 : f = f') (h6 : c = c') : view ex t n b l f c = view ex t' n' b' l' f' c' := by
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

/-- The board does not depend on the time: it is a function of the rows alone. -/
theorem view_queue_ignores_now (t : String) (n n' b b' : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) :
    (view ex t n b l f c).queue = (view ex t n' b' l f c).queue := rfl

/-! ## Keys -/

theorem nodup_key {α β : Type} (l : List α) (ident : α → β) (key : α → String) (hn : (l.map ident).Nodup)
    (hinj : ∀ a ∈ l, ∀ b ∈ l, key a = key b → ident a = ident b) : (l.map key).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn ⊢
    refine ⟨?_, ih hn.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
    rintro ⟨b, hb, e⟩
    exact hn.1 ⟨b, hb, (hinj a List.mem_cons_self b (List.mem_cons_of_mem _ hb) e.symm).symm⟩

theorem nodupKeys_map {α : Type} (l : List α) (f : α → String × Json) : nodupKeys (l.map f) ↔ (l.map (fun a => (f a).1)).Nodup := by
  simp [nodupKeys, List.map_map, Function.comp_def]

/-- The board's keys are distinct, with no hypothesis. -/
theorem view_queue_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) :
    nodupKeys (view ex t n b l f c).queue := by
  simp only [view]
  rw [nodupKeys_map]
  exact queueRows_nodup l f

theorem projects_nodup (rows : List QueueRow) (cs : List Charter.Charter) : (projects rows cs).Nodup := uniq_nodup _

/-- Every project of a row or of a charter has its portfolio row, and no other project has. -/
theorem portfolioRows_projects (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) :
    (portfolioRows ex now lives fins cs).map (·.project) = projects (queueRows lives fins) cs := by
  simp [portfolioRows, Function.comp_def]

theorem view_portfolio_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) :
    nodupKeys (view ex t n b l f c).portfolio := by
  simp only [view]
  rw [nodupKeys_map]
  have : (portfolioRows ex n l f c).map (fun a => a.toRow.1) = (portfolioRows ex n l f c).map (·.project) := rfl
  rw [this, portfolioRows_projects]
  exact projects_nodup _ _

theorem view_digest_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) :
    nodupKeys (view ex t n b l f c).digest := by
  simp only [view]
  rw [nodupKeys_map]
  have : (digestRows (portfolioRows ex n l f c)).map (fun a => a.toRow.1) = (portfolioRows ex n l f c).map (·.project) := by
    simp [digestRows, DigestLine.toRow, Function.comp_def]
  rw [this, portfolioRows_projects]
  exact projects_nodup _ _

theorem alertOf_subject (now : Nat) (rs : List QueueRow) (p : Pre) (r : QueueRow) (hr : r.id = p.id) (a : AlertRow) (h : alertOf ex now rs p r = some a) : a.subject = p.id := by
  unfold alertOf at h
  cases hs : r.state <;> simp only [hs] at h
  all_goals first
    | (obtain ⟨k, _, hk⟩ := Option.bind_eq_some_iff.1 h
       split at hk
       · cases hk; exact hr
       · cases hk)
    | (obtain ⟨k, _, e⟩ := Option.map_eq_some_iff.1 h; subst e; exact hr)

/-- The alerts' subjects are distinct: at most one alert per item. -/
theorem alertRows_subjects (now : Nat) (lives : List Live) (fins : List Finished) : ((alertRows ex now lives fins).map (·.subject)).Nodup := by
  unfold alertRows
  have hnd : ((pres lives fins).map (·.id)).Nodup := by
    simp only [pres, List.map_map, Function.comp_def, preFor_id, List.map_id']
    exact itemIds_nodup lives fins
  generalize pres lives fins = qs at hnd ⊢
  generalize queueRows lives fins = rs
  have key : ∀ l : List Pre, (l.map (·.id)).Nodup → ((l.filterMap fun p => alertOf ex now rs p (finalRow qs p)).map (·.subject)).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p t ih =>
      intro hn
      simp only [List.map_cons, List.nodup_cons] at hn
      have ht := ih hn.2
      cases ha : alertOf ex now rs p (finalRow qs p) with
      | none => simpa [List.filterMap_cons, ha] using ht
      | some a =>
        have hs : a.subject = p.id := alertOf_subject now rs p _ rfl a ha
        simp only [List.filterMap_cons, ha, List.map_cons, List.nodup_cons, List.mem_map, hs]
        refine ⟨?_, ht⟩
        rintro ⟨x, hx, e⟩
        obtain ⟨q, hq, hqa⟩ := List.mem_filterMap.1 hx
        have hs' : x.subject = q.id := alertOf_subject now rs q _ rfl x hqa
        exact hn.1 (List.mem_map.2 ⟨q, hq, by rw [← hs', e]⟩)
  exact key _ (hnd.sublist (List.Sublist.map _ (List.filter_sublist)))

/-! ### What an alert means: a blocked item that NEEDS A PERSON, and is not stale

IMPLEMENTED (the choice the item asks to state): the kinds of `fleet_auto_retry_kinds` are blocks the watcher retries ONCE by itself. A blocked item is NOT an alert when (a) a retry of it landed, or a later landing of the same non-empty title in the same project exists (superseded);
(b) a retry of it is `ready` or `claimed` (in flight; for ANY kind), or its kind is in the auto-retry list and a retry row of it EXISTS in any state (the watcher already did its one retry: the retry is the row to watch, and a retry that blocks again is its own alert row);
(c) it is older than the window; (d) it is cancelled (a cancelled row is not blocked). A block of an auto-retry kind with NO retry row IS an alert (the watcher has not retried it). A kind that is not in the list is never excused by (b)'s second half. -/

/-- A blocked row with a kind is an alert exactly when `needsPerson` says so, and then carries its kind, id, `at`, title and project. -/
theorem alertOf_blocked (now : Nat) (rs : List QueueRow) (p : Pre) (r : QueueRow) (k : String) (hs : r.state = .blocked) (hk : r.blockKind = some k) :
    alertOf ex now rs p r = if needsPerson ex now rs r k = true then some { kind := k, subject := r.id, since := r.«at», title := r.title, project := r.project } else none := by
  simp [alertOf, hs, hk]

/-- A row that is not blocked and has no stale lease is no alert (so a `cancelled` row never is). -/
theorem alertOf_unblocked (now : Nat) (rs : List QueueRow) (p : Pre) (r : QueueRow) (hs : r.state ≠ .blocked) (hl : p.stale = none) : alertOf ex now rs p r = none := by
  cases h : r.state <;> simp_all [alertOf]

/-- (6) The alert row's title is the queue row's title: the row it names, the same one the board shows (empty only when the row has none). -/
theorem alertOf_title (now : Nat) (rs : List QueueRow) (p : Pre) (r : QueueRow) (a : AlertRow) (h : alertOf ex now rs p r = some a) : a.title = r.title := by
  unfold alertOf at h
  cases hs : r.state <;> simp only [hs] at h
  all_goals first
    | (obtain ⟨k, _, hk⟩ := Option.bind_eq_some_iff.1 h
       split at hk
       · cases hk; rfl
       · cases hk)
    | (obtain ⟨k, _, e⟩ := Option.map_eq_some_iff.1 h; subst e; rfl)

theorem alertOf_cancelled (now : Nat) (rs : List QueueRow) (p : Pre) (r : QueueRow) (hs : r.state = .cancelled) (hl : p.stale = none) : alertOf ex now rs p r = none :=
  alertOf_unblocked now rs p r (by simp [hs]) hl

/-- (a) An item whose retry LANDED is not an alert. -/
theorem needsPerson_landedRetry (now : Nat) (rs : List QueueRow) (r : QueueRow) (k : String) (h : landedRetry rs r = true) : needsPerson ex now rs r k = false := by
  simp [needsPerson, superseded, h]

/-- THE REPLACED PREDICATE IS A FUNCTION OF THE ROWS ONLY: it holds exactly when the title is not empty and some row of the list has another id, the same project and title, a landed or in-flight state and a later `at`. No clock, no profile, no prose. -/
theorem replaced_iff (rs : List QueueRow) (r : QueueRow) :
    replaced rs r = true ↔ r.title ≠ "" ∧ ∃ q ∈ rs, q.id ≠ r.id ∧ q.project = r.project ∧ q.title = r.title ∧
      (q.state = .landed ∨ q.state = .ready ∨ q.state = .claimed) ∧ r.«at» < q.«at» := by
  simp only [replaced, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, q, hq, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h, q, hq, h1, h2, h3, or_assoc.1 h4, h5⟩
  · rintro ⟨h, q, hq, h1, h2, h3, h4, h5⟩
    exact ⟨h, q, hq, ⟨⟨⟨h1, h2⟩, h3⟩, or_assoc.2 h4⟩, h5⟩

/-- A later landing of the same project and title is a replacement (the old rule is a case of the new). -/
theorem landedSameTitle_replaced (rs : List QueueRow) (r : QueueRow) (h : landedSameTitle rs r = true) : replaced rs r = true := by
  simp only [landedSameTitle, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨ht, q, hq, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact (replaced_iff rs r).2 ⟨ht, q, hq, h1, h2, h3, Or.inl h4, h5⟩

/-- (a) A REPLACED block is not an alert: a later landed or in-flight row of the same project and non-empty title exists. -/
theorem needsPerson_replaced (now : Nat) (rs : List QueueRow) (r : QueueRow) (k : String) (h : replaced rs r = true) : needsPerson ex now rs r k = false := by
  simp [needsPerson, superseded, h]

/-- An empty title never replaces anything. -/
theorem replaced_empty_title (rs : List QueueRow) (r : QueueRow) (h : r.title = "") : replaced rs r = false := by
  simp [replaced, h]

/-- The rule is about LATER rows: when no row is later than the item, it is not replaced (an older landing of the same title leaves a block an alert). -/
theorem replaced_not_later (rs : List QueueRow) (r : QueueRow) (h : ∀ q ∈ rs, q.«at» ≤ r.«at») : replaced rs r = false := by
  cases hr : replaced rs r
  · rfl
  · obtain ⟨_, q, hq, _, _, _, _, hlt⟩ := (replaced_iff rs r).1 hr
    exact absurd (h q hq) (by omega)

/-- A block in another project is never replaced by the rows of this one: when no row shares the item's project, it is not replaced. -/
theorem replaced_other_project (rs : List QueueRow) (r : QueueRow) (h : ∀ q ∈ rs, q.project ≠ r.project) : replaced rs r = false := by
  cases hr : replaced rs r
  · rfl
  · obtain ⟨_, q, hq, _, hp, _⟩ := (replaced_iff rs r).1 hr
    exact absurd hp (h q hq)

/-- (a) An item with a non-empty title that a later landing of the same project and title supersedes is not an alert. -/
theorem needsPerson_landedSameTitle (now : Nat) (rs : List QueueRow) (r : QueueRow) (k : String) (h : landedSameTitle rs r = true) : needsPerson ex now rs r k = false := by
  simp [needsPerson, superseded, h]

/-- (b) A retry in flight (`ready` or `claimed`) is not an alert, whatever the kind. -/
theorem needsPerson_inFlight (now : Nat) (rs : List QueueRow) (r : QueueRow) (k : String) (h : retryInFlight rs r = true) : needsPerson ex now rs r k = false := by
  simp [needsPerson, h]

/-- (b) A kind in the auto-retry list whose retry exists is not an alert. -/
theorem needsPerson_autoRetried (now : Nat) (rs : List QueueRow) (r : QueueRow) (k : String) (hk : ex.retryKinds.contains k = true) (h : retryExists rs r = true) :
    needsPerson ex now rs r k = false := by
  unfold needsPerson
  rw [hk, h]
  simp

/-- (c) An item older than the window is not an alert. -/
theorem needsPerson_stale (now w : Nat) (rs : List QueueRow) (r : QueueRow) (k : String) (hw : ex.window = some w) (h : r.«at» < now - w) : needsPerson ex now rs r k = false := by
  simp [needsPerson, recent, hw]
  omega

/-- THE CONVERSE, all four conditions at once: an item that is not superseded, has no retry in flight, is not an auto-retried kind with a retry, and is recent IS an alert. -/
theorem needsPerson_iff (now : Nat) (rs : List QueueRow) (r : QueueRow) (k : String) :
    needsPerson ex now rs r k = true ↔
      superseded rs r = false ∧ retryInFlight rs r = false ∧ ¬ (ex.retryKinds.contains k = true ∧ retryExists rs r = true) ∧ recent ex now r = true := by
  unfold needsPerson
  generalize superseded rs r = a
  generalize retryInFlight rs r = b
  generalize ex.retryKinds.contains k = c
  generalize retryExists rs r = d
  generalize recent ex now r = e
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp

/-- (c) With NO window every block that is otherwise unresolved is an alert. -/
theorem recent_no_window (now : Nat) (r : QueueRow) (h : ex.window = none) : recent ex now r = true := by
  simp [recent, h]

/-- (c) A block inside the window is recent. -/
theorem recent_in_window (now w : Nat) (r : QueueRow) (hw : ex.window = some w) (h : now - w ≤ r.«at») : recent ex now r = true := by
  simp [recent, hw, h]

/-- A block of an auto-retry kind with NO retry row at all IS an alert (when it is otherwise unresolved and recent). -/
theorem needsPerson_no_retry (now : Nat) (rs : List QueueRow) (r : QueueRow) (k : String) (hs : superseded rs r = false) (hr : retryExists rs r = false)
    (hw : recent ex now r = true) : needsPerson ex now rs r k = true := by
  have hf : retryInFlight rs r = false := by
    simp only [retryInFlight, retryExists] at *
    rw [List.any_eq_false] at hr ⊢
    intro q hq
    have := hr q hq
    simp only [Bool.not_eq_true] at this ⊢
    simp [this]
  rw [needsPerson_iff]
  simp [hs, hf, hr, hw]

theorem view_alerts_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter)
    (hk : ∀ a ∈ alertRows ex n l f, NoSep a.kind) : nodupKeys (view ex t n b l f c).alerts := by
  simp only [view]
  rw [nodupKeys_map]
  exact nodup_key _ (·.subject) _ (alertRows_subjects n l f) (fun a ha b hb e => (alert_key_injective a b (hk a ha) (hk b hb) e).2)

/-- The worker rows' keys are distinct when the (host, instance) pairs are: no two claimed items on one host are run by one instance. -/
theorem view_workers_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter)
    (hid : ((workerRows ex n l f).map fun w => (w.host, w.«instance»)).Nodup) (hh : ∀ w ∈ workerRows ex n l f, NoSep w.host) :
    nodupKeys (view ex t n b l f c).workers := by
  simp only [view]
  rw [nodupKeys_map]
  exact nodup_key _ (fun w => (w.host, w.«instance»)) _ hid
    (fun a ha b hb e => by
      have := worker_key_injective a b (hh a ha) (hh b hb) e
      simp [this.1, this.2])

theorem trend_nodup_aux (bucket now : Nat) (fins : List Finished) (hb : 0 < bucket) : (bucketIdx bucket now fins).Nodup := by
  unfold bucketIdx
  cases (fins.map (·.tick)).min? with
  | none => simp
  | some t => simp [Nat.pos_iff_ne_zero.1 hb, List.nodup_range']

theorem view_trend_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) :
    nodupKeys (view ex t n b l f c).trend := by
  simp only [view]
  rw [nodupKeys_map]
  by_cases hb : b = 0
  · subst hb; simp [trendRows_zero_bucket]
  · have hpos : 0 < b := Nat.pos_of_ne_zero hb
    have hnd := trend_nodup_aux b n f hpos
    have hinj : Function.Injective (fun i : Nat => i * b) := fun x y e => Nat.eq_of_mul_eq_mul_right hpos e
    have hmap : ∀ l : List Nat, l.Nodup → (l.map (fun i => i * b)).Nodup := fun l hl => List.Pairwise.map _ (fun x y h e => h (hinj e)) hl
    have hsep : ∀ s : String, (s = "landed" ∨ s = "spend") → NoSep s := by
      intro s hs; rcases hs with rfl | rfl <;> decide +kernel
    have h1 : ((bucketIdx b n f).map (landedPoint b f)).map (fun a => a.toRow.1) |>.Nodup := by
      apply nodup_key _ (·.«at») _ _ _
      · simpa [List.map_map, Function.comp_def, landedPoint] using hmap _ hnd
      · intro x hx y hy e
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
        exact (trend_key_injective _ _ (hsep _ (by simp [landedPoint])) (hsep _ (by simp [landedPoint])) e).2
    have h2 : ((bucketIdx b n f).map (spendPoint b f)).map (fun a => a.toRow.1) |>.Nodup := by
      apply nodup_key _ (·.«at») _ _ _
      · simpa [List.map_map, Function.comp_def, spendPoint] using hmap _ hnd
      · intro x hx y hy e
        obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
        exact (trend_key_injective _ _ (hsep _ (by simp [spendPoint])) (hsep _ (by simp [spendPoint])) e).2
    unfold trendRows
    rw [List.map_append, List.nodup_append]
    refine ⟨h1, h2, ?_⟩
    intro k hk1 k' hk2 e
    subst e
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk1
    obtain ⟨y, hy, hxy⟩ := List.mem_map.1 hk2
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
    have := (trend_key_injective _ _ (hsep _ (by simp [landedPoint])) (hsep _ (by simp [spendPoint])) hxy.symm).1
    simp [landedPoint, spendPoint] at this

/-- Every section's keys are distinct (`FleetView.nodupKeys`): the board, the portfolio, the trend and the digest with no hypothesis, the alerts when no kind carries the reserved separator (`NoSep`), the workers when
no two claimed items share a host and an instance. -/
theorem view_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter)
    (hk : ∀ a ∈ alertRows ex n l f, NoSep a.kind)
    (hid : ((workerRows ex n l f).map fun w => (w.host, w.«instance»)).Nodup) (hh : ∀ w ∈ workerRows ex n l f, NoSep w.host) :
    nodupKeys (view ex t n b l f c).queue ∧ nodupKeys (view ex t n b l f c).portfolio ∧ nodupKeys (view ex t n b l f c).workers ∧
    nodupKeys (view ex t n b l f c).alerts ∧ nodupKeys (view ex t n b l f c).trend ∧ nodupKeys (view ex t n b l f c).digest :=
  ⟨view_queue_nodupKeys t n b l f c, view_portfolio_nodupKeys t n b l f c, view_workers_nodupKeys t n b l f c hid hh,
   view_alerts_nodupKeys t n b l f c hk, view_trend_nodupKeys t n b l f c, view_digest_nodupKeys t n b l f c⟩

/-! ## The counts of a project row -/

/-- A project row's counts are exactly the counts of that project's board rows. -/
theorem projectRow_counts (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) (r : ProjectRow)
    (h : r ∈ portfolioRows ex now lives fins cs) :
    r.ready = ((queueRows lives fins).filter (fun q => q.project == r.project && q.state = .ready)).length ∧
    r.held = ((queueRows lives fins).filter (fun q => q.project == r.project && q.state = .held)).length ∧
    r.blocked = ((queueRows lives fins).filter (fun q => q.project == r.project && q.state = .blocked)).length ∧
    r.running = ((queueRows lives fins).filter (fun q => q.project == r.project && q.state = .claimed)).length ∧
    r.alerts = ((alertRows ex now lives fins).filter (·.project == r.project)).length := by
  unfold portfolioRows at h
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
  simp [tallyOf, count, List.countP_eq_length_filter]

/-- The six counts add up to the number of the project's rows: ready, held, blocked, running, landed and cancelled partition them. -/
theorem portfolio_total (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) (r : ProjectRow)
    (h : r ∈ portfolioRows ex now lives fins cs) :
    r.ready + r.held + r.blocked + r.running + (tallyOf (queueRows lives fins) r.project).landed + (tallyOf (queueRows lives fins) r.project).cancelled
      = ((queueRows lives fins).filter (·.project == r.project)).length := by
  unfold portfolioRows at h
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
  have := tally_total (queueRows lives fins) p
  simp only
  omega

/-- The budget of a project's row is its charter's, and its spend is within the charter's period. -/
theorem portfolio_budget (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) (r : ProjectRow)
    (h : r ∈ portfolioRows ex now lives fins cs) : r.budgetPico = budgetPicoOf cs r.project ∧ r.spentPico = spentOf cs r.project now fins := by
  unfold portfolioRows at h
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
  exact ⟨rfl, rfl⟩

/-! ## The delta between two successive views -/

/-- The delta of one section between two views is `FleetView.diff`. -/
def delta (s : View → Section) (a b : View) : List Change := diff (s a) (s b)

/-- Applying the delta to the old view gives the new one, by lookup (`FleetView.diff_apply`). -/
theorem view_delta_apply (s : View → Section) (a b : View) (hb : nodupKeys (s b)) (hf : Faithful (s a) (s b)) (k : String) :
    lookup (apply (delta s a b) (s a)) k = lookup (s b) k := diff_apply (s a) (s b) hb hf k

/-- For the board, the hypothesis on the new view is discharged: only `Faithful` remains (rows built once). -/
theorem queue_delta_apply (t t' : String) (n n' b b' : Nat) (l l' : List Live) (f f' : List Finished) (c c' : List Charter.Charter)
    (hf : Faithful (view ex t n b l f c).queue (view ex t' n' b' l' f' c').queue) (k : String) :
    lookup (apply (delta View.queue (view ex t n b l f c) (view ex t' n' b' l' f' c')) (view ex t n b l f c).queue) k = lookup (view ex t' n' b' l' f' c').queue k :=
  view_delta_apply View.queue _ _ (view_queue_nodupKeys t' n' b' l' f' c') hf k

/-- Nothing changed, nothing sent (`FleetView.diff_self`), for a board whose rows can be rendered. -/
theorem queue_delta_self (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter)
    (hr : Renderable (view ex t n b l f c).queue) : delta View.queue (view ex t n b l f c) (view ex t n b l f c) = [] :=
  diff_self _ (view_queue_nodupKeys t n b l f c) hr

/-! ## A row the readers refuse is an alert, never the end of the view -/

/-- Which list a row came from: the queue's snapshot or its outcomes. -/
inductive Which where
  | snapshot | outcomes
  deriving DecidableEq, Repr

def Which.name : Which → String
  | .snapshot => "snapshot"
  | .outcomes => "outcomes"

/-- What a refused row says of itself, as typed fields: why it was refused, its message id and its project when those two fields can be read. -/
structure Why where
  msg : Option Nat
  project : Option String
  reason : String
  deriving DecidableEq, Repr

/-- A refused row: the list, its position (from 1) and what it says of itself. -/
structure Unreadable where
  list : Which
  pos : Nat
  why : Why
  deriving DecidableEq, Repr

/-- The reading of one parsed line (`Json.parse` of it) by a typed reader: the row, or why it was refused (a line that is not JSON says nothing of itself; a row whose field fails still gives its `msg_id` and body `project` when those read). -/
def readLine {α : Type} (parse : Json → Except String α) (line : Except String Json) : Except Why α :=
  match line with
  | .error e => .error ⟨none, none, s!"not one JSON object: {e}"⟩
  | .ok j =>
    match parse j with
    | .error e => .error ⟨(number j "msg_id").toOption, ((record j "body").toOption.bind fun b => (text b "project").toOption), s!"a field: {e}"⟩
    | .ok a => .ok a

/-- Every line, each read or refused (with its position): NOTHING is dropped and nothing aborts the rest. -/
def readAll {α : Type} (w : Which) (parse : Json → Except String α) : Nat → List (Except String Json) → List (Except Unreadable α)
  | _, [] => []
  | n, line :: rest => (Except.mapError (fun y => (⟨w, n, y⟩ : Unreadable)) (readLine parse line)) :: readAll w parse (n + 1) rest

/-- The rows the reader accepted, in order. -/
def accepted {α : Type} (l : List (Except Unreadable α)) : List α := l.filterMap Except.toOption

/-- The rows the reader refused, in order. -/
def refused {α : Type} (l : List (Except Unreadable α)) : List Unreadable :=
  l.filterMap fun e => match e with | .error u => some u | .ok _ => none

theorem readAll_length {α : Type} (w : Which) (p : Json → Except String α) : ∀ (ls : List (Except String Json)) (n : Nat), (readAll w p n ls).length = ls.length
  | [], _ => rfl
  | _ :: rest, n => by simp [readAll, readAll_length w p rest (n + 1)]

theorem readAll_cons_ok {α : Type} (w : Which) (p : Json → Except String α) (n : Nat) (line : Except String Json) (rest : List (Except String Json)) (a : α)
    (h : readLine p line = .ok a) : readAll w p n (line :: rest) = .ok a :: readAll w p (n + 1) rest := by
  simp [readAll, h, Except.mapError]

theorem readAll_cons_error {α : Type} (w : Which) (p : Json → Except String α) (n : Nat) (line : Except String Json) (rest : List (Except String Json)) (y : Why)
    (h : readLine p line = .error y) : readAll w p n (line :: rest) = .error ⟨w, n, y⟩ :: readAll w p (n + 1) rest := by
  simp [readAll, h, Except.mapError]

theorem accepted_ok {α : Type} (a : α) (l : List (Except Unreadable α)) : accepted (.ok a :: l) = a :: accepted l := rfl
theorem accepted_error {α : Type} (u : Unreadable) (l : List (Except Unreadable α)) : accepted (.error u :: l) = accepted l := rfl
theorem refused_ok {α : Type} (a : α) (l : List (Except Unreadable α)) : refused (.ok a :: l) = refused l := rfl
theorem refused_error {α : Type} (u : Unreadable) (l : List (Except Unreadable α)) : refused (.error u :: l) = u :: refused l := rfl

/-- Every line is accepted or refused, once: the counts add up to the lines. -/
theorem accepted_refused_length {α : Type} (w : Which) (p : Json → Except String α) : ∀ (ls : List (Except String Json)) (n : Nat),
    (accepted (readAll w p n ls)).length + (refused (readAll w p n ls)).length = ls.length
  | [], _ => rfl
  | line :: rest, n => by
    have ih := accepted_refused_length w p rest (n + 1)
    cases h : readLine p line with
    | ok a => rw [readAll_cons_ok w p n line rest a h, accepted_ok, refused_ok]; simp only [List.length_cons]; omega
    | error y => rw [readAll_cons_error w p n line rest y h, accepted_error, refused_error]; simp only [List.length_cons]; omega

/-- REFUSING A ROW CHANGES NOTHING ABOUT THE OTHERS: the accepted rows are the same as if the refused lines were absent (their positions aside, which no accepted row carries). -/
theorem accepted_readAll_filter {α : Type} (w : Which) (p : Json → Except String α) : ∀ (ls : List (Except String Json)) (n m : Nat),
    accepted (readAll w p n ls) = accepted (readAll w p m (ls.filter fun x => (readLine p x).toOption.isSome))
  | [], _, _ => rfl
  | line :: rest, n, m => by
    cases h : readLine p line with
    | ok a =>
      have hf : (line :: rest).filter (fun x => (readLine p x).toOption.isSome) = line :: rest.filter (fun x => (readLine p x).toOption.isSome) := by
        simp [h, Except.toOption]
      rw [hf, readAll_cons_ok w p n line rest a h, readAll_cons_ok w p m line _ a h, accepted_ok, accepted_ok,
        accepted_readAll_filter w p rest (n + 1) (m + 1)]
    | error y =>
      have hf : (line :: rest).filter (fun x => (readLine p x).toOption.isSome) = rest.filter (fun x => (readLine p x).toOption.isSome) := by
        simp [h, Except.toOption]
      rw [hf, readAll_cons_error w p n line rest y h, accepted_error]
      exact accepted_readAll_filter w p rest (n + 1) m

/-- A refused row's position is a position of a line of the list. -/
theorem refused_pos {α : Type} (w : Which) (p : Json → Except String α) : ∀ (ls : List (Except String Json)) (n : Nat), ∀ u ∈ refused (readAll w p n ls),
    n ≤ u.pos ∧ u.pos < n + ls.length ∧ u.list = w
  | [], _, u, hu => by simp [readAll, refused] at hu
  | line :: rest, n, u, hu => by
    have ih := refused_pos w p rest (n + 1)
    cases h : readLine p line with
    | ok a =>
      rw [readAll_cons_ok w p n line rest a h, refused_ok] at hu
      have := ih u hu
      simp only [List.length_cons]; exact ⟨by omega, by omega, this.2.2⟩
    | error y =>
      rw [readAll_cons_error w p n line rest y h, refused_error] at hu
      rcases List.mem_cons.1 hu with rfl | hu
      · simp
      · have := ih u hu
        simp only [List.length_cons]; exact ⟨by omega, by omega, this.2.2⟩

/-- Every refused row has its own position: no two share one. -/
theorem refused_pos_nodup {α : Type} (w : Which) (p : Json → Except String α) : ∀ (ls : List (Except String Json)) (n : Nat),
    ((refused (readAll w p n ls)).map (·.pos)).Nodup
  | [], _ => by simp [readAll, refused]
  | line :: rest, n => by
    have ih := refused_pos_nodup w p rest (n + 1)
    cases h : readLine p line with
    | ok a => rw [readAll_cons_ok w p n line rest a h, refused_ok]; exact ih
    | error y =>
      rw [readAll_cons_error w p n line rest y h, refused_error]
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih⟩
      intro hm
      obtain ⟨u, hu, hp⟩ := List.mem_map.1 hm
      have := (refused_pos w p rest (n + 1) u hu).1
      omega

/-- The alert of a refused row: kind `unreadableRow`, its subject the list and the position (always present, and the one thing that tells two rows apart); its message id, its project and the typed reason are carried as data. -/
def Unreadable.subject (u : Unreadable) : String := u.list.name ++ " row " ++ toString u.pos

def unreadableKind : String := "unreadableRow"

/-- The row of the alerts section: the contract's `kind`, `subject`, `since` (the row has no time of its own: 0), and the extra fields `reason`, `message_id` and `project` (the console ignores unknown fields). Key = kind and subject, as every alert. -/
def Unreadable.toRow (u : Unreadable) : String × Json :=
  (key2 unreadableKind u.subject, Json.mkObj [("kind", Json.str unreadableKind), ("subject", Json.str u.subject), ("since", num 0),
    ("reason", Json.str u.why.reason), ("message_id", optNum u.why.msg), ("project", optStr u.why.project)])

theorem Which.name_length (w : Which) : w.name.toList.length = 8 := by cases w <;> decide

/-- The subject names the list and the position, and only them. -/
theorem Unreadable.subject_injective (u v : Unreadable) (e : u.subject = v.subject) : u.list = v.list ∧ u.pos = v.pos := by
  have h := congrArg String.toList e
  simp only [Unreadable.subject, String.toList_append] at h
  have hl : u.list.name.toList.length = v.list.name.toList.length := by rw [Which.name_length, Which.name_length]
  have h2 : u.list.name.toList ++ (" row ".toList ++ (toString u.pos).toList) = v.list.name.toList ++ (" row ".toList ++ (toString v.pos).toList) := by
    simpa [List.append_assoc] using h
  obtain ⟨h3, h4⟩ := List.append_inj h2 hl
  have h5 : (toString u.pos).toList = (toString v.pos).toList := List.append_cancel_left h4
  refine ⟨?_, ?_⟩
  · cases hu : u.list <;> cases hv : v.list <;> simp_all [Which.name]
  · exact Nat.repr_inj.mp (String.toList_injective h5)

/-- The unreadable rows that name project `p`, counted. -/
def namedCount (bad : List Unreadable) (p : String) : Nat := (bad.filter fun u => u.why.project == some p).length

/-- The portfolio rows with the refused rows that NAME their project counted among its alerts (a refused row that names none, or a project with no row, is in the alerts section only). -/
def portfolioWith (bad : List Unreadable) (rows : List ProjectRow) : List ProjectRow :=
  rows.map fun r => { r with alerts := r.alerts + namedCount bad r.project }

/-- THE VIEW WITH THE REFUSED ROWS: the sections of the rows the readers accepted (`view`), plus one `unreadableRow` alert per refused row, counted in the portfolio row of the project it names, and in the digest. -/
def viewBad (ex : Extras) (tenant : String) (now bucket : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) (bad : List Unreadable) : View :=
  let v := view ex tenant now bucket lives fins cs
  let pf := portfolioWith bad (portfolioRows ex now lives fins cs)
  { v with portfolio := pf.map ProjectRow.toRow, alerts := v.alerts ++ bad.map Unreadable.toRow, digest := (digestRows pf).map DigestLine.toRow }

/-- THE VIEW OF THE STORE'S PARSED LINES: every line read by its typed reader, the accepted rows projected, the refused ones alerts. Nothing aborts. -/
def viewOfParsed (ex : Extras) (tenant : String) (now bucket : Nat) (snap outs : List (Except String Json)) (cs : List Charter.Charter) : View :=
  let lr := readAll .snapshot liveOf 1 snap
  let fr := readAll .outcomes finishedOf 1 outs
  viewBad ex tenant now bucket (accepted lr) (accepted fr) cs (refused lr ++ refused fr)

/-- THE VIEW OF THE STORE'S LINES: each line parsed as JSON (`Json.parse`; a line that does not parse is a refused row), then `viewOfParsed`. -/
def viewOfLines (ex : Extras) (tenant : String) (now bucket : Nat) (snap outs : List String) (cs : List Charter.Charter) : View :=
  viewOfParsed ex tenant now bucket (snap.map Json.parse) (outs.map Json.parse) cs

/-- The claimed items of a pool given as the store's lines (the items whose worker's activity the I/O reads), by the same readers `viewOfLines` uses. -/
def claimedOfLines (snap outs : List String) : List String :=
  claimedItems (accepted (readAll .snapshot liveOf 1 (snap.map Json.parse))) (accepted (readAll .outcomes finishedOf 1 (outs.map Json.parse)))

/-- With nothing refused the view is `view`. -/
theorem viewBad_nil (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) : viewBad ex t n b l f c [] = view ex t n b l f c := by
  have h : portfolioWith [] (portfolioRows ex n l f c) = portfolioRows ex n l f c := by
    unfold portfolioWith namedCount
    simp
  simp only [viewBad, h, List.map_nil, List.append_nil]
  simp [view, digestRows]

/-- The queue, the workers and the trend are those of the accepted rows, whatever was refused (refusing a row changes no other row's key or value). -/
theorem viewBad_rows (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) (bad : List Unreadable) :
    (viewBad ex t n b l f c bad).queue = (view ex t n b l f c).queue ∧ (viewBad ex t n b l f c bad).workers = (view ex t n b l f c).workers ∧
    (viewBad ex t n b l f c bad).trend = (view ex t n b l f c).trend := ⟨rfl, rfl, rfl⟩

/-- The alerts of the accepted rows are kept, in front, and the refused rows follow, one each, in order. -/
theorem viewBad_alerts (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) (bad : List Unreadable) :
    (viewBad ex t n b l f c bad).alerts = (view ex t n b l f c).alerts ++ bad.map Unreadable.toRow := rfl

theorem viewBad_alerts_length (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) (bad : List Unreadable) :
    (viewBad ex t n b l f c bad).alerts.length = (alertRows ex n l f).length + bad.length := by
  simp [viewBad_alerts, view]

/-- The view of the lines does not depend on the refused lines: dropping them from the input gives the same queue, workers and trend. -/
theorem viewOfParsed_refusal_irrelevant (t : String) (n b : Nat) (snap outs : List (Except String Json)) (c : List Charter.Charter) :
    (viewOfParsed ex t n b snap outs c).queue = (viewOfParsed ex t n b (snap.filter fun x => (readLine liveOf x).toOption.isSome) (outs.filter fun x => (readLine finishedOf x).toOption.isSome) c).queue ∧
    (viewOfParsed ex t n b snap outs c).workers = (viewOfParsed ex t n b (snap.filter fun x => (readLine liveOf x).toOption.isSome) (outs.filter fun x => (readLine finishedOf x).toOption.isSome) c).workers ∧
    (viewOfParsed ex t n b snap outs c).trend = (viewOfParsed ex t n b (snap.filter fun x => (readLine liveOf x).toOption.isSome) (outs.filter fun x => (readLine finishedOf x).toOption.isSome) c).trend := by
  simp only [viewOfParsed, viewBad, view]
  rw [accepted_readAll_filter .snapshot liveOf snap 1 1, accepted_readAll_filter .outcomes finishedOf outs 1 1]
  exact ⟨rfl, rfl, rfl⟩

/-- A project's portfolio row counts the refused rows that name it; no project is added or dropped. -/
theorem portfolioWith_alerts (bad : List Unreadable) (rows : List ProjectRow) (r : ProjectRow) (h : r ∈ portfolioWith bad rows) :
    ∃ r0 ∈ rows, r.project = r0.project ∧ r.alerts = r0.alerts + namedCount bad r.project := by
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 h
  exact ⟨r0, hr0, rfl, rfl⟩

theorem portfolioWith_projects (bad : List Unreadable) (rows : List ProjectRow) : (portfolioWith bad rows).map (·.project) = rows.map (·.project) := by
  simp [portfolioWith, Function.comp_def]

/-- A refused row that names no project is in the alerts section only: the portfolio is untouched. -/
theorem portfolioWith_unnamed (bad : List Unreadable) (rows : List ProjectRow) (h : ∀ u ∈ bad, u.why.project = none) : portfolioWith bad rows = rows := by
  have hc : ∀ p, namedCount bad p = 0 := by
    intro p
    unfold namedCount
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro u hu; simp [h u hu]
  simp [portfolioWith, hc]

/-- The alerts keys are distinct: the accepted rows' alerts (no kind with the separator or `unreadableRow`), then the refused rows, whose positions differ. -/
theorem viewBad_alerts_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) (bad : List Unreadable)
    (hk : ∀ a ∈ alertRows ex n l f, NoSep a.kind ∧ a.kind ≠ unreadableKind)
    (hs : (bad.map fun u => (u.list, u.pos)).Nodup) : nodupKeys (viewBad ex t n b l f c bad).alerts := by
  have h1 : nodupKeys (view ex t n b l f c).alerts := view_alerts_nodupKeys t n b l f c (fun a ha => (hk a ha).1)
  unfold nodupKeys at h1 ⊢
  rw [viewBad_alerts, List.map_append, List.nodup_append]
  refine ⟨h1, ?_, ?_⟩
  · have hnos : NoSep unreadableKind := by decide +kernel
    rw [List.map_map]
    refine nodup_key bad (fun u => (u.list, u.pos)) (Prod.fst ∘ Unreadable.toRow) hs ?_
    intro u _ v _ e
    have e' : key2 unreadableKind u.subject = key2 unreadableKind v.subject := e
    have := key2_injective _ _ _ _ hnos hnos e'
    have := Unreadable.subject_injective u v this.2
    simp [this.1, this.2]
  · intro k hk1 k' hk2 e
    obtain ⟨x, hx, hxk⟩ := List.mem_map.1 hk1
    obtain ⟨y, hy, hyk⟩ := List.mem_map.1 hk2
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (show x ∈ (alertRows ex n l f).map AlertRow.toRow from hx)
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hy
    have hnos : NoSep unreadableKind := by decide +kernel
    have e' : key2 a.kind a.subject = key2 unreadableKind u.subject := by
      have : (a.toRow).1 = (Unreadable.toRow u).1 := by rw [hxk, hyk]; exact e
      exact this
    exact (hk a ha).2 (key2_injective _ _ _ _ (hk a ha).1 hnos e').1

/-- Every refused row is an alert of the view, and the alerts of the refused rows are as many as the refused rows. -/
theorem viewBad_mem (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) (bad : List Unreadable) (u : Unreadable) (h : u ∈ bad) :
    u.toRow ∈ (viewBad ex t n b l f c bad).alerts := by
  rw [viewBad_alerts]; exact List.mem_append_right _ (List.mem_map.2 ⟨u, h, rfl⟩)

/-- A view of only refused rows: no queue, no worker, no trend; the alerts are one per refused row. -/
theorem viewBad_only_bad (t : String) (n b : Nat) (c : List Charter.Charter) (bad : List Unreadable) :
    (viewBad ex t n b [] [] c bad).queue = [] ∧ (viewBad ex t n b [] [] c bad).workers = [] ∧ (viewBad ex t n b [] [] c bad).trend = [] ∧
    (viewBad ex t n b [] [] c bad).alerts = bad.map Unreadable.toRow := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [viewBad, view, trendRows, bucketIdx]
  · simp [viewBad_alerts, view, alertRows, pres, itemIds, uniq]

/-- The keys of the refused rows' alerts, across both lists, are distinct (the position is distinct within a list, the list's name tells the lists apart). -/
theorem viewOfParsed_refused_nodup (snap outs : List (Except String Json)) :
    ((refused (readAll .snapshot liveOf 1 snap) ++ refused (readAll .outcomes finishedOf 1 outs)).map fun u => (u.list, u.pos)).Nodup := by
  rw [List.map_append, List.nodup_append]
  have h1 := refused_pos_nodup .snapshot liveOf snap 1
  have h2 := refused_pos_nodup .outcomes finishedOf outs 1
  have key : ∀ (w : Which) (l : List Unreadable), (∀ u ∈ l, u.list = w) → (l.map (·.pos)).Nodup → (l.map fun u => (u.list, u.pos)).Nodup := by
    intro w l hw hn
    have : (l.map fun u => (u.list, u.pos)) = (l.map (·.pos)).map (fun q => (w, q)) := by
      rw [List.map_map]
      exact List.map_congr_left (fun u hu => by simp [hw u hu])
    rw [this]
    exact List.Pairwise.map (fun q => (w, q)) (fun x y h e => h (by simpa using e)) hn
  refine ⟨key .snapshot _ (fun u hu => (refused_pos _ _ _ _ u hu).2.2) h1, key .outcomes _ (fun u hu => (refused_pos _ _ _ _ u hu).2.2) h2, ?_⟩
  intro k hk k' hk' e
  subst e
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hk
  obtain ⟨v, hv, hvu⟩ := List.mem_map.1 hk'
  have a1 := (refused_pos _ _ _ _ u hu).2.2
  have a2 := (refused_pos _ _ _ _ v hv).2.2
  have := congrArg Prod.fst hvu
  simp [a1, a2] at this

/-- THE VIEW OF THE STORE'S LINES has distinct alert keys: the refused rows' alerts are distinct from each other and from the accepted rows' (no accepted alert's kind is `unreadableRow`). -/
theorem viewOfParsed_alerts_nodupKeys (t : String) (n b : Nat) (snap outs : List (Except String Json)) (c : List Charter.Charter)
    (hk : ∀ a ∈ alertRows ex n (accepted (readAll .snapshot liveOf 1 snap)) (accepted (readAll .outcomes finishedOf 1 outs)), NoSep a.kind ∧ a.kind ≠ unreadableKind) :
    nodupKeys (viewOfParsed ex t n b snap outs c).alerts :=
  viewBad_alerts_nodupKeys t n b _ _ c _ hk (viewOfParsed_refused_nodup snap outs)

/-- Every line is accepted or refused, once: the view's refused rows and accepted rows are the store's lines. -/
theorem viewOfParsed_count (snap outs : List (Except String Json)) :
    (accepted (readAll .snapshot liveOf 1 snap)).length + (refused (readAll .snapshot liveOf 1 snap)).length = snap.length ∧
    (accepted (readAll .outcomes finishedOf 1 outs)).length + (refused (readAll .outcomes finishedOf 1 outs)).length = outs.length :=
  ⟨accepted_refused_length _ _ _ _, accepted_refused_length _ _ _ _⟩

/-! ## Witnesses: a small pool, concrete -/

/-- No extras: no auto-retry kinds, no window, no activity. -/
def exNone : Extras := {}

/-- A live row: message `n`, item `id` of project `pr`, deps, and the snapshot's columns. -/
def mkLive (n : Nat) (id pr : String) (deps : List String) (visible exhausted : Bool) (host : Option String) (gen : Nat) (intent : String) : Live :=
  { snap := { msg := n, gen := gen, visible := visible, exhausted := exhausted, host := host, enq := 100, vt := if visible then 150 else 500, now := 200,
              body := { id := id, deps := deps, keys := [], cls := .impl, needs := [], retries := 2, priority := 3 } },
    project := pr, intent := intent }

def mkFin (n : Nat) (id pr : String) (fate : Fate) (tick : Nat) (spent wall : Option Nat) : Finished :=
  { msg := n, id := some id, host := "h1", tick := tick, fate := fate, project := some pr, spentPico := spent, wallS := wall }

/-- a: ready. b: waits for a (held). w: claimed by h1. x: depends on z, which blocked (blocked, depFailed). s: its lease lapsed (ready, and a stale lease). e: depends on d, which landed (ready). -/
def exLives : List Live :=
  [mkLive 1 "a" "p" [] true false none 0 "first line\nsecond", mkLive 2 "b" "p" ["a"] true false none 0 "wait",
   { mkLive 3 "w" "p" [] false false (some "h1") 1 "run" with run := some ⟨"i1", "edit", 7, 400⟩ },
   mkLive 4 "x" "q" ["z"] true false none 0 "dep", mkLive 5 "s" "q" [] true false (some "h2") 1 "stale", mkLive 6 "e" "p" ["d"] true false none 0 "go"]

def exFins : List Finished :=
  [mkFin 10 "d" "p" (.landed (some "abc1234")) 1000 (some 5) (some 7), mkFin 11 "z" "q" (.blocked "fuse") 1100 (some 9) none, mkFin 12 "k" "p" .cancelled 1200 none none]

def exCharters : List Charter.Charter := [{ Charter.budgeted with project := "p" }]

example : (queueRows exLives exFins).map (fun r => (r.id, r.state.name, r.blockKind)) =
    [("a", "ready", none), ("b", "held", none), ("w", "claimed", none), ("x", "blocked", some "depFailed"), ("s", "ready", none), ("e", "ready", none),
     ("d", "landed", none), ("z", "blocked", some "fuse"), ("k", "cancelled", none)] := by decide +kernel

example : (queueRows exLives exFins).map (fun r => (r.title, r.holder, r.landedSha, r.spentPico, r.wallSeconds)) =
    [("first line", none, none, none, none), ("wait", none, none, none, none), ("run", some "h1", none, some 7, none), ("dep", none, none, none, none),
     ("stale", none, none, none, none), ("go", none, none, none, none), ("", none, some "abc1234", some 5, some 7), ("", none, none, some 9, none), ("", none, none, none, none)] := by decide +kernel

/-- Non-vacuity of `queueRows_ids`, `queueRows_nodup`, `queueRows_length`: nine items, nine distinct rows. -/
example : (queueRows exLives exFins).length = 9 ∧ ((queueRows exLives exFins).map (·.id)).Nodup := ⟨by decide +kernel, queueRows_nodup _ _⟩

/-- A repeated id (a live row and its outcome, two outcomes of one id) is still one row. -/
example : (queueRows (exLives ++ exLives) (exFins ++ exFins)).length = 9 := by decide +kernel

/-- Non-vacuity of `queueRows_landed_row` and `queueRows_ready_no_sha`: the landed row has a sha, a ready row has none. -/
example : (queueRows exLives exFins).any (fun r => r.state == .landed && r.landedSha == some "abc1234") = true := by decide +kernel
example : (queueRows exLives exFins).any (fun r => r.state == .ready && r.landedSha == none) = true := by decide +kernel
example : ∀ r ∈ queueRows exLives exFins, r.landedSha = some "abc1234" → r.state = .landed := fun r h => queueRows_sha_landed _ _ r h _
/-- Non-vacuity of `queueRows_finished_sha`, BOTH cases: an outcome with a sha is a landed row with it, one without is a landed row with a null sha. -/
example : ∃ r ∈ queueRows [] [mkFin 1 "o" "p" (.landed (some "abc")) 5 none none], r.id = "o" ∧ r.state = .landed ∧ r.landedSha = some "abc" :=
  queueRows_finished_sha [] _ "o" (mkFin 1 "o" "p" (.landed (some "abc")) 5 none none) (some "abc") (by simp) (by decide +kernel) rfl
example : ∃ r ∈ queueRows [] [mkFin 1 "o" "p" (.landed none) 5 none none], r.id = "o" ∧ r.state = .landed ∧ r.landedSha = none :=
  queueRows_finished_sha [] _ "o" (mkFin 1 "o" "p" (.landed none) 5 none none) none (by simp) (by decide +kernel) rfl
example : (queueRows [] [mkFin 1 "o" "p" (.landed none) 5 none none]).map (fun r => (r.state.name, r.landedSha)) = [("landed", none)] := by decide +kernel
example : ∀ r ∈ queueRows exLives exFins, r.state = .landed → ∃ p ∈ pres exLives exFins, p.id = r.id ∧ ∃ s, p.st = .landed s ∧ r.landedSha = s :=
  fun r h => queueRows_landed_row _ _ r h
example : ∀ r ∈ queueRows exLives exFins, r.state = .blocked → r.blockKind.isSome = true := fun r h => (queueRows_blocked_kind _ _ r h).1
example : (queueRows exLives exFins).any (fun r => r.state == .blocked && r.blockKind == some "fuse") = true := by decide +kernel

/-- Non-vacuity of `fateOfEnding_landed` and `fateOfEnding_landed_iff`: a landed ending with no sha has no fate. -/
example : fateOfEnding .landed none none = .landed none := by decide
example : fateOfEnding .done none none = .blocked "done" := by decide
example : fateOfEnding .finding (some "verified") (some "bad") = .finding := rfl
example : (alertRows exNone 300 [] [mkFin 1 "r" "p" .finding 100 none none]).isEmpty := by decide +kernel
example : fateOfEnding .landed (some "verified") (some "abc1234") = .landed (some "abc1234") := by decide

/-- The board's six states, over the example pool, by project. -/
example : tallyOf (queueRows exLives exFins) "p" = ⟨2, 1, 1, 1, 0, 1⟩ := by decide +kernel
example : tallyOf (queueRows exLives exFins) "q" = ⟨1, 0, 0, 0, 2, 0⟩ := by decide +kernel
/-- Non-vacuity of `tally_total`: 2+1+1+1+0+1 = 6 rows of `p`. -/
example : ((queueRows exLives exFins).filter (·.project == "p")).length = 6 := by decide +kernel

example : (portfolioRows exNone 1250 exLives exFins exCharters).map (fun r => ((r.project, r.ready, r.held, r.blocked), (r.running, r.spentPico, r.budgetPico, r.alerts))) =
    [(("p", 2, 1, 0), (1, 0, some 100, 0)), (("q", 1, 0, 2), (0, 9, none, 3))] := by decide +kernel

/-- The alerts: each blocked row (kind = block kind, subject = item) and the stale lease. -/
example : (alertRows exNone 1250 exLives exFins).map (fun a => (a.kind, a.subject, a.since)) =
    [("depFailed", "x", 100), ("staleLease", "s", 150), ("fuse", "z", 1100)] := by decide +kernel

/-- Non-vacuity of `workerRows_length`: one claimed item, one worker, 850 seconds since the claim at 400. -/
example : (workerRows exNone 1250 exLives exFins).map (fun w => (w.host, w.«instance», w.item, w.phase, w.sinceSeconds)) = [("h1", "i1", "w", "edit", 850)] := by decide +kernel
/-- The spend is the run record's (here 7); the idle seconds are none: nothing was read for this worker. -/
example : (workerRows exNone 1250 exLives exFins).map (fun w => w.spentPico) = [some 7] := by decide +kernel
example : (workerRows exNone 1250 exLives exFins).map (fun w => w.idleSeconds) = [none] := by decide +kernel
example : (workerRows exNone 1250 exLives exFins).length = 1 := by decide +kernel

/-- Non-vacuity of the spend theorems: the budget is 100 pico-dollars per 10 seconds, so a landing at 1000 is outside the window ending 1250 and inside the one ending 1005. -/
example : spentOf exCharters "p" 1250 exFins = 0 := by decide +kernel
example : spentOf exCharters "p" 1005 exFins = 5 := by decide +kernel
example : spentOf exCharters "q" 1250 exFins = 9 := by decide +kernel
example : budgetPicoOf exCharters "p" = some 100 ∧ budgetPicoOf exCharters "q" = none := by decide +kernel
example : budgetPicoOf exCharters "p" = some 100 :=
  budgetPicoOf_charter exCharters { Charter.budgeted with project := "p" } ⟨100, 10⟩ (by decide +kernel) rfl

/-- Non-vacuity of the trend theorems: buckets of 100 seconds from the earliest outcome (1000) to `now` 1250 are `[1000, 1100)` and `[1100, 1200)`. -/
example : (trendRows 100 1250 exFins).map (fun t => (t.series, t.«at», t.value)) =
    [("landed", 1000, 1), ("landed", 1100, 0), ("spend", 1000, 5), ("spend", 1100, 9)] := by decide +kernel
example : (trendRows 100 1250 exFins).length = 4 := by decide +kernel
example : trendRows 0 1250 exFins = [] := trendRows_zero_bucket _ _
example : ∀ t ∈ trendRows 100 1250 exFins, t.«at» + 100 ≤ 1250 := fun t h => trendRows_whole 100 1250 exFins t h

/-- Non-vacuity of `digestRows_lines`. -/
example : (digestRows (portfolioRows exNone 1250 exLives exFins exCharters)).map (·.line) =
    ["p ready=2 held=1 blocked=0 running=1 spent_pico=0 budget_pico=100 alerts=0", "q ready=1 held=0 blocked=2 running=0 spent_pico=9 budget_pico=none alerts=3"] := by decide +kernel

/-- The view's keys are distinct in every section (the hypotheses of `view_nodupKeys` hold here). -/
example : ∃ _ : (∀ a ∈ alertRows exNone 1250 exLives exFins, NoSep a.kind), True := ⟨by decide +kernel, trivial⟩
example : nodupKeys (view exNone "t" 1250 100 exLives exFins exCharters).queue ∧ nodupKeys (view exNone "t" 1250 100 exLives exFins exCharters).portfolio ∧
    nodupKeys (view exNone "t" 1250 100 exLives exFins exCharters).workers ∧ nodupKeys (view exNone "t" 1250 100 exLives exFins exCharters).alerts ∧
    nodupKeys (view exNone "t" 1250 100 exLives exFins exCharters).trend ∧ nodupKeys (view exNone "t" 1250 100 exLives exFins exCharters).digest :=
  view_nodupKeys "t" 1250 100 exLives exFins exCharters (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The view is a function of its inputs, and the same inputs give the same sections. -/
example : (view exNone "t" 1250 100 exLives exFins exCharters).queue = (view exNone "u" 1250 100 exLives exFins exCharters).queue := rfl

/-- The delta between two successive views is `diff`: item `a` lands (its live row is gone, an outcome is there), and so `b`, which waited for it, is ready. Exactly those two rows change. -/
def exLives2 : List Live := exLives.drop 1
def exFins2 : List Finished := exFins ++ [mkFin 13 "a" "p" (.landed (some "def5678")) 1240 (some 3) (some 2)]

example : (delta View.queue (view exNone "t" 1250 100 exLives exFins exCharters) (view exNone "t" 1250 100 exLives2 exFins2 exCharters)).map Change.key = ["b", "a"] := by decide +kernel
example : (delta View.queue (view exNone "t" 1250 100 exLives exFins exCharters) (view exNone "t" 1250 100 exLives exFins exCharters)) = [] :=
  queue_delta_self _ _ _ _ _ _ (by unfold Renderable; decide +kernel)
example : ∀ k, lookup (apply (delta View.queue (view exNone "t" 1250 100 exLives exFins exCharters) (view exNone "t" 1250 100 exLives exFins exCharters))
    (view exNone "t" 1250 100 exLives exFins exCharters).queue) k = lookup (view exNone "t" 1250 100 exLives exFins exCharters).queue k :=
  queue_delta_apply _ _ _ _ _ _ _ _ _ _ _ _ (faithful_self _)

/-! ### Witnesses of what an alert means

A pool at `now` = 5200 with the window 1000 and the auto-retry kinds `runFailed`, `noAccess`: `old` (blocked `fuse` at 100: too old), `sup` (blocked `fuse` at 5000, its retry `sup-retry` LANDED: superseded), `infra` (blocked `runFailed` at 5000, its retry `infra-retry` is `ready`: in flight),
`infra2` (blocked `runFailed` at 5000, NO retry: an alert), `need` (blocked `fuse` at 5000: an alert), and the cancelled `can`. -/

def exAlertFins : List Finished :=
  [mkFin 20 "old" "p" (.blocked "fuse") 100 none none, mkFin 21 "sup" "p" (.blocked "fuse") 5000 none none, mkFin 22 "sup-retry" "p" (.landed (some "abc")) 5100 none none,
   mkFin 23 "infra" "p" (.blocked "runFailed") 5000 none none, mkFin 24 "infra2" "p" (.blocked "runFailed") 5000 none none,
   mkFin 25 "need" "p" (.blocked "fuse") 5000 none none, mkFin 26 "can" "p" .cancelled 5000 none none]

def exAlertLives : List Live := [mkLive 30 "infra-retry" "p" [] true false none 0 "retry"]

def exAuto : Extras := { retryKinds := ["runFailed", "noAccess"], window := some 1000 }

/-- Exactly the two blocks that need a person: `infra2` (an auto-retry kind with no retry) and `need`. -/
example : (alertRows exAuto 5200 exAlertLives exAlertFins).map (fun a => (a.kind, a.subject, a.since)) = [("runFailed", "infra2", 5000), ("fuse", "need", 5000)] := by decide +kernel

/-- Non-vacuity of `needsPerson_landedRetry`: `sup` has a landed retry, and is no alert. -/
example : (queueRows exAlertLives exAlertFins).any (fun r => r.id == "sup" && landedRetry (queueRows exAlertLives exAlertFins) r) = true := by decide +kernel
/-- Non-vacuity of `needsPerson_inFlight`: `infra`'s retry is ready. -/
example : (queueRows exAlertLives exAlertFins).any (fun r => r.id == "infra" && retryInFlight (queueRows exAlertLives exAlertFins) r) = true := by decide +kernel
/-- Non-vacuity of `needsPerson_stale` and `recent_in_window`: `old` (at 100) is outside the window, `need` (at 5000) inside. -/
example : (queueRows exAlertLives exAlertFins).any (fun r => r.id == "old" && !recent exAuto 5200 r) = true ∧
    (queueRows exAlertLives exAlertFins).any (fun r => r.id == "need" && recent exAuto 5200 r) = true := by decide +kernel
/-- Non-vacuity of `recent_no_window`, and the converse: with NO window `old` is an alert too (and with no auto-retry kinds `infra` is not one only because its retry is in flight, `infra2` is one). -/
example : (alertRows { exAuto with window := none } 5200 exAlertLives exAlertFins).map (·.subject) = ["old", "infra2", "need"] := by decide +kernel
example : (alertRows { exAuto with retryKinds := [] } 5200 exAlertLives exAlertFins).map (·.subject) = ["infra2", "need"] := by decide +kernel
/-- Non-vacuity of `needsPerson_autoRetried`: an auto-retry kind with a retry row that is not in flight (`infra3`, whose retry BLOCKED) is no alert; the retry is. A kind not in the list with a blocked retry is one. -/
example : (alertRows exAuto 5200 [] [mkFin 40 "i3" "p" (.blocked "runFailed") 5000 none none, mkFin 41 "i3-retry" "p" (.blocked "runFailed") 5100 none none]).map (·.subject) = ["i3-retry"] := by decide +kernel
example : (alertRows { exAuto with retryKinds := [] } 5200 [] [mkFin 40 "i3" "p" (.blocked "runFailed") 5000 none none, mkFin 41 "i3-retry" "p" (.blocked "runFailed") 5100 none none]).map (·.subject) = ["i3", "i3-retry"] := by decide +kernel
/-- The same title, the same project, a later landing supersedes (`landedSameTitle`); an empty title never does. -/
def exRow : QueueRow := { id := "a", project := "p", title := "fix it", state := .blocked, priority := 0, cls := "", holder := none, deps := [], blockKind := some "fuse", «at» := 100, spentPico := none, wallSeconds := none, landedSha := none }
example : landedSameTitle [{ exRow with id := "b", state := .landed, «at» := 200 }] exRow = true := by decide +kernel
example : landedSameTitle [{ exRow with id := "b", state := .landed, «at» := 50 }] exRow = false := by decide +kernel
example : landedSameTitle [{ exRow with id := "b", state := .landed, «at» := 200, title := "" }] { exRow with title := "" } = false := by decide +kernel
example : alertOf exNone 300 [{ exRow with id := "b", state := .landed, «at» := 200 }] ⟨"a", "p", "", 0, "", [], .blocked "fuse", 100, none, none, none, 0, none, none⟩ exRow = none := by decide +kernel
/-- (1) THE REPLACED PREDICATE, the Toast shape: a block (`toast-170e4e`, blocked, at 100) and the same title and project resubmitted under a NEW id that LANDED later (`toast-5a131b`, at 200): the block is replaced and no alert. -/
def toastBlocked : QueueRow := { exRow with id := "toast-170e4e", title := "toast the toast" }
def toastLanded : QueueRow := { toastBlocked with id := "toast-5a131b", state := .landed, blockKind := none, «at» := 200 }
example : replaced [toastBlocked, toastLanded] toastBlocked = true := by decide +kernel
example : needsPerson exNone 300 [toastBlocked, toastLanded] toastBlocked "fuse" = false := needsPerson_replaced _ _ _ _ (by decide +kernel)
/-- ... and a later row IN FLIGHT (ready or claimed) replaces it too. -/
example : replaced [toastBlocked, { toastLanded with state := .ready }] toastBlocked = true ∧ replaced [toastBlocked, { toastLanded with state := .claimed }] toastBlocked = true := by decide +kernel
/-- A later row that is held, blocked or cancelled does not replace it. -/
example : replaced [{ toastLanded with state := .held }] toastBlocked = false ∧ replaced [{ toastLanded with state := .blocked }] toastBlocked = false ∧
    replaced [{ toastLanded with state := .cancelled }] toastBlocked = false := by decide +kernel
/-- (2) A block whose only same-titled row is OLDER (or of the same time: a tie is not later) still is an alert: the rule is about LATER rows. -/
example : replaced [toastBlocked, { toastLanded with «at» := 100 }] toastBlocked = false := by decide +kernel
example : needsPerson exNone 300 [toastBlocked, { toastLanded with «at» := 50 }] toastBlocked "fuse" = true := by decide +kernel
example : replaced [toastBlocked, { toastLanded with «at» := 50 }] toastBlocked = false := replaced_not_later _ _ (by decide +kernel)
/-- (3) An empty title never replaces anything: two blocked rows with empty titles stay alerts, and a later landed row of an empty title does not replace. -/
example : replaced [{ toastBlocked with title := "" }, { toastLanded with title := "" }] { toastBlocked with title := "" } = false := replaced_empty_title _ _ rfl
example : needsPerson exNone 300 [{ toastBlocked with title := "" }, { toastLanded with title := "" }] { toastBlocked with title := "" } "fuse" = true := by decide +kernel
example : (alertRows exNone 300 [] [mkFin 1 "e1" "p" (.blocked "fuse") 100 none none, mkFin 2 "e2" "p" (.blocked "fuse") 200 none none]).map (·.subject) = ["e1", "e2"] := by decide +kernel
/-- (4) A row of another project with the same title does not replace the block. -/
example : needsPerson exNone 300 [toastBlocked, { toastLanded with project := "other" }] toastBlocked "fuse" = true := by decide +kernel
example : replaced [{ toastLanded with project := "other" }] toastBlocked = false := replaced_other_project _ _ (by decide +kernel)
/-- A row of the same id is no replacement (the item is not its own replacement). -/
example : replaced [{ toastLanded with id := toastBlocked.id }] toastBlocked = false := by decide +kernel
/-- The Toast shape through `alertRows`, from outcomes that carry their intent: the block is no alert; with the landed row OLDER it is one, carrying its title (6). -/
def toastBlockedFin (at_ : Nat) : Finished := { mkFin 1 "toast-170e4e" "p" (.blocked "fuse") at_ none none with intent := some "toast the toast\nmore words" }
def toastLandedFin (at_ : Nat) : Finished := { mkFin 2 "toast-5a131b" "p" (.landed (some "abc")) at_ none none with intent := some "toast the toast" }
example : (alertRows exNone 300 [] [toastBlockedFin 100, toastLandedFin 200]).map (·.subject) = [] := by decide +kernel
example : (alertRows exNone 300 [] [toastBlockedFin 200, toastLandedFin 100]).map (fun a => (a.subject, a.title)) = [("toast-170e4e", "toast the toast")] := by decide +kernel
/-- (6) Non-vacuity of `alertOf_title`: the alert's title is its queue row's. -/
example : ∀ a ∈ alertRows exNone 300 [] [toastBlockedFin 200, toastLandedFin 100], ∃ r ∈ queueRows [] [toastBlockedFin 200, toastLandedFin 100], r.id = a.subject ∧ a.title = r.title := by
  intro a ha
  unfold alertRows at ha
  obtain ⟨p, hp, hpa⟩ := List.mem_filterMap.1 ha
  exact ⟨finalRow (pres [] [toastBlockedFin 200, toastLandedFin 100]) p, List.mem_map.2 ⟨p, (List.mem_filter.mp hp).1, rfl⟩,
    (alertOf_subject _ _ _ _ rfl a hpa).symm, alertOf_title _ _ _ _ _ hpa⟩
/-- Non-vacuity of `alertOf_cancelled`/`alertOf_unblocked`: a cancelled row is no alert. -/
example : alertOf exNone 300 [] ⟨"a", "p", "", 0, "", [], .cancelled, 100, none, none, none, 0, none, none⟩ { exRow with state := .cancelled, blockKind := none } = none :=
  alertOf_cancelled _ _ _ _ rfl rfl
/-- Each alert row carries its title and project (the queue row's own). -/
example : (alertRows exNone 300 [{ (mkLive 1 "z" "p" [] true false none 2 "do it\nmore") with snap := { (mkLive 1 "z" "p" [] true false none 2 "x").snap with exhausted := true } }] []).map (fun a => (a.kind, a.title, a.project)) = [("lost", "do it", "p")] := by decide +kernel

/-- The portfolio row's `alerts` counts exactly the alert rows naming the project (`projectRow_counts`): the pool above has two for `p`. -/
example : (portfolioRows exAuto 5200 exAlertLives exAlertFins []).map (fun r => (r.project, r.alerts)) = [("p", 2)] := by decide +kernel
/-- Non-vacuity of `workerRows_idle`: a worker whose item has an activity time read (4000) is idle 1200 seconds at 5200; one with none has null. -/
example : (workerRows { activity := [("w", 4000)] } 1250 exLives exFins).map (·.idleSeconds) = [some (1250 - 4000)] := by decide +kernel
example : (workerRows { activity := [("w", 50)] } 1250 exLives exFins).map (·.idleSeconds) = [some 1200] := by decide +kernel
example : (workerRows { activity := [("other", 50)] } 1250 exLives exFins).map (·.idleSeconds) = [none] := by decide +kernel
/-- Non-vacuity of `workerRows_spent`: a claimed item with no run record has spend `null` (not 0). -/
example : (workerRows exNone 1250 [mkLive 9 "n" "p" [] false false (some "h1") 1 "x"] []).map (·.spentPico) = [none] := by decide +kernel
example : claimedItems exLives exFins = ["w"] := by decide +kernel
/-- The view is a function of its inputs, including the extras: `view_congr`. -/
example : view exAuto "t" 5200 100 exAlertLives exAlertFins [] = view exAuto "t" 5200 100 exAlertLives exAlertFins [] := rfl

/-! ### The readers, on the store's rows -/

def liveJ : Json := Json.mkObj [("msg_id", (1 : Nat)), ("gen", (0 : Nat)), ("visible", true), ("exhausted", false), ("host", Json.null),
  ("enq_at", (100 : Nat)), ("vt_at", (100 : Nat)), ("db_now", (200 : Nat)),
  ("body", Json.mkObj [("id", "a"), ("deps", Json.arr #[]), ("keys", Json.arr #[]), ("class", "impl"), ("needs", Json.arr #[]), ("retries", (2 : Nat)),
    ("priority", (3 : Nat)), ("project", "p"), ("intent", "first line\nsecond")])]

def finJ (word : String) : Json := Json.mkObj [("msg_id", (10 : Nat)), ("id", "d"), ("gen", (1 : Nat)), ("host", "h1"), ("at", (1000 : Nat)),
  ("body", Json.mkObj [("outcome", word), ("kind", "verified"), ("landedSha", "abc1234"), ("project", "p"), ("spentPico", (5 : Nat)), ("wallS", (7 : Nat))])]

example : (liveOf liveJ).toOption.map (fun l => (l.snap.body.id, l.project, firstLine l.intent)) = some ("a", "p", "first line") := by decide +kernel
example : (finishedOf (finJ "landed")).toOption.map (fun f => (f.id, f.fate, f.spentPico, f.wallS, f.project)) =
    some (some "d", .landed (some "abc1234"), some 5, some 7, some "p") := by decide +kernel
example : (finishedOf (finJ "blocked")).toOption.map (·.fate) = some (.blocked "verified") := by decide +kernel
example : (finishedOf (finJ "finished")).toOption = none := by decide +kernel
/-- A landed outcome with no `landedSha` is read: a landed fate with no sha (an outcome recorded before the field existed). -/
example : (finishedOf (Json.mkObj [("msg_id", (10 : Nat)), ("id", "d"), ("gen", (1 : Nat)), ("host", "h1"), ("at", (1000 : Nat)),
    ("body", Json.mkObj [("outcome", "landed")])])).toOption.map (·.fate) = some (.landed none) := by decide +kernel

/-! ### Witnesses of the refused rows -/

def goodLive : Except String Json := .ok liveJ
def badLine : Except String Json := .error "unexpected character"
def noShaOut : Except String Json := .ok (Json.mkObj [("msg_id", (11 : Nat)), ("id", "e"), ("gen", (1 : Nat)), ("host", "h1"), ("at", (1000 : Nat)),
  ("body", Json.mkObj [("outcome", "landed"), ("project", "p")])])
def badOut : Except String Json := .ok (Json.mkObj [("msg_id", (12 : Nat)), ("id", "f"), ("gen", (1 : Nat)), ("host", "h1"), ("at", (1000 : Nat)),
  ("body", Json.mkObj [("outcome", "finished"), ("project", "p")])])

/-- A readable snapshot row, an unreadable one; a landed outcome without a sha, an unreadable outcome that names its message and project. -/
example : (accepted (readAll .snapshot liveOf 1 [goodLive, badLine])).length = 1 := by decide +kernel
example : (refused (readAll .snapshot liveOf 1 [goodLive, badLine])).map (fun u => (u.list.name, u.pos, u.why.msg, u.why.project)) = [("snapshot", 2, none, none)] := by decide +kernel
example : (refused (readAll .outcomes finishedOf 1 [noShaOut, badOut])).map (fun u => (u.subject, u.why.msg, u.why.project)) = [("outcomes row 2", some 12, some "p")] := by decide +kernel
example : (accepted (readAll .outcomes finishedOf 1 [noShaOut, badOut])).map (·.fate) = [.landed none] := by decide +kernel

/-- The view of those lines: the no-sha outcome is a landed row with a null sha, the unreadable outcome one alert, counted in project `p`'s portfolio row. -/
example : (queueRows (accepted (readAll .snapshot liveOf 1 [goodLive, badLine])) (accepted (readAll .outcomes finishedOf 1 [noShaOut, badOut]))).map (fun r => (r.id, r.state.name, r.landedSha)) =
    [("a", "ready", none), ("e", "landed", none)] := by decide +kernel
example : ((viewOfParsed exNone "t" 1250 100 [goodLive, badLine] [noShaOut, badOut] exCharters).alerts.map (·.1)) =
    [key2 "unreadableRow" "snapshot row 2", key2 "unreadableRow" "outcomes row 2"] := by decide +kernel
example : (viewOfParsed exNone "t" 1250 100 [goodLive, badLine] [noShaOut, badOut] exCharters).alerts.length = 2 := by decide +kernel
example : (portfolioWith (refused (readAll .snapshot liveOf 1 [goodLive, badLine]) ++ refused (readAll .outcomes finishedOf 1 [noShaOut, badOut]))
    (portfolioRows exNone 1250 (accepted (readAll .snapshot liveOf 1 [goodLive, badLine])) (accepted (readAll .outcomes finishedOf 1 [noShaOut, badOut])) exCharters)).map (fun r => (r.project, r.alerts)) =
    [("p", 1)] := by decide +kernel
/-- Non-vacuity of `viewOfParsed_alerts_nodupKeys`, `viewBad_nil` and `viewBad_only_bad`: only bad rows give an empty queue and one alert each. -/
example : ∀ a ∈ alertRows exNone 1250 (accepted (readAll .snapshot liveOf 1 [goodLive, badLine])) (accepted (readAll .outcomes finishedOf 1 [noShaOut, badOut])),
    NoSep a.kind ∧ a.kind ≠ unreadableKind := by decide +kernel
example : nodupKeys (viewOfParsed exNone "t" 1250 100 [goodLive, badLine] [noShaOut, badOut] exCharters).alerts :=
  viewOfParsed_alerts_nodupKeys _ _ _ _ _ _ (by decide +kernel)
example : (viewOfParsed exNone "t" 1250 100 [badLine, badLine] [badOut] exCharters).queue = [] ∧ (viewOfParsed exNone "t" 1250 100 [badLine, badLine] [badOut] exCharters).alerts.length = 3 := by decide +kernel
example : viewBad exNone "t" 1250 100 exLives exFins exCharters [] = view exNone "t" 1250 100 exLives exFins exCharters := viewBad_nil _ _ _ _ _ _
/-- Refusing a row changes nothing about the others: the same queue without the bad line. -/
example : (viewOfParsed exNone "t" 1250 100 [goodLive, badLine] [noShaOut, badOut] exCharters).queue.map (·.1) = (viewOfParsed exNone "t" 1250 100 [goodLive] [noShaOut] exCharters).queue.map (·.1) := by decide +kernel
/-- Non-vacuity of `portfolioWith_unnamed`: a refused row that names no project leaves the portfolio as it was (it is an alert only). -/
example : (viewOfParsed exNone "t" 1250 100 [goodLive, badLine] [] exCharters).portfolio.map (·.1) = (viewOfParsed exNone "t" 1250 100 [goodLive] [] exCharters).portfolio.map (·.1) := by decide +kernel
example : (viewOfParsed exNone "t" 1250 100 [goodLive, badLine] [] exCharters).alerts.length = 1 := by decide +kernel

end LungSpec.FleetProject
