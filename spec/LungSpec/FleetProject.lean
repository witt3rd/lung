import LungSpec.FleetView
import LungSpec.PoolRowsRead
import LungSpec.Charter
/-! # LungSpec.FleetProject: the projection from the pool's rows to the console's `FleetView` sections (decisions 0054 principle 2, 0055 consequence 4), as a pure spec

STATUS: unwired (nothing in `impl/` imports it). The spec lands first, the wiring after. `FleetView` says what a view IS (keyed sections, a delta between two views); this module says what the pool's rows MAKE of it, as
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
`portfolio_total` (the counts of a `ProjectRow` are exactly the counts of that project's rows, and the six counts add up to the number of its rows); `queueRows_landed_sha`, `queueRows_sha_iff`, `queueRows_ready_no_sha`,
`queueRows_blocked_kind` (a landed row has a sha, a ready row none, a blocked row a kind); `workerRows_length`, `workerRows_claimed` (one worker row per claimed item); `spentOf_budget`, `spentOf_no_budget`, `budgetPicoOf_charter` (spend within the
charter's period, in pico-dollars); `trendRows_length`, `trendRows_whole` (a trend point per whole bucket, the bucket an input); `digestRows_lines` (one line per project, `FleetView.digestLine`); `view_congr`, `view_queue_ignores_now` (the view
is a function of its inputs); `view_nodupKeys` (each section's keys are distinct, `FleetView.nodupKeys`); `view_delta_apply` (the delta between two successive views is `FleetView.diff`, and applying it to the old view gives the new one by lookup:
`FleetView.diff_apply`).

Not proved: that the store's rows are the rows the readers are given, that the caller's `Run` is the host's run record, and `Faithful` (a hypothesis of `diff_apply`, true of any row built once). Honest gaps, each a typed field the store does not yet write:
the snapshot has no claim time (`lung.hold.at`), so a claimed row's `at` and a worker's seconds since the claim fall back on the enqueue time unless a `Run` says; a finished item with no live row has no `class`, `priority`, `deps` or `title`. -/
namespace LungSpec.FleetProject
open Lean LungSpec.PoolRowsRead LungSpec.FleetView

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

/-- How a finished item ended, as the board needs it: landed (with the commit), blocked (with its kind word), or cancelled. -/
inductive Fate where
  | landed (sha : String)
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
  deriving DecidableEq, Repr

/-- The fate an ending and its two typed words give. A landed ending needs its sha (`PoolEvent.word_landed_iff`: landed only with a commit), and has none without it. `done` and `needsClarification` are not landed: blocked, the row's own kind or else the ending's own name. -/
def fateOfEnding : Ending → Option String → Option String → Option Fate
  | .landed, _, sha => sha.map Fate.landed
  | .blocked, kind, _ => some (.blocked (kind.getD "blocked"))
  | .done, kind, _ => some (.blocked (kind.getD "done"))
  | .needsClarification, kind, _ => some (.blocked (kind.getD "needsClarification"))
  | .cancelled, _, _ => some .cancelled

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

/-- A finished row, typed: `PoolRowsRead.outOf` and the body's `kind`, `landedSha`, `project`, `spentPico`, `wallS`. A landed outcome with no `landedSha` is refused by name. -/
def finishedOf (j : Json) : Except String Finished := do
  let o ← outOf j
  let b ← record j "body"
  let kind ← text? b "kind"
  let sha ← text? b "landedSha"
  match fateOfEnding o.ending kind sha with
  | none => .error "outcome: a landed outcome names no landedSha"
  | some fate =>
    return { msg := o.msg, id := o.id, host := o.host, tick := o.tick, fate := fate, project := ← text? b "project",
             spentPico := ← number? b "spentPico", wallS := ← number? b "wallS" }

/-- Only a landed ending with no sha has no fate. -/
theorem fateOfEnding_none_iff (e : Ending) (k s : Option String) : fateOfEnding e k s = none ↔ e = .landed ∧ s = none := by
  cases e <;> cases s <;> simp [fateOfEnding]

/-- A landed fate carries the sha the outcome named. -/
theorem fateOfEnding_landed (k : Option String) (sha : String) : fateOfEnding .landed k (some sha) = some (.landed sha) := rfl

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
  | pending (delayed : Bool)
  | claimed (host : String)
  | landed (sha : String)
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
  | .landed s => some s
  | _ => none

def PState.delayed : PState → Bool
  | .pending d => d
  | _ => false

/-- The pool state this stands for (a blocked row's kind is carried beside it: `stateOf` too keeps none). -/
def PState.toPool : PState → VbmDispatcher.Pool.State
  | .pending _ => .pending
  | .claimed _ => .claimed ⟨0⟩
  | .landed _ => .landed ⟨[]⟩
  | .blocked _ => .blocked .lost
  | .cancelled => .cancelled

def Fate.toP : Fate → PState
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

/-- The item a finished row is (its id given; no live row, so no class, priority, deps or title). -/
def preOfFin (id : String) : Option Finished → Pre
  | some f => { id := id, project := f.project.getD "", title := "", priority := 0, cls := "", deps := [], st := f.fate.toP, «at» := f.tick,
                spentPico := f.spentPico, wallS := f.wallS, stale := none, claimedAt := f.tick, run := none }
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
  | .blocked k => (.blocked, some k)
  | .cancelled => (.cancelled, none)

/-- The board's mapping IS `ofPool` on the pool state the item stands for (a pending item none of whose dependencies failed). -/
theorem stateKind_ofPool (st : PState) (met : Bool) : (stateKind st met false).1 = ofPool met st.delayed st.toPool := by
  cases st with
  | pending d => cases d <;> cases met <;> simp [stateKind, ofPool, PState.delayed, PState.toPool]
  | claimed h => simp [stateKind, ofPool, PState.toPool]
  | landed h => simp [stateKind, ofPool, PState.toPool]
  | blocked h => simp [stateKind, ofPool, PState.toPool]
  | cancelled => simp [stateKind, ofPool, PState.toPool]

/-- A finished item's board state is the mapping of `PoolRowsRead.stateOf` of its ending (for the endings a fate is made of). -/
theorem fateState_ofPool (e : Ending) (k s : Option String) (f : Fate) (h : fateOfEnding e k s = some f) (met held : Bool) :
    (stateKind f.toP met false).1 = ofPool met held (stateOf e) := by
  cases e <;> cases f <;> simp_all [fateOfEnding, stateKind, ofPool, stateOf, Fate.toP]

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
  deriving DecidableEq, Repr

/-- The board row of an item, its dependencies looked up among all the items. -/
def finalRow (ps : List Pre) (p : Pre) : QueueRow :=
  let sk := stateKind p.st (p.deps.all (landedIn ps)) (p.deps.any (failedIn ps))
  { id := p.id, project := p.project, title := p.title, state := sk.1, priority := p.priority, cls := p.cls, holder := p.st.holder, deps := p.deps,
    blockKind := sk.2, «at» := p.«at», spentPico := p.spentPico, wallSeconds := p.wallS, landedSha := p.st.sha }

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

theorem sha_isSome (st : PState) : st.sha.isSome = true ↔ st.isLanded = true := by
  cases st <;> simp [PState.sha, PState.isLanded]

theorem stateKind_blocked_kind (st : PState) (met failed : Bool) :
    ((stateKind st met failed).1 = .blocked → (stateKind st met failed).2.isSome = true) ∧
    ((stateKind st met failed).1 ≠ .blocked → (stateKind st met failed).2 = none) := by
  cases st <;> simp [stateKind] <;> (try split) <;> (try split) <;> simp

theorem stateKind_ready (st : PState) (met failed : Bool) : (stateKind st met failed).1 = .ready → st.sha = none := by
  cases st <;> simp [stateKind, PState.sha] <;> (try split) <;> (try split) <;> simp

/-- A landed row has a sha; no other row has one (so a ready row has none). -/
theorem queueRows_sha_iff (lives : List Live) (fins : List Finished) (r : QueueRow) (h : r ∈ queueRows lives fins) :
    r.landedSha.isSome = true ↔ r.state = .landed := by
  unfold queueRows at h
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
  simp only [finalRow]
  rw [sha_isSome, stateKind_landed]

theorem queueRows_landed_sha (lives : List Live) (fins : List Finished) (r : QueueRow) (h : r ∈ queueRows lives fins)
    (hl : r.state = .landed) : ∃ s, r.landedSha = some s := by
  have := (queueRows_sha_iff lives fins r h).2 hl
  exact Option.isSome_iff_exists.1 this

theorem queueRows_ready_no_sha (lives : List Live) (fins : List Finished) (r : QueueRow) (h : r ∈ queueRows lives fins)
    (hr : r.state = .ready) : r.landedSha = none := by
  have := queueRows_sha_iff lives fins r h
  cases hs : r.landedSha with
  | none => rfl
  | some s => simp [hs, hr] at this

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
  (r.id, Json.mkObj [("id", Json.str r.id), ("project", Json.str r.project), ("title", Json.str r.title), ("state", Json.str r.state.name),
    ("priority", num r.priority), ("class", Json.str r.cls), ("holder", optStr r.holder),
    ("deps", Json.arr (r.deps.map Json.str).toArray), ("block_kind", optStr r.blockKind), ("at", num r.«at»),
    ("spent_pico", optNum r.spentPico), ("wall_seconds", optNum r.wallSeconds), ("landed_sha", optStr r.landedSha)])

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

/-- The alert of an item, with its project: a blocked row is an alert of kind = its block kind, subject = the item, since the row's `at`; any other row whose lease lapsed with nobody
taking the item again is a `staleLease` alert, since the lease's expiry. At most one alert per item. -/
def alertOf (p : Pre) (r : QueueRow) : Option (String × AlertRow) :=
  match r.state with
  | .blocked => r.blockKind.map fun k => (r.project, { kind := k, subject := r.id, since := r.«at» })
  | _ => p.stale.map fun e => (r.project, { kind := "staleLease", subject := r.id, since := e })

def alertPairs (lives : List Live) (fins : List Finished) : List (String × AlertRow) :=
  let ps := pres lives fins
  ps.filterMap fun p => alertOf p (finalRow ps p)

def alertRows (lives : List Live) (fins : List Finished) : List AlertRow := (alertPairs lives fins).map (·.2)

/-- The worker of a claimed item: its host (the lease's holder), its instance (the run record's, else the item itself: the lease is the only identity then), its phase (the run record's, else `claimed`), its spend so far (the run record's,
else 0) and the seconds since the claim (`now` is a parameter; the claim time is the run record's, else the enqueue time). -/
def workerOf (now : Nat) (p : Pre) : Option WorkerRow :=
  match p.st with
  | .claimed h => some { host := h, «instance» := (p.run.map (·.«instance»)).getD p.id, item := p.id, phase := (p.run.map (·.phase)).getD "claimed",
                         spentPico := (p.run.map (·.spentPico)).getD 0, sinceSeconds := now - p.claimedAt }
  | _ => none

def workerRows (now : Nat) (lives : List Live) (fins : List Finished) : List WorkerRow := (pres lives fins).filterMap (workerOf now)

theorem workerOf_isSome (now : Nat) (p : Pre) : (workerOf now p).isSome = true ↔ ∃ h, p.st = .claimed h := by
  cases hs : p.st <;> simp [workerOf, hs]

theorem stateKind_claimed (st : PState) (met failed : Bool) : (stateKind st met failed).1 = .claimed ↔ ∃ h, st = .claimed h := by
  cases st <;> simp [stateKind] <;> (try split) <;> (try split) <;> simp

/-- The worker rows are one per claimed item: as many as the board's claimed rows. -/
theorem workerRows_length (now : Nat) (lives : List Live) (fins : List Finished) :
    (workerRows now lives fins).length = (queueRows lives fins).countP (fun r => decide (r.state = .claimed)) := by
  unfold workerRows queueRows
  generalize pres lives fins = ps
  have key : ∀ l : List Pre, (l.filterMap (workerOf now)).length = (l.map (finalRow ps)).countP (fun r => decide (r.state = .claimed)) := by
    intro l
    induction l with
    | nil => rfl
    | cons p t ih =>
      have h1 : (workerOf now p).isSome = true ↔ (finalRow ps p).state = .claimed := by
        rw [workerOf_isSome]; exact (stateKind_claimed _ _ _).symm
      by_cases hc : (finalRow ps p).state = .claimed
      · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (h1.2 hc)
        simp [hw, hc, ih]
      · have : workerOf now p = none := by
          cases hw : workerOf now p with
          | none => rfl
          | some w => exact absurd (h1.1 (by simp [hw])) hc
        simp [this, hc, ih]
  exact key ps

/-- Each worker row names a claimed item, held by the lease's holder. -/
theorem workerRows_claimed (now : Nat) (lives : List Live) (fins : List Finished) (w : WorkerRow) (h : w ∈ workerRows now lives fins) :
    ∃ p ∈ pres lives fins, ∃ hst, p.st = .claimed hst ∧ w.item = p.id ∧ w.host = hst := by
  unfold workerRows at h
  obtain ⟨p, hp, hw⟩ := List.mem_filterMap.1 h
  cases hs : p.st with
  | claimed hst =>
    simp [workerOf, hs] at hw
    subst hw
    exact ⟨p, hp, hst, hs, rfl, rfl⟩
  | _ => simp [workerOf, hs] at hw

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

def portfolioRows (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) : List ProjectRow :=
  let rows := queueRows lives fins
  let als := alertPairs lives fins
  (projects rows cs).map fun p =>
    { project := p, ready := (tallyOf rows p).ready, held := (tallyOf rows p).held, blocked := (tallyOf rows p).blocked,
      running := (tallyOf rows p).claimed, spentPico := spentOf cs p now fins, budgetPico := budgetPicoOf cs p,
      alerts := (als.filter (·.1 == p)).length }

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
def view (tenant : String) (now bucket : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) : View :=
  { tenant := tenant,
    queue := (queueRows lives fins).map QueueRow.toRow,
    portfolio := (portfolioRows now lives fins cs).map ProjectRow.toRow,
    workers := (workerRows now lives fins).map WorkerRow.toRow,
    alerts := (alertRows lives fins).map AlertRow.toRow,
    trend := (trendRows bucket now fins).map TrendPoint.toRow,
    digest := (digestRows (portfolioRows now lives fins cs)).map DigestLine.toRow }

/-- The view is a function of its inputs: the same inputs, the same view. `now` is a parameter. -/
theorem view_congr (t t' : String) (n n' b b' : Nat) (l l' : List Live) (f f' : List Finished) (c c' : List Charter.Charter)
    (h1 : t = t') (h2 : n = n') (h3 : b = b') (h4 : l = l') (h5 : f = f') (h6 : c = c') : view t n b l f c = view t' n' b' l' f' c' := by
  subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; rfl

/-- The board does not depend on the time: it is a function of the rows alone. -/
theorem view_queue_ignores_now (t : String) (n n' b b' : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) :
    (view t n b l f c).queue = (view t n' b' l f c).queue := rfl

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
    nodupKeys (view t n b l f c).queue := by
  simp only [view]
  rw [nodupKeys_map]
  exact queueRows_nodup l f

theorem projects_nodup (rows : List QueueRow) (cs : List Charter.Charter) : (projects rows cs).Nodup := uniq_nodup _

/-- Every project of a row or of a charter has its portfolio row, and no other project has. -/
theorem portfolioRows_projects (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) :
    (portfolioRows now lives fins cs).map (·.project) = projects (queueRows lives fins) cs := by
  simp [portfolioRows, Function.comp_def]

theorem view_portfolio_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) :
    nodupKeys (view t n b l f c).portfolio := by
  simp only [view]
  rw [nodupKeys_map]
  have : (portfolioRows n l f c).map (fun a => a.toRow.1) = (portfolioRows n l f c).map (·.project) := rfl
  rw [this, portfolioRows_projects]
  exact projects_nodup _ _

theorem view_digest_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter) :
    nodupKeys (view t n b l f c).digest := by
  simp only [view]
  rw [nodupKeys_map]
  have : (digestRows (portfolioRows n l f c)).map (fun a => a.toRow.1) = (portfolioRows n l f c).map (·.project) := by
    simp [digestRows, DigestLine.toRow, Function.comp_def]
  rw [this, portfolioRows_projects]
  exact projects_nodup _ _

theorem alertOf_subject (p : Pre) (r : QueueRow) (hr : r.id = p.id) (a : String × AlertRow) (h : alertOf p r = some a) : a.2.subject = p.id := by
  unfold alertOf at h
  cases hs : r.state <;> simp only [hs] at h
  all_goals first
    | (obtain ⟨k, _, e⟩ := Option.map_eq_some_iff.1 h; subst e; exact hr)
    | skip
  all_goals (obtain ⟨k, _, e⟩ := Option.map_eq_some_iff.1 h; subst e; exact hr)

/-- The alerts' subjects are distinct: at most one alert per item. -/
theorem alertRows_subjects (lives : List Live) (fins : List Finished) : ((alertRows lives fins).map (·.subject)).Nodup := by
  unfold alertRows alertPairs
  have hnd : ((pres lives fins).map (·.id)).Nodup := by
    simp only [pres, List.map_map, Function.comp_def, preFor_id, List.map_id']
    exact itemIds_nodup lives fins
  generalize pres lives fins = qs at hnd ⊢
  have key : ∀ l : List Pre, (l.map (·.id)).Nodup → ((l.filterMap fun p => alertOf p (finalRow qs p)).map (·.2.subject)).Nodup := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons p t ih =>
      intro hn
      simp only [List.map_cons, List.nodup_cons] at hn
      have ht := ih hn.2
      cases ha : alertOf p (finalRow qs p) with
      | none => simpa [List.filterMap_cons, ha] using ht
      | some a =>
        have hs : a.2.subject = p.id := alertOf_subject p _ rfl a ha
        simp only [List.filterMap_cons, ha, List.map_cons, List.nodup_cons, List.mem_map, hs]
        refine ⟨?_, ht⟩
        rintro ⟨x, hx, e⟩
        obtain ⟨q, hq, hqa⟩ := List.mem_filterMap.1 hx
        have hs' : x.2.subject = q.id := alertOf_subject q _ rfl x hqa
        exact hn.1 (List.mem_map.2 ⟨q, hq, by rw [← hs', e]⟩)
  simpa [List.map_map, Function.comp_def] using key qs hnd

theorem view_alerts_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter)
    (hk : ∀ a ∈ alertRows l f, NoSep a.kind) : nodupKeys (view t n b l f c).alerts := by
  simp only [view]
  rw [nodupKeys_map]
  exact nodup_key _ (·.subject) _ (alertRows_subjects l f) (fun a ha b hb e => (alert_key_injective a b (hk a ha) (hk b hb) e).2)

/-- The worker rows' keys are distinct when the (host, instance) pairs are: no two claimed items on one host are run by one instance. -/
theorem view_workers_nodupKeys (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter)
    (hid : ((workerRows n l f).map fun w => (w.host, w.«instance»)).Nodup) (hh : ∀ w ∈ workerRows n l f, NoSep w.host) :
    nodupKeys (view t n b l f c).workers := by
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
    nodupKeys (view t n b l f c).trend := by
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
    (hk : ∀ a ∈ alertRows l f, NoSep a.kind)
    (hid : ((workerRows n l f).map fun w => (w.host, w.«instance»)).Nodup) (hh : ∀ w ∈ workerRows n l f, NoSep w.host) :
    nodupKeys (view t n b l f c).queue ∧ nodupKeys (view t n b l f c).portfolio ∧ nodupKeys (view t n b l f c).workers ∧
    nodupKeys (view t n b l f c).alerts ∧ nodupKeys (view t n b l f c).trend ∧ nodupKeys (view t n b l f c).digest :=
  ⟨view_queue_nodupKeys t n b l f c, view_portfolio_nodupKeys t n b l f c, view_workers_nodupKeys t n b l f c hid hh,
   view_alerts_nodupKeys t n b l f c hk, view_trend_nodupKeys t n b l f c, view_digest_nodupKeys t n b l f c⟩

/-! ## The counts of a project row -/

/-- A project row's counts are exactly the counts of that project's board rows. -/
theorem projectRow_counts (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) (r : ProjectRow)
    (h : r ∈ portfolioRows now lives fins cs) :
    r.ready = ((queueRows lives fins).filter (fun q => q.project == r.project && q.state = .ready)).length ∧
    r.held = ((queueRows lives fins).filter (fun q => q.project == r.project && q.state = .held)).length ∧
    r.blocked = ((queueRows lives fins).filter (fun q => q.project == r.project && q.state = .blocked)).length ∧
    r.running = ((queueRows lives fins).filter (fun q => q.project == r.project && q.state = .claimed)).length ∧
    r.alerts = ((alertPairs lives fins).filter (·.1 == r.project)).length := by
  unfold portfolioRows at h
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
  simp [tallyOf, count, List.countP_eq_length_filter]

/-- The six counts add up to the number of the project's rows: ready, held, blocked, running, landed and cancelled partition them. -/
theorem portfolio_total (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) (r : ProjectRow)
    (h : r ∈ portfolioRows now lives fins cs) :
    r.ready + r.held + r.blocked + r.running + (tallyOf (queueRows lives fins) r.project).landed + (tallyOf (queueRows lives fins) r.project).cancelled
      = ((queueRows lives fins).filter (·.project == r.project)).length := by
  unfold portfolioRows at h
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 h
  have := tally_total (queueRows lives fins) p
  simp only
  omega

/-- The budget of a project's row is its charter's, and its spend is within the charter's period. -/
theorem portfolio_budget (now : Nat) (lives : List Live) (fins : List Finished) (cs : List Charter.Charter) (r : ProjectRow)
    (h : r ∈ portfolioRows now lives fins cs) : r.budgetPico = budgetPicoOf cs r.project ∧ r.spentPico = spentOf cs r.project now fins := by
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
    (hf : Faithful (view t n b l f c).queue (view t' n' b' l' f' c').queue) (k : String) :
    lookup (apply (delta View.queue (view t n b l f c) (view t' n' b' l' f' c')) (view t n b l f c).queue) k = lookup (view t' n' b' l' f' c').queue k :=
  view_delta_apply View.queue _ _ (view_queue_nodupKeys t' n' b' l' f' c') hf k

/-- Nothing changed, nothing sent (`FleetView.diff_self`), for a board whose rows can be rendered. -/
theorem queue_delta_self (t : String) (n b : Nat) (l : List Live) (f : List Finished) (c : List Charter.Charter)
    (hr : Renderable (view t n b l f c).queue) : delta View.queue (view t n b l f c) (view t n b l f c) = [] :=
  diff_self _ (view_queue_nodupKeys t n b l f c) hr

/-! ## Witnesses: a small pool, concrete -/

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
  [mkFin 10 "d" "p" (.landed "abc1234") 1000 (some 5) (some 7), mkFin 11 "z" "q" (.blocked "fuse") 1100 (some 9) none, mkFin 12 "k" "p" .cancelled 1200 none none]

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

/-- Non-vacuity of `queueRows_landed_sha` and `queueRows_ready_no_sha`: the landed row has a sha, a ready row has none. -/
example : (queueRows exLives exFins).any (fun r => r.state == .landed && r.landedSha == some "abc1234") = true := by decide +kernel
example : (queueRows exLives exFins).any (fun r => r.state == .ready && r.landedSha == none) = true := by decide +kernel
example : ∀ r ∈ queueRows exLives exFins, r.state = .landed → ∃ s, r.landedSha = some s := fun r h => queueRows_landed_sha _ _ r h
example : ∀ r ∈ queueRows exLives exFins, r.state = .blocked → r.blockKind.isSome = true := fun r h => (queueRows_blocked_kind _ _ r h).1
example : (queueRows exLives exFins).any (fun r => r.state == .blocked && r.blockKind == some "fuse") = true := by decide +kernel

/-- Non-vacuity of `fateOfEnding_none_iff`: a landed ending with no sha has no fate. -/
example : fateOfEnding .landed none none = none := by decide
example : fateOfEnding .done none none = some (.blocked "done") := by decide
example : fateOfEnding .landed (some "verified") (some "abc1234") = some (.landed "abc1234") := by decide

/-- The board's six states, over the example pool, by project. -/
example : tallyOf (queueRows exLives exFins) "p" = ⟨2, 1, 1, 1, 0, 1⟩ := by decide +kernel
example : tallyOf (queueRows exLives exFins) "q" = ⟨1, 0, 0, 0, 2, 0⟩ := by decide +kernel
/-- Non-vacuity of `tally_total`: 2+1+1+1+0+1 = 6 rows of `p`. -/
example : ((queueRows exLives exFins).filter (·.project == "p")).length = 6 := by decide +kernel

example : (portfolioRows 1250 exLives exFins exCharters).map (fun r => ((r.project, r.ready, r.held, r.blocked), (r.running, r.spentPico, r.budgetPico, r.alerts))) =
    [(("p", 2, 1, 0), (1, 0, some 100, 0)), (("q", 1, 0, 2), (0, 9, none, 3))] := by decide +kernel

/-- The alerts: each blocked row (kind = block kind, subject = item) and the stale lease. -/
example : (alertRows exLives exFins).map (fun a => (a.kind, a.subject, a.since)) =
    [("depFailed", "x", 100), ("staleLease", "s", 150), ("fuse", "z", 1100)] := by decide +kernel

/-- Non-vacuity of `workerRows_length`: one claimed item, one worker, 850 seconds since the claim at 400. -/
example : (workerRows 1250 exLives exFins).map (fun w => (w.host, w.«instance», w.item, w.phase, w.spentPico, w.sinceSeconds)) = [("h1", "i1", "w", "edit", 7, 850)] := by decide +kernel
example : (workerRows 1250 exLives exFins).length = 1 := by decide +kernel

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
example : (digestRows (portfolioRows 1250 exLives exFins exCharters)).map (·.line) =
    ["p ready=2 held=1 blocked=0 running=1 spent_pico=0 budget_pico=100 alerts=0", "q ready=1 held=0 blocked=2 running=0 spent_pico=9 budget_pico=none alerts=3"] := by decide +kernel

/-- The view's keys are distinct in every section (the hypotheses of `view_nodupKeys` hold here). -/
example : ∃ _ : (∀ a ∈ alertRows exLives exFins, NoSep a.kind), True := ⟨by decide +kernel, trivial⟩
example : nodupKeys (view "t" 1250 100 exLives exFins exCharters).queue ∧ nodupKeys (view "t" 1250 100 exLives exFins exCharters).portfolio ∧
    nodupKeys (view "t" 1250 100 exLives exFins exCharters).workers ∧ nodupKeys (view "t" 1250 100 exLives exFins exCharters).alerts ∧
    nodupKeys (view "t" 1250 100 exLives exFins exCharters).trend ∧ nodupKeys (view "t" 1250 100 exLives exFins exCharters).digest :=
  view_nodupKeys "t" 1250 100 exLives exFins exCharters (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The view is a function of its inputs, and the same inputs give the same sections. -/
example : (view "t" 1250 100 exLives exFins exCharters).queue = (view "u" 1250 100 exLives exFins exCharters).queue := rfl

/-- The delta between two successive views is `diff`: item `a` lands (its live row is gone, an outcome is there), and so `b`, which waited for it, is ready. Exactly those two rows change. -/
def exLives2 : List Live := exLives.drop 1
def exFins2 : List Finished := exFins ++ [mkFin 13 "a" "p" (.landed "def5678") 1240 (some 3) (some 2)]

example : (delta View.queue (view "t" 1250 100 exLives exFins exCharters) (view "t" 1250 100 exLives2 exFins2 exCharters)).map Change.key = ["b", "a"] := by decide +kernel
example : (delta View.queue (view "t" 1250 100 exLives exFins exCharters) (view "t" 1250 100 exLives exFins exCharters)) = [] :=
  queue_delta_self _ _ _ _ _ _ (by unfold Renderable; decide +kernel)
example : ∀ k, lookup (apply (delta View.queue (view "t" 1250 100 exLives exFins exCharters) (view "t" 1250 100 exLives exFins exCharters))
    (view "t" 1250 100 exLives exFins exCharters).queue) k = lookup (view "t" 1250 100 exLives exFins exCharters).queue k :=
  queue_delta_apply _ _ _ _ _ _ _ _ _ _ _ _ (faithful_self _)

/-! ### The readers, on the store's rows -/

def liveJ : Json := Json.mkObj [("msg_id", (1 : Nat)), ("gen", (0 : Nat)), ("visible", true), ("exhausted", false), ("host", Json.null),
  ("enq_at", (100 : Nat)), ("vt_at", (100 : Nat)), ("db_now", (200 : Nat)),
  ("body", Json.mkObj [("id", "a"), ("deps", Json.arr #[]), ("keys", Json.arr #[]), ("class", "impl"), ("needs", Json.arr #[]), ("retries", (2 : Nat)),
    ("priority", (3 : Nat)), ("project", "p"), ("intent", "first line\nsecond")])]

def finJ (word : String) : Json := Json.mkObj [("msg_id", (10 : Nat)), ("id", "d"), ("gen", (1 : Nat)), ("host", "h1"), ("at", (1000 : Nat)),
  ("body", Json.mkObj [("outcome", word), ("kind", "verified"), ("landedSha", "abc1234"), ("project", "p"), ("spentPico", (5 : Nat)), ("wallS", (7 : Nat))])]

example : (liveOf liveJ).toOption.map (fun l => (l.snap.body.id, l.project, firstLine l.intent)) = some ("a", "p", "first line") := by decide +kernel
example : (finishedOf (finJ "landed")).toOption.map (fun f => (f.id, f.fate, f.spentPico, f.wallS, f.project)) =
    some (some "d", .landed "abc1234", some 5, some 7, some "p") := by decide +kernel
example : (finishedOf (finJ "blocked")).toOption.map (·.fate) = some (.blocked "verified") := by decide +kernel
example : (finishedOf (finJ "finished")).toOption = none := by decide +kernel
/-- A landed outcome with no `landedSha` is refused, never shown as landed. -/
example : (finishedOf (Json.mkObj [("msg_id", (10 : Nat)), ("id", "d"), ("gen", (1 : Nat)), ("host", "h1"), ("at", (1000 : Nat)),
    ("body", Json.mkObj [("outcome", "landed")])])).toOption = none := by decide +kernel

end LungSpec.FleetProject
