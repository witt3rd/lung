import VbmDispatcher.Pool
import Lean.Data.Json
/-! # The pool's rows as `choose`'s queue: the JSON the store hands a host, read into `VbmDispatcher.Pool.Queue`

The store answers a host with two lists of JSON ROWS, one object per line (`Lung.PoolQueue.snapshot`, `Lung.PoolQueue.outcomes`), and `pool/pool-fold` reads them in Python; this is that reading, over typed
records and the spec's own `VbmDispatcher.Pool.Row.entry?`, so that the decision stays the spec's.
* A SNAPSHOT row is a live message: `msg_id`, `gen` (the delivery number), `visible`, `exhausted`, `host` (who held the last delivery, or null), `enq_at`, `vt_at` (visible from), `db_now` (the database's
  clock) and its `body` (the item). An OUTCOME row is a finished message: `msg_id`, `id` (the item's string id), `gen`, `host`, `at`, and a `body` saying how it ended.
* `Item.id` is a `Nat` and the store's item ids are strings, so a row's `msg_id` is its `Nat` id, and the table `Rows.names` (from BOTH lists) maps a chosen one back to the store's name. A dependency
  string is resolved through that table; one that names no known item resolves to no id, so it is never landed and its dependent never runs.
* The host's id and labels come from its profile, by the caller (`Labels`): the adapter invents neither. `project` is not read by `choose`: it is mapped to 0.
* A row that cannot be read is REFUSED BY NAME (`Problem`: the list, the row of it, the field and what was wanted): nothing is skipped, defaulted or guessed at, and one bad row refuses the whole reading
  (`queueOf` answers `Except String`). Of several finished rows of one id, the LAST says how it ended, as in `pool/pool-fold`; `Rows.ambiguous` names the ids two different names share, which
  resolve to no item.

The adapter is a map over the rows, not a class's conformance suite, so this module carries no `selfTest`: its suite is `Lung.PoolRowsCheck`, which asks `VbmDispatcher.Pool.choose` on the queue it
makes. It decides nothing, and nothing imports it yet. -/
namespace Lung.PoolRows
open Lean VbmDispatcher.Pool VbmWork

/-! ## Reading one field, by name
`private`: this module's own reader (an unqualified `open Lean` elsewhere finds no `text` here), and not `@[expose]`d, so it is not what the closure gate measures. -/

/-- One number: the JSON's own number, a whole value (`3` and `3.0` are the same), or the field is refused. -/
private def number (j : Json) (k : String) : Except String Nat :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.natAbs else .error s!"{k}: expected a whole number, read {n}"
  | .ok _ => .error s!"{k}: expected a number"

/-- One time of the database's clock, in whole seconds: the store writes seconds WITH a fraction (`1793981898.74249`), read here as the non-negative number it is and truncated to the second, as `pool/pool-fold` truncates it. A negative number, or no number, is refused. (The first run against the live pool found the adapter refusing every fractional time: its hand-made fixtures had whole ones.) -/
private def seconds (j : Json) (k : String) : Except String Nat :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.num n) => if n.mantissa ≥ 0 then .ok (n.mantissa.natAbs / 10 ^ n.exponent) else .error s!"{k}: a negative time, read {n}"
  | .ok _ => .error s!"{k}: expected a number"

/-- One string. -/
private def text (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{k}: expected a string"

/-- One string, or absent. A JSON `null` is the absence of the field (the store writes null for "nobody"), never an empty name. -/
private def text? (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error s!"{k}: expected a string or null"

/-- One boolean. -/
private def flag (j : Json) (k : String) : Except String Bool :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"{k}: expected true or false"

/-- One array of strings, in the order the row wrote it. -/
private def texts (j : Json) (k : String) : Except String (List String) :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.arr a) => a.toList.mapM fun e => match e with
      | .str s => .ok s
      | _ => .error s!"{k}: expected an array of strings"
  | .ok _ => .error s!"{k}: expected an array"

/-- One object (the row's `body`), as the object it is. -/
private def record (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.obj _) => .ok (j.getObjValD k)
  | .ok _ => .error s!"{k}: expected an object"

/-- A row that cannot be read, REFUSED BY NAME: which list, which row of it (counted from 1), and what was wrong with which field. -/
structure Problem where
  list  : String
  line  : Nat
  field : String
  why   : String
  deriving Repr, DecidableEq

/-- A refusal, in words. -/
def Problem.render (p : Problem) : String :=
  s!"{p.list} row {p.line}, {p.field}: {p.why}"

/-! ## The typed rows -/

/-- `body.class` in the work's own vocabulary (`VbmWork.ChangeClass.ofName`): a word that names no class names nothing, so nothing is defaulted. -/
def classOf (s : String) : Except String ChangeClass :=
  match ChangeClass.ofName s with
  | some c => .ok c
  | none => .error s!"{s} is not a change class (docs, impl, spec, tightening, loosening, trustedC, infra, scout)"

/-- The host's profile, by the caller: the `HostId` a row's host name has, and the labels this host has. The adapter invents neither. -/
structure Labels where
  /-- The `HostId` of a host name the rows write, when this host is that one. -/
  hostId : String → Option HostId
  /-- Every label this host has. -/
  all : List Label

/-- An item's body, the fields `choose` reads; every other field (the intent, the done-when, the file hints, the mock) is read by nobody here. -/
structure Body where
  id       : String
  deps     : List String
  keys     : List String
  cls      : ChangeClass
  needs    : List String
  retries  : Nat
  priority : Nat
  deriving Repr, DecidableEq

/-- An item's body. -/
def bodyOf (j : Json) : Except String Body := do
  return { id := ← text j "id", deps := ← texts j "deps", keys := ← texts j "keys", cls := ← classOf (← text j "class"),
           needs := ← texts j "needs", retries := ← number j "retries", priority := ← number j "priority" }

/-- A live message, as `pool/pool-fold` reads one snapshot line. Times are the database's clock in whole seconds. -/
structure Snap where
  msg       : Nat
  gen       : Nat
  visible   : Bool
  exhausted : Bool
  host      : Option String
  enq       : Nat
  vt        : Nat
  now       : Nat
  body      : Body
  deriving Repr, DecidableEq

/-- The ways a finished message ended: the five words `pool/pool-fold` names, and no other. -/
inductive Ending where
  | landed | blocked | done | needsClarification | cancelled
  deriving Repr, DecidableEq

/-- The word a finished message's `body.outcome` is: one of five, never a default. -/
def endingOf (s : String) : Except String Ending :=
  match s with
  | "landed" => .ok .landed
  | "blocked" => .ok .blocked
  | "done" => .ok .done
  | "needsClarification" => .ok .needsClarification
  | "cancelled" => .ok .cancelled
  | other => .error s!"{other} is not how a message ends (landed, blocked, done, needsClarification, cancelled)"

/-- A finished message. An inbox message carries no item id: it is `none`. -/
structure Out where
  msg    : Nat
  id     : Option String
  gen    : Nat
  host   : String
  tick   : Nat          -- the row's `at`
  ending : Ending
  deriving Repr, DecidableEq

/-- A live message row. -/
def snapOf (j : Json) : Except String Snap :=
  return { msg := ← number j "msg_id", gen := ← number j "gen", visible := ← flag j "visible", exhausted := ← flag j "exhausted",
           host := ← text? j "host", enq := ← seconds j "enq_at", vt := ← seconds j "vt_at", now := ← seconds j "db_now",
           body := ← bodyOf (← record j "body") }

/-- A finished message row. -/
def outOf (j : Json) : Except String Out := do
  let b ← record j "body"
  return { msg := ← number j "msg_id", id := ← text? j "id", gen := ← number j "gen", host := ← text j "host", tick := ← seconds j "at",
           ending := ← endingOf (← text b "outcome") }

/-- Every line of one JSON list, typed, or the FIRST row that cannot be read, refused by name (`Problem.render`: which list, which row, which field). -/
def readRows {α : Type} (listName : String) (parse : Json → Except String α) (lines : List String) : Except String (List α) :=
  let rec go (n : Nat) : List String → Except String (List α)
    | [] => .ok []
    | line :: rest => match Json.parse line with
      | .error e => .error (Problem.render ⟨listName, n, "the row", s!"not one JSON object: {e}"⟩)
      | .ok j => match parse j with
        | .error e => .error (Problem.render ⟨listName, n, "a field", e⟩)
        | .ok a => (go (n + 1) rest).map (a :: ·)
  go 1 lines

/-! ## From rows to the queue: `Row.entry?` decides -/

/-- The `Nat` a dependency string resolves to: through the table of ids, or nowhere (a dependency that names no known item is never landed). -/
def resolve (names : List (Nat × String)) (dep : String) : Option ItemId :=
  (names.find? fun (_, s) => s == dep).map (·.1)

/-- The item a live row carries: the row's `msg_id` as its id, `project` 0 (`choose` never reads it), and its class, priority, keys, needs and retries as the body says. A dependency is the `Nat` of the
`msg_id` whose row says that name, and no id at all when no row does. -/
def itemOf (r : Snap) (names : List (Nat × String)) : VbmDispatcher.Pool.Item :=
  { id := r.msg, project := 0, cls := r.body.cls, priority := r.body.priority, enqueuedAt := r.enq,
    keys := r.body.keys, deps := r.body.deps.filterMap (fun dep => resolve names dep), needs := r.body.needs, retries := r.body.retries }

/-- The live row as the snapshot shows it, by the spec's own `Row.entry?` with the row's `gen`, `vt_at` as `vt` and `db_now` as `now` (whole seconds): a visible row that is exhausted is `.blocked .lost`;
visible and not exhausted is `.pending`; a row held under a live lease (NOT visible: its `vt_at` is ahead of the database's clock) is `.claimed`; a delayed row with no holder is not offered. The row's
`visible` column is the store's own answer to the same comparison, and a `vt_at`/`db_now` pair that would say something else is a row that disagrees with itself: it is REFUSED, never resolved by preferring
one over the other. `lostOn` is the previous holder of a visible row whose `gen > 0`: the host that lost it, by the `HostId` the caller's profile gives its name. -/
def snapEntry (lb : Labels) (r : Snap) (names : List (Nat × String)) : Except String (Option Entry) :=
  if r.visible != decide (r.vt ≤ r.now) then
    .error s!"a snapshot row says visible: {r.visible}, while vt_at {r.vt} against db_now {r.now} says otherwise"
  else .ok (Row.entry? (itemOf r names) ⟨r.gen, r.vt, r.host.bind lb.hostId, r.body.retries⟩ r.now)

/-- The live rows as the queue's entries, or the first row that disagrees with itself, refused (see `snapEntry`). -/
def entriesOf (lb : Labels) (snaps : List Snap) (names : List (Nat × String)) : Except String (List (Nat × Option Entry)) :=
  snaps.mapM fun r => (snapEntry lb r names).map fun e => (r.msg, e)

/-- How a finished message leaves the item: `landed` is `.landed` (no gate passed: a dependency met); `cancelled` is `.cancelled`.
`blocked` is `.blocked .lost`: of `BlockKind`'s words, the store's one for a blocked outcome is the one the same reading gives an exhausted row (`.blocked .lost`, `pool/pool-fold`'s `kind: lost`), because
the store keeps no `BlockKind` and a finished item's state decides only whether its dependents run.
`needsClarification` is `.needsClarification`; so is `done`, which means finished and NOT landed: a dependency is met only by `landed`, so a `done` id must not be `.landed`. -/
def stateOf : Ending → State
  | .landed => .landed ⟨[]⟩
  | .blocked => .blocked .lost
  | .done => .needsClarification
  | .needsClarification => .needsClarification
  | .cancelled => .cancelled

/-- A finished message as an entry: the reason a dependency is met or not. Its item is the one a live row of its message carried when the reading has one, else the least a finishing row says (its id,
and its `at` as the enqueue time). -/
def heldFor (names : List (Nat × String)) (snaps : List (Nat × Snap)) (o : Out) : Entry :=
  let it := match snaps.find? (fun (n, _) => n == o.msg) with
    | some (_, r) => itemOf r names
    | none => { id := o.msg, project := 0, cls := .impl, priority := 0, enqueuedAt := o.tick, keys := [], deps := [], needs := [], retries := 0 }
  { item := it, state := stateOf o.ending, left := 0 }

/-- The table both lists make: every `msg_id` with the string id its row says. -/
def nameTable (snaps : List Snap) (outs : List Out) : List (Nat × String) :=
  (snaps.map fun r => (r.msg, r.body.id)) ++ outs.flatMap fun o => o.id.toList.map fun s => (o.msg, s)

/-- The reading of `pool/pool-fold`'s two lists: the queue `choose` reads, the table back to the store's names, the rows as typed, and the names two message ids both carry. -/
structure Rows where
  queue : Queue
  names : List (Nat × String)
  live  : List (Nat × Snap)
  out   : List Out
  ambiguous : List String

/-- The names two DIFFERENT message ids both say. -/
def ambiguousOf (pairs : List (Nat × String)) : List String :=
  (pairs.zipIdx.filterMap fun ((a, s), i) => (pairs.drop (i + 1)).findSome? fun (b, t) =>
    if a == b || s != t then none else some (a, s)).map (·.2) |>.eraseDups

/-- The queue `choose` reads over the two lists: one entry per live message, as `Row.entry?` shows it, and one per item that FINISHED and has no live row (a finished message still in the live queue is
the entry its lease shows; its own entry would make the id two). A dependency string is resolved through the table, and a name no row says is no id. A row that cannot be read refuses the whole reading, by
name. Of several finished rows of one id, the LAST says how it ended, as in `pool/pool-fold`. -/
def queueOf (lb : Labels) (data outcome : List String) : Except String Rows := do
  let snaps ← readRows "snapshot" snapOf data
  let outs ← readRows "outcome" outOf outcome
  let names := nameTable snaps outs
  let live := snaps.map fun r => (r.msg, r)
  let entries := (← entriesOf lb snaps names).filterMap fun (n, e) => e.map fun e' => (n, e')
  let finished := outs.zipIdx.filterMap fun (o, i) =>
    if outs.drop (i + 1) |>.any (fun o' => o'.id.isSome && o'.id == o.id) then none
    else if live.any (fun (n, _) => n == o.msg) then none else some (o.msg, heldFor names live o)
  return { queue := ⟨entries.map (·.2) ++ finished.map (·.2)⟩, names := names.eraseDups, live, out := outs
           ambiguous := ambiguousOf (outs.filterMap fun o => o.id.map fun s => (o.msg, s)) }

/-- The store's string id of a chosen `Nat` id. -/
def Rows.nameOf (r : Rows) (id : ItemId) : Option String := (r.names.find? (·.1 == id)).map (·.2)

end Lung.PoolRows
