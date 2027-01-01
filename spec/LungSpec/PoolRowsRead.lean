import VbmDispatcher.Pool
import LeanJson.Compat
/-! # Reading the pool's rows into the spec's types: the decoding and the choosing, as proved functions

The store answers a host with two lists of JSON ROWS, one object per line (`Lung.PoolQueue.snapshot`, `Lung.PoolQueue.outcomes`). `impl/Lung/PoolRows.lean` used to read them itself; every decision it
made lives here, over typed records and the spec's own `VbmDispatcher.Pool.Row.entry?`, and the impl only re-exports it (`Lung.PoolRowsCheck` is the differential suite: every fixture, mutant and refusal
it ran against the old adapter runs against this).
* A SNAPSHOT row is a live message (`msg_id`, `gen`, `visible`, `exhausted`, `host`, `enq_at`, `vt_at`, `db_now`, `body`); an OUTCOME row is a finished one (`msg_id`, `id`, `gen`, `host`, `at`, `body`).
* A row that cannot be read is REFUSED BY NAME (`Problem`: the list, the row of it, the field and why): nothing is skipped, defaulted or guessed at, and one bad row refuses the whole reading.
* Of several finished rows of one id, the LAST says how it ended, as in `pool/pool-fold`.

What is proved: a field is read exactly as the store writes it (`number_of`, `seconds_of`, `text_of`, `flag_of`), a whole number is the only number (`number_fractional`), a word outside the six endings is
refused and each of the six is read (`endingOf_ok_iff`), a row whose every field reads is read, and as the record of those fields (`snapOf_of_fields`, `snapOf_msg`, `snapOf_gen`, `outOf_of_fields`), an item keeps its row's id and keys (`itemOf_id_keys`), a reading keeps every row (`readRowsFrom_length`), is total on rows that are well formed (`readRowsFrom_total`), and refuses with the list it read and a row
that exists (`readRowsFrom_error`); a table of names holds every live row's name (`nameTable_snap`); a snapshot row that disagrees with itself about being visible is refused and no other (`snapEntry_error_iff`); only `landed` is a landed state (`stateOf_landed_iff`); a
dependency resolves to a row that says that name, or to no id (`resolve_mem`, `resolve_none`).
What is **not** proved: that the handler passes the store's lines in the order it read them; that `Json.parse` reads the line as the store meant it. -/
namespace LungSpec.PoolRowsRead
open LeanJson.Compat VbmDispatcher.Pool VbmWork

/-! ## Reading one field, by name -/

/-- One number: the JSON's own number, a whole value (`3` and `3.0` are the same), or the field is refused. -/
def number (j : Json) (k : String) : Except String Nat :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.num n) => if n.exponent == 0 && n.mantissa ≥ 0 then .ok n.mantissa.natAbs else .error s!"{k}: expected a whole number, read {n}"
  | .ok _ => .error s!"{k}: expected a number"

/-- One time of the database's clock, in whole seconds: the store writes seconds WITH a fraction (`1793981898.74249`), read here as the non-negative number it is and truncated to the second, as `pool/pool-fold` truncates it. A negative number, or no number, is refused. (The first run against the live pool found the adapter refusing every fractional time: its hand-made fixtures had whole ones.) -/
def seconds (j : Json) (k : String) : Except String Nat :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.num n) => if n.mantissa ≥ 0 then .ok (n.mantissa.natAbs / 10 ^ n.exponent) else .error s!"{k}: a negative time, read {n}"
  | .ok _ => .error s!"{k}: expected a number"

/-- One string. -/
def text (j : Json) (k : String) : Except String String :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.str s) => .ok s
  | .ok _ => .error s!"{k}: expected a string"

/-- One string, or absent. A JSON `null` is the absence of the field (the store writes null for "nobody"), never an empty name. -/
def text? (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .error _ | .ok .null => .ok none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error s!"{k}: expected a string or null"

/-- One boolean. -/
def flag (j : Json) (k : String) : Except String Bool :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.bool b) => .ok b
  | .ok _ => .error s!"{k}: expected true or false"

/-- One array of strings, in the order the row wrote it. -/
def texts (j : Json) (k : String) : Except String (List String) :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.arr a) => a.toList.mapM fun e => match e with
      | .str s => .ok s
      | _ => .error s!"{k}: expected an array of strings"
  | .ok _ => .error s!"{k}: expected an array"

/-- One object (the row's `body`), as the object it is. -/
def record (j : Json) (k : String) : Except String Json :=
  match j.getObjVal? k with
  | .error e => .error s!"{k}: {e}"
  | .ok (.obj _) => .ok (j.getObjValD k)
  | .ok _ => .error s!"{k}: expected an object"

theorem number_of {j : Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (Json.num (JsonNumber.fromNat n))) : number j k = .ok n := by
  simp [number, h, JsonNumber.fromNat]

theorem number_fractional {j : Json} {k : String} {m : Int} {e : Nat} (h : j.getObjVal? k = .ok (Json.num ⟨m, e⟩)) (he : e ≠ 0) :
    ∃ msg, number j k = .error msg := by
  have h0 : (e == 0) = false := by simpa using he
  exact ⟨s!"{k}: expected a whole number, read {(⟨m, e⟩ : JsonNumber)}", by simp [number, h, h0]⟩

theorem seconds_of {j : Json} {k : String} {n : Nat} (h : j.getObjVal? k = .ok (Json.num (JsonNumber.fromNat n))) : seconds j k = .ok n := by
  simp [seconds, h, JsonNumber.fromNat]

theorem text_of {j : Json} {k s : String} (h : j.getObjVal? k = .ok (Json.str s)) : text j k = .ok s := by
  simp [text, h]

theorem flag_of {j : Json} {k : String} {b : Bool} (h : j.getObjVal? k = .ok (Json.bool b)) : flag j k = .ok b := by
  simp [flag, h]

theorem text?_null {j : Json} {k : String} (h : j.getObjVal? k = .ok Json.null) : text? j k = .ok none := by
  simp [text?, h]

theorem text?_of {j : Json} {k s : String} (h : j.getObjVal? k = .ok (Json.str s)) : text? j k = .ok (some s) := by
  simp [text?, h]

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

/-- The host's profile, by the caller: the `HostId` a row's host name has, and the labels this host has. The reading invents neither. -/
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
  excluded : Option (List String) := some []
  deriving Repr, DecidableEq

/-- Story 2.2.5, 8274/8276: enforce report separation before spending.
A malformed exclusion makes this report ineligible, not its neighbors.
Do not reinterpret retry hints on code assignments as permanent bans. -/
def exclusions (j : Json) : Option (List String) := do
  if (j.getObjVal? "task_kind").toOption != some (.str "report") || !(j.getObjVal? "excluded_hosts").isOk then
    return []
  let hosts ← (texts j "excluded_hosts").toOption
  guard (hosts.all fun h => !h.trimAscii.isEmpty)
  return hosts

/-- An item's body. -/
def bodyOf (j : Json) : Except String Body := do
  return { id := ← text j "id", deps := ← texts j "deps", keys := ← texts j "keys", cls := ← classOf (← text j "class"),
           needs := ← texts j "needs", retries := ← number j "retries", priority := ← number j "priority",
           excluded := exclusions j }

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

/-- The existing code outcomes plus a report-only completion. -/
inductive Ending where
  | landed | blocked | done | needsClarification | cancelled | finding
  deriving Repr, DecidableEq

/-- The word a finished message's `body.outcome` is: one of six, never a default. -/
def endingOf (s : String) : Except String Ending :=
  match s with
  | "landed" => .ok .landed
  | "blocked" => .ok .blocked
  | "done" => .ok .done
  | "needsClarification" => .ok .needsClarification
  | "cancelled" => .ok .cancelled
  | "finding" => .ok .finding
  | other => .error s!"{other} is not how a message ends (landed, blocked, done, needsClarification, cancelled, finding)"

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

theorem endingOf_ok_iff (s : String) (e : Ending) : endingOf s = .ok e ↔
    (s = "landed" ∧ e = .landed) ∨ (s = "blocked" ∧ e = .blocked) ∨ (s = "done" ∧ e = .done) ∨
    (s = "needsClarification" ∧ e = .needsClarification) ∨ (s = "cancelled" ∧ e = .cancelled) ∨
    (s = "finding" ∧ e = .finding) := by
  unfold endingOf
  split <;> simp_all [eq_comm]

theorem endingOf_refuses (s : String) (h : s ≠ "landed" ∧ s ≠ "blocked" ∧ s ≠ "done" ∧ s ≠ "needsClarification" ∧ s ≠ "cancelled" ∧ s ≠ "finding") :
    ∃ why, endingOf s = .error why := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold endingOf
  split <;> simp_all

theorem classOf_refuses (s : String) (h : ChangeClass.ofName s = none) : ∃ why, classOf s = .error why := by
  simp [classOf, h]

/-- A snapshot row whose every field reads, reads as the record of those fields: the id, the delivery number and the body's keys are the row's own. -/
theorem snapOf_of_fields {j bj : Json} {m g enq vt now : Nat} {v x : Bool} {h : Option String} {b : Body}
    (hm : number j "msg_id" = .ok m) (hg : number j "gen" = .ok g) (hv : flag j "visible" = .ok v) (hx : flag j "exhausted" = .ok x)
    (hh : text? j "host" = .ok h) (he : seconds j "enq_at" = .ok enq) (ht : seconds j "vt_at" = .ok vt) (hn : seconds j "db_now" = .ok now)
    (hr : record j "body" = .ok bj) (hb : bodyOf bj = .ok b) :
    snapOf j = .ok { msg := m, gen := g, visible := v, exhausted := x, host := h, enq := enq, vt := vt, now := now, body := b } := by
  simp [snapOf, hm, hg, hv, hx, hh, he, ht, hn, hr, hb, bind, Except.bind, pure, Except.pure]

theorem snapOf_msg {j : Json} {s : Snap} (h : snapOf j = .ok s) : number j "msg_id" = .ok s.msg := by
  simp only [snapOf, bind, Except.bind, pure, Except.pure] at h
  split at h <;> try simp at h
  rename_i m hm
  repeat' (split at h <;> try simp at h)
  all_goals (subst h; exact hm)

theorem snapOf_gen {j : Json} {s : Snap} (h : snapOf j = .ok s) : number j "gen" = .ok s.gen := by
  simp only [snapOf, bind, Except.bind, pure, Except.pure] at h
  split at h <;> try simp at h
  rename_i m hm
  split at h <;> try simp at h
  rename_i g hg
  repeat' (split at h <;> try simp at h)
  all_goals (subst h; exact hg)

/-- An outcome row whose every field reads, reads as the record of those fields. -/
theorem outOf_of_fields {j bj : Json} {m g t : Nat} {i : Option String} {h w : String} {e : Ending}
    (hr : record j "body" = .ok bj) (hm : number j "msg_id" = .ok m) (hi : text? j "id" = .ok i) (hg : number j "gen" = .ok g)
    (hh : text j "host" = .ok h) (ht : seconds j "at" = .ok t) (hw : text bj "outcome" = .ok w) (he : endingOf w = .ok e) :
    outOf j = .ok { msg := m, id := i, gen := g, host := h, tick := t, ending := e } := by
  simp [outOf, hr, hm, hi, hg, hh, ht, hw, he, bind, Except.bind, pure, Except.pure]

/-- Every line of one JSON list, typed, from row `n`, or the FIRST row that cannot be read, refused by name. -/
def readRowsFrom {α : Type} (listName : String) (parse : Json → Except String α) : Nat → List String → Except Problem (List α)
  | _, [] => .ok []
  | n, line :: rest => match Json.parse line with
    | .error e => .error ⟨listName, n, "the row", s!"not one JSON object: {e}"⟩
    | .ok j => match parse j with
      | .error e => .error ⟨listName, n, "a field", e⟩
      | .ok a => (readRowsFrom listName parse (n + 1) rest).map (a :: ·)

/-- Every line of one JSON list, typed, or the FIRST row that cannot be read, refused by name (`Problem.render`: which list, which row, which field). -/
def readRows {α : Type} (listName : String) (parse : Json → Except String α) (lines : List String) : Except String (List α) :=
  (readRowsFrom listName parse 1 lines).mapError Problem.render

/-- A reading keeps every row: nothing is skipped. -/
theorem readRowsFrom_length {α : Type} (l : String) (p : Json → Except String α) :
    ∀ (ls : List String) (n : Nat) (as : List α), readRowsFrom l p n ls = .ok as → as.length = ls.length
  | [], n, as, h => by simp [readRowsFrom] at h; subst h; rfl
  | line :: rest, n, as, h => by
    simp only [readRowsFrom] at h
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i a _
        cases hr : readRowsFrom l p (n + 1) rest with
        | error e => simp [hr, Except.map] at h
        | ok r =>
          simp [hr, Except.map] at h
          subst h
          simp [readRowsFrom_length l p rest (n + 1) r hr]

/-- A reading is total on rows that are well formed: every line parses and every parsed row reads. -/
theorem readRowsFrom_total {α : Type} (l : String) (p : Json → Except String α) :
    ∀ (ls : List String) (n : Nat), (∀ line ∈ ls, ∃ j a, Json.parse line = .ok j ∧ p j = .ok a) → ∃ as, readRowsFrom l p n ls = .ok as
  | [], n, _ => ⟨[], rfl⟩
  | line :: rest, n, h => by
    obtain ⟨j, a, hj, ha⟩ := h line (by simp)
    obtain ⟨as, has⟩ := readRowsFrom_total l p rest (n + 1) (fun x hx => h x (by simp [hx]))
    exact ⟨a :: as, by simp [readRowsFrom, hj, ha, has]; rfl⟩

/-- A refusal names the list it read and a row of it that exists. -/
theorem readRowsFrom_error {α : Type} (l : String) (p : Json → Except String α) :
    ∀ (ls : List String) (n : Nat) (pr : Problem), readRowsFrom l p n ls = .error pr → pr.list = l ∧ n ≤ pr.line ∧ pr.line < n + ls.length
  | [], n, pr, h => by simp [readRowsFrom] at h
  | line :: rest, n, pr, h => by
    simp only [readRowsFrom] at h
    split at h
    · simp at h; subst h; simp
    · split at h
      · simp at h; subst h; simp
      · cases hr : readRowsFrom l p (n + 1) rest with
        | error e =>
          simp [hr, Except.map] at h; subst h
          have := readRowsFrom_error l p rest (n + 1) e hr
          simp only [List.length_cons]
          exact ⟨this.1, by omega, by omega⟩
        | ok r => simp [hr, Except.map] at h

/-! ## From rows to the queue: `Row.entry?` decides -/

/-- The `Nat` a dependency string resolves to: through the table of ids, or nowhere (a dependency that names no known item is never landed). -/
def resolve (names : List (Nat × String)) (dep : String) : Option ItemId :=
  (names.find? fun (_, s) => s == dep).map (·.1)

theorem resolve_mem (names : List (Nat × String)) (dep : String) (i : ItemId) (h : resolve names dep = some i) : (i, dep) ∈ names := by
  unfold resolve at h
  cases hf : names.find? (fun (_, s) => s == dep) with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    obtain ⟨a, s⟩ := p
    simp at hp h; subst hp; subst h; exact hm

theorem resolve_none (names : List (Nat × String)) (dep : String) (h : ∀ p ∈ names, p.2 ≠ dep) : resolve names dep = none := by
  unfold resolve
  have : names.find? (fun (_, s) => s == dep) = none := by
    rw [List.find?_eq_none]
    intro p hp; have := h p hp; simpa using this
  simp [this]

/-- The item a live row carries: the row's `msg_id` as its id, `project` 0 (`choose` never reads it), and its class, priority, keys, needs and retries as the body says. A dependency is the `Nat` of the
`msg_id` whose row says that name, and no id at all when no row does. -/
def itemOf (r : Snap) (names : List (Nat × String)) : VbmDispatcher.Pool.Item :=
  { id := r.msg, project := 0, cls := r.body.cls, priority := r.body.priority, enqueuedAt := r.enq,
    keys := r.body.keys, deps := r.body.deps.filterMap (fun dep => resolve names dep), needs := r.body.needs, retries := r.body.retries }

/-- The item keeps the row's id and keys. -/
theorem itemOf_id_keys (r : Snap) (names : List (Nat × String)) : (itemOf r names).id = r.msg ∧ (itemOf r names).keys = r.body.keys := ⟨rfl, rfl⟩

/-- The live row as the snapshot shows it, by the spec's own `Row.entry?` with the row's `gen`, `vt_at` as `vt` and `db_now` as `now` (whole seconds): a visible row that is exhausted is `.blocked .lost`;
visible and not exhausted is `.pending`; a row held under a live lease (NOT visible: its `vt_at` is ahead of the database's clock) is `.claimed`; a delayed row with no holder is not offered. The row's
`visible` column is the store's own answer to the same comparison, and a `vt_at`/`db_now` pair that would say something else is a row that disagrees with itself: it is REFUSED, never resolved by preferring
one over the other. `lostOn` is the previous holder of a visible row whose `gen > 0`: the host that lost it, by the `HostId` the caller's profile gives its name. -/
def snapEntry (lb : Labels) (r : Snap) (names : List (Nat × String)) : Except String (Option Entry) :=
  if r.visible != decide (r.vt ≤ r.now) then
    .error s!"a snapshot row says visible: {r.visible}, while vt_at {r.vt} against db_now {r.now} says otherwise"
  else .ok (Row.entry? (itemOf r names) ⟨r.gen, r.vt, r.host.bind lb.hostId, r.body.retries⟩ r.now)

/-- A row is refused exactly when its `visible` column disagrees with its own clocks. -/
theorem snapEntry_error_iff (lb : Labels) (r : Snap) (names : List (Nat × String)) :
    (∃ why, snapEntry lb r names = .error why) ↔ r.visible ≠ decide (r.vt ≤ r.now) := by
  unfold snapEntry
  by_cases h : r.visible = decide (r.vt ≤ r.now) <;> simp [h]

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
  | .done | .finding => .needsClarification
  | .needsClarification => .needsClarification
  | .cancelled => .cancelled

/-- Only `landed` is a landed state. -/
theorem stateOf_landed_iff (e : Ending) : (∃ g, stateOf e = .landed g) ↔ e = .landed := by
  cases e <;> simp [stateOf]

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

/-- Every live row's name is in the table. -/
theorem nameTable_snap (snaps : List Snap) (outs : List Out) (r : Snap) (h : r ∈ snaps) : (r.msg, r.body.id) ∈ nameTable snaps outs := by
  simp only [nameTable, List.mem_append, List.mem_map]
  exact Or.inl ⟨r, h, rfl⟩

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

/-- Project only after resolving dependencies. Held entries and terminal
facts must remain visible even if this host cannot take the assignment. -/
def Rows.forHost (r : Rows) (host : String) : Rows :=
  let denied := r.live.filterMap fun (msg,s) =>
    if s.body.excluded.any (fun xs => !xs.contains host) then none else some msg
  {r with queue := ⟨r.queue.entries.filter fun e => e.state != .pending || !denied.contains e.item.id⟩}

theorem pending_iff (r : Rows) (h : String) (e : Entry) (hp : e.state = .pending) :
    e ∈ (r.forHost h).queue.entries ↔ e ∈ r.queue.entries ∧
      ∀ s, (e.item.id,s) ∈ r.live → s.body.excluded.any (fun xs => !xs.contains h) = true := by
  simp [Rows.forHost, hp, List.mem_filterMap]
  grind

theorem nonpending_iff (r : Rows) (h : String) (e : Entry) (hp : e.state ≠ .pending) :
    e ∈ (r.forHost h).queue.entries ↔ e ∈ r.queue.entries := by
  simp [Rows.forHost, hp]

private def independent := r#"{"msg_id":1,"gen":0,"visible":true,"exhausted":false,"host":null,"enq_at":1,"vt_at":1,"db_now":2,"body":{"id":"review","class":"impl","task_kind":"report","deps":[],"needs":[],"keys":[],"priority":1,"retries":0,"excluded_hosts":["source"]}}"#
#guard ((queueOf ⟨fun _ => none,[]⟩ [independent] []).toOption).any fun r =>
  (r.forHost "source").queue.entries.isEmpty && (r.forHost "other").queue.stateOf 1 == some .pending
#guard (exclusions (Json.mkObj [("task_kind","report"),("excluded_hosts",.null)])).isNone
#guard exclusions (Json.mkObj [("excluded_hosts",.arr #["source"])]) == some []
example : (stateOf .finding) ≠ .pending := by decide

/-- The store's string id of a chosen `Nat` id. -/
def Rows.nameOf (r : Rows) (id : ItemId) : Option String := (r.names.find? (·.1 == id)).map (·.2)

/-! ## Non-vacuity: rows that read -/

/-- A whole number reads. -/
example : number (Json.mkObj [("gen", (3 : Nat))]) "gen" = .ok 3 := by rfl
/-- A fractional time truncates to the second. -/
example : seconds (Json.mkObj [("at", Json.num ⟨17938, 1⟩)]) "at" = .ok 1793 := by rfl
/-- A fractional count is refused. -/
example : (number (Json.mkObj [("gen", Json.num ⟨17938, 1⟩)]) "gen").toOption = none := by rfl
/-- A null host is nobody. -/
example : text? (Json.mkObj [("host", Json.null)]) "host" = .ok none := by rfl
/-- A finding is terminal but cannot satisfy a code dependency. -/
example : endingOf "finding" = .ok .finding ∧ (stateOf .finding).terminal = true ∧
    (∀ g, stateOf .finding ≠ .landed g) := by simp [endingOf, stateOf, State.terminal]
example : endingOf "done" = .ok .done := by rfl
example : (endingOf "finished").toOption = none := by rfl
/-- A dependency resolves through the table, and a name no row says resolves to nothing. -/
example : resolve [(10, "eta"), (11, "zeta")] "eta" = some 10 := by decide
example : resolve [(10, "eta")] "x" = none := by decide

end LungSpec.PoolRowsRead
