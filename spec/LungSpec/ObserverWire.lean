import Lean.Data.Json
import LungSpec.Observer
/-! # The observer's queue view on the wire: field lists, and the JSON objects they spell

Slice 1b of decision 0023 (`docs/decisions/0023-observer.md`): the nine `QueueRow` fields plus the derived `state`, and the three `counts` over a row set, spelled as
**field lists** — `List (String × Json)` sorted by key, the same values `LungSpec.Codec` builds and hands to `Json.mkObj`. The wire shape is decided by these lists; every
theorem below is about a field list (its keys, its length, one field's value, the sum of the counts), and the `Json` objects are `Json.mkObj` of a list and nothing else, so
no theorem here looks inside a `Json` object. Pure data only, so nothing in `impl/` imports this module yet.

What is proved: the row's keys are the fixed sorted list `rowKeys` (`rowFields_keys`) with no key twice (`rowFields_nodup`), the `state` key holds `QueueState.name (state r)`
and nothing else (`rowFields_state`), a row has ten fields (`rowFields_length`), the counts' keys are finished/queued/running in sorted order (`countsFields_keys`), the counts'
values **sum to the number of rows** (`countsFields_sum`, from `Observer.counts_sum`), and the queue object carries the keys counts and rows (`queueFields_keys`). -/
open Lean

namespace LungSpec.Observer

/-- The keys of a row, sorted: the nine `QueueRow` fields in their wire names, plus the derived `state`. -/
def rowKeys : List String :=
  ["enq_at", "exhausted", "gen", "host", "id", "msg_id", "outcome", "state", "visible", "vt_at"]

/-- The `host` field: the holder's name, or `null` when nobody holds the delivery. -/
def hostField (r : QueueRow) : Json := match r.host with | some h => .str h | none => .null

/-- The `outcome` field: the terminal record's body, or `null` while the row is live. -/
def outcomeField (r : QueueRow) : Json := match r.outcome with | some o => .str o | none => .null

/-- **A row as a field list**, sorted by key: its nine fields plus `state`, the one classification a view prints. -/
def rowFields (r : QueueRow) : List (String × Json) :=
  [("enq_at", .num r.enqAt),
   ("exhausted", .bool r.exhausted),
   ("gen", .num r.gen),
   ("host", hostField r),
   ("id", .str r.id),
   ("msg_id", .num r.msgId),
   ("outcome", outcomeField r),
   ("state", .str (QueueState.name (state r))),
   ("visible", .bool r.visible),
   ("vt_at", .num r.vtAt)]

/-- **The counts as a field list**, sorted by key: finished, queued, running, from `counts`. -/
def countsFields (rows : List QueueRow) : List (String × Json) :=
  let c := counts rows
  [("finished", .num c.2.2), ("queued", .num c.1), ("running", .num c.2.1)]

/-- The number a field holds (0 on a field that is not a number: the lists here always are). -/
def numOf (j : Json) : Nat := match j with | .num n => n.mantissa.toNat | _ => 0

/-- The counts' three values in the order `countsFields` spells them: finished, queued, running. -/
def countsValues (rows : List QueueRow) : List Nat :=
  let c := counts rows
  [c.2.2, c.1, c.2.1]

/-- A row on the wire: one JSON object of its field list. -/
def rowJson (r : QueueRow) : Json := Json.mkObj (rowFields r)

/-- The counts on the wire: one JSON object of their field list. -/
def countsJson (rows : List QueueRow) : Json := Json.mkObj (countsFields rows)

/-- **The queue view on the wire**: the two keys counts and rows, the rows each spelled by `rowFields`. -/
def queueFields (rows : List QueueRow) : List (String × Json) :=
  [("counts", countsJson rows), ("rows", .arr ((rows.map rowJson).toArray))]

/-- The whole view on the wire: one JSON object of `queueFields`. -/
def queueJson (rows : List QueueRow) : Json := Json.mkObj (queueFields rows)

/-! ## The field lists -/

/-- The row's keys are the fixed sorted list `rowKeys`, in that order: the wire shape is a constant. -/
theorem rowFields_keys (r : QueueRow) : (rowFields r).map Prod.fst = rowKeys := rfl

/-- The row's keys, sorted by key: no two neighbours are out of order. -/
theorem rowKeys_sorted : rowKeys.Pairwise (· < ·) := by decide

/-- No key appears twice in a row. -/
theorem rowKeys_nodup : rowKeys.Nodup := by decide

/-- **The row's keys are duplicate-free**, so a reader of the object sees every field once. -/
theorem rowFields_nodup (r : QueueRow) : ((rowFields r).map Prod.fst).Nodup := by
  rw [rowFields_keys]; exact rowKeys_nodup

/-- A row has ten fields: nine from the row and the derived state. -/
theorem rowFields_length (r : QueueRow) : (rowFields r).length = 10 := by simp [rowFields]

/-- **The state field holds exactly the printed state**: the only pair under `state` is `QueueState.name (state r)`. -/
theorem rowFields_state (r : QueueRow) (v : Json) :
    (("state", v) ∈ rowFields r) ↔ v = Json.str (QueueState.name (state r)) := by
  simp [rowFields, hostField, outcomeField]

/-- The state field is present. -/
theorem rowFields_state_mem (r : QueueRow) :
    ("state", Json.str (QueueState.name (state r))) ∈ rowFields r := by
  simp [rowFields]

/-- The counts' keys are finished, queued, running, in that (sorted) order. -/
theorem countsFields_keys (rows : List QueueRow) :
    (countsFields rows).map Prod.fst = ["finished", "queued", "running"] := rfl

/-- The counts' values are the three counts, in the order the keys spell them. -/
theorem countsFields_values (rows : List QueueRow) :
    (countsFields rows).map (fun p => numOf p.2) = countsValues rows := rfl

/-- **The counts sum to the number of rows**: no row is counted twice and none is dropped (`counts_sum`). -/
theorem countsValues_sum (rows : List QueueRow) :
    (countsValues rows).sum = rows.length := by
  have h := counts_sum rows
  simp only [countsValues, psum, List.sum_cons, List.sum_nil] at h ⊢
  omega

/-- **The values on the wire sum to the number of rows** the view lists. -/
theorem countsFields_sum (rows : List QueueRow) :
    ((countsFields rows).map (fun p => numOf p.2)).sum = rows.length := by
  rw [countsFields_values]; exact countsValues_sum rows

/-- The queue object has exactly the two keys counts and rows. -/
theorem queueFields_keys (rows : List QueueRow) :
    (queueFields rows).map Prod.fst = ["counts", "rows"] := rfl

end LungSpec.Observer
