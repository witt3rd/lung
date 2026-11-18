import Lean.Data.Json
import LungSpec.Addressing
/-! # LungSpec.AddressedRows: the claim reads the address (mesh wiring step 1, docs/studies/mesh-wiring/README.md; decision 0029)

STATUS: wired behind the host-profile key `addressed` (`LungSpec.DispatchTickPlan.Profile.addressed`, absent = off) in `Lung.DispatchTick`; with it off the tick is what it was (`filter_off`).

The tick reads the store's snapshot as JSON lines (`Lung.PoolQueue.snapshot`) and hands them to `PoolRowsRead.queueOf`, which builds the queue `choose` works on. With the flag on, THESE LINES are filtered first, by the ADDRESS of each row's body
(`LungSpec.Addressing.decode`), and the rows that are not served here never reach `choose`; they stay in the store, untouched.
* `rowOfJson`/`readRow`: a line read for the three things the filter needs: whether the row is HELD (its `visible` column is false: a live lease), its item id (`body.id`), and the address of its body. A line that is not a row (not JSON,
  no `visible`, no string `body.id`) is NOT READ here: it is kept, and `queueOf` refuses it by name exactly as before.
* `servable a running`: a worker host without identities (step 2 adds them) serves an address when it has no `to` and is `Addressing.claimable` (an `about` names no running item). `running` is the item ids of the held rows (`runningOf`).
* `verdict`: an address that does not decode is `refuse` with its typed refusal (never guessed at), one not served is `hold`, the rest `keep`. `filter on lines` is the kept lines and the refusals (item id and typed reason, `refusalLine` for stderr).

Proved, each beside a witness: `filter_off` (flag off: the lines unchanged and nothing reported, the tick of before), `servable_iff` (served exactly when there is no `to` and no `about` names a running item), `kept_iff` (a line is kept exactly when it is not read
or its address decodes and is served), `filter_keeps_exactly` (with the flag on, the kept lines are exactly the lines of the snapshot that are kept), `filter_sublist` (nothing is invented or reordered), `filter_perm` (the filter commutes with the order of the rows),
`filter_today` (rows with no address, which is every row in the queue today, are all kept and nothing is reported: the flag on changes nothing for today's items), `servable_empty`, `refuse_iff` (a refusal is reported exactly for a row whose address does not decode).

Not proved: that the store's `visible` column is the truth about a lease (`PoolRowsRead.snapEntry` refuses a row that disagrees with its own clocks, later in the same tick), and that the process prints what `refusalLine` says (the suite runs it). -/
namespace LungSpec.AddressedRows
open Lean

/-- A snapshot row as the filter reads it. -/
structure Row where
  /-- A live lease holds it (its `visible` column is false). -/
  held : Bool
  /-- The item's id (`body.id`). -/
  id : String
  /-- The address of its body, or why it does not decode. -/
  addr : Except Addressing.Refusal Addressing.Addressing

/-- The row of a parsed snapshot line, when it is one (a `visible` flag and a body with a string `id`). -/
def rowOfJson (j : Json) : Option Row :=
  match j.getObjVal? "visible", j.getObjVal? "body" with
  | .ok (Json.bool v), .ok body =>
    match body.getObjVal? "id" with
    | .ok (Json.str id) => some ⟨!v, id, Addressing.decode body⟩
    | _ => none
  | _, _ => none

/-- A snapshot line read as a row; none when it is not one (left to `PoolRowsRead.queueOf` to refuse). -/
def readRow (line : String) : Option Row := (Json.parse line).toOption.bind rowOfJson

/-- A worker host without identities serves an address with no `to` whose `about` (if any) names no running item. -/
def servable (a : Addressing.Addressing) (running : List String) : Bool :=
  a.to.isNone && Addressing.claimable a running

/-- What the filter does with a row. -/
inductive Verdict where
  | keep
  | hold
  | refuse (why : Addressing.Refusal)
  deriving DecidableEq

/-- The verdict on a row: a refused address is reported, an unserved one held back, the rest kept. -/
def verdict (running : List String) (r : Row) : Verdict :=
  match r.addr with
  | .error e => .refuse e
  | .ok a => if servable a running then .keep else .hold

/-- The item ids of the held rows of a snapshot. -/
def runningOf (lines : List String) : List String :=
  lines.filterMap fun l => (readRow l).bind fun r => if r.held then some r.id else none

/-- Whether a line stays: a line that is not read, or a row whose verdict is `keep`. -/
def kept (running : List String) (l : String) : Bool :=
  match readRow l with
  | none => true
  | some r => decide (verdict running r = .keep)

/-- The refusal of a line, with the item's id: only a row whose address does not decode has one. -/
def refusalOf (running : List String) (l : String) : Option (String × Addressing.Refusal) :=
  match readRow l with
  | none => none
  | some r => match verdict running r with
    | .refuse e => some (r.id, e)
    | _ => none

/-- **The filter**: with the flag off the snapshot and no report; with it on the kept lines (in their order) and the refusals. -/
def filter (on : Bool) (lines : List String) : List String × List (String × Addressing.Refusal) :=
  if on then (lines.filter (kept (runningOf lines)), lines.filterMap (refusalOf (runningOf lines))) else (lines, [])

/-- The reason of a refusal, in words. -/
def reasonOf : Addressing.Refusal → String
  | .notObject => "the body is not an object"
  | .wrongType f => s!"its `{f}` is not a string"
  | .profileWithTo => "it has a `profile` together with a `to`"
  | .unknownIdentity i => s!"the identity {i} is not known"

/-- The line told on stderr for a refused row. -/
def refusalLine (id : String) (r : Addressing.Refusal) : String :=
  s!"dispatch: addressed: item {id} is not claimed: {reasonOf r}"

/-! ## The flag off is today's tick -/

/-- **With the flag off the snapshot is unchanged and nothing is reported.** -/
theorem filter_off (lines : List String) : filter false lines = (lines, []) := by
  simp [filter]

/-- Witness: any lines, here two. -/
example : filter false ["a", "b"] = (["a", "b"], []) := filter_off _

/-! ## What a row is served -/

/-- **Served exactly when there is no `to` and no `about` names a running item.** -/
theorem servable_iff (a : Addressing.Addressing) (running : List String) :
    servable a running = true ↔ a.to = none ∧ ∀ r, a.about = some r → r ∉ running := by
  unfold servable Addressing.claimable
  rcases h : a.about with _ | r <;> simp

/-- Witness: a steer of a running item is not served, nor is an address with a `to`; the same steer with nothing running is, and so is the empty address. -/
example : servable ⟨none, none, none, some "i1", none⟩ ["i1"] = false := by decide
example : servable ⟨some "x", none, none, none, none⟩ [] = false := by decide
example : servable ⟨none, none, none, some "i1", none⟩ [] = true := by decide
example : servable {} ["i1"] = true := by decide

/-- The empty address (every item in the queue today) is served. -/
theorem servable_empty (running : List String) : servable {} running = true :=
  (servable_iff _ _).2 ⟨rfl, fun r h => by simp at h⟩

/-- Witness. -/
example : servable {} ["a", "b"] = true := servable_empty _

/-- The verdict only reads the running list through membership. -/
theorem servable_congr (a : Addressing.Addressing) {r1 r2 : List String} (h : ∀ x, x ∈ r1 ↔ x ∈ r2) : servable a r1 = servable a r2 := by
  unfold servable Addressing.claimable
  rcases a.about with _ | r
  · rfl
  · by_cases hr : r ∈ r1
    · simp [hr, (h r).1 hr]
    · have : r ∉ r2 := fun h2 => hr ((h r).2 h2)
      simp [hr, this]

theorem verdict_congr (r : Row) {r1 r2 : List String} (h : ∀ x, x ∈ r1 ↔ x ∈ r2) : verdict r1 r = verdict r2 r := by
  unfold verdict
  rcases r.addr with e | a
  · rfl
  · simp [servable_congr a h]

theorem kept_congr (l : String) {r1 r2 : List String} (h : ∀ x, x ∈ r1 ↔ x ∈ r2) : kept r1 l = kept r2 l := by
  unfold kept
  rcases readRow l with _ | r
  · rfl
  · simp [verdict_congr r h]

theorem refusalOf_congr (l : String) {r1 r2 : List String} (h : ∀ x, x ∈ r1 ↔ x ∈ r2) : refusalOf r1 l = refusalOf r2 l := by
  unfold refusalOf
  rcases readRow l with _ | r
  · rfl
  · simp [verdict_congr r h]

theorem verdict_keep_iff (running : List String) (r : Row) :
    verdict running r = .keep ↔ ∃ a, r.addr = .ok a ∧ servable a running = true := by
  unfold verdict
  split
  · rename_i e he; simp [he]
  · rename_i a ha
    by_cases hs : servable a running = true <;> simp [hs, ha]

theorem verdict_refuse_iff (running : List String) (r : Row) (e : Addressing.Refusal) :
    verdict running r = .refuse e ↔ r.addr = .error e := by
  unfold verdict
  split
  · rename_i e' he; simp [he]
  · rename_i a ha
    by_cases hs : servable a running = true <;> simp [hs, ha]

/-- **A line is kept exactly when it is not read as a row, or its address decodes and is served.** -/
theorem kept_iff (running : List String) (l : String) :
    kept running l = true ↔ readRow l = none ∨ ∃ r a, readRow l = some r ∧ r.addr = .ok a ∧ servable a running = true := by
  unfold kept
  rcases hr : readRow l with _ | r
  · simp
  · simp [verdict_keep_iff]

/-- Witness: a held target and a steer about it, a steer of an ended item, a row with a `to`, and a refused row, as rows. -/
example : verdict ["t1"] ⟨false, "s1", .ok ⟨none, none, none, some "t1", none⟩⟩ = .hold := by decide
example : verdict [] ⟨false, "s1", .ok ⟨none, none, none, some "t1", none⟩⟩ = .keep := by decide
example : verdict [] ⟨false, "s1", .ok ⟨some "cookie", none, none, none, none⟩⟩ = .hold := by decide
example : verdict [] ⟨false, "s1", .error (.wrongType "to")⟩ = .refuse (.wrongType "to") := by decide
example : verdict [] ⟨true, "i1", .ok {}⟩ = .keep := by decide

/-- **A refusal is reported exactly for a row whose address does not decode**, with its id and the typed reason. -/
theorem refuse_iff (running : List String) (l : String) (id : String) (e : Addressing.Refusal) :
    refusalOf running l = some (id, e) ↔ ∃ r, readRow l = some r ∧ r.id = id ∧ r.addr = .error e := by
  unfold refusalOf
  rcases hr : readRow l with _ | r
  · simp
  · simp only [Option.some.injEq]
    cases hv : verdict running r with
    | keep => simp; intro _ h; exact absurd ((verdict_refuse_iff running r e).2 h) (by simp [hv])
    | hold => simp; intro _ h; exact absurd ((verdict_refuse_iff running r e).2 h) (by simp [hv])
    | refuse e' =>
      have he' := (verdict_refuse_iff running r e').1 hv
      simp only [Prod.mk.injEq, Option.some.injEq]
      constructor
      · rintro ⟨h1, h2⟩; subst h1; subst h2; exact ⟨r, rfl, rfl, he'⟩
      · rintro ⟨x, hx, h1, h2⟩
        subst hx
        rw [he'] at h2; injection h2 with h2; exact ⟨h1, h2⟩

/-- Witness: a row with a numeric `to` is refused naming `to`. -/
example : (rowOfJson (Json.mkObj [("visible", Json.bool true), ("body", Json.mkObj [("id", "i1"), ("to", (7 : Nat))])])).map (fun r => (r.id, r.held)) = some ("i1", false) := by decide
example : ∃ r, rowOfJson (Json.mkObj [("visible", Json.bool true), ("body", Json.mkObj [("id", "i1"), ("to", (7 : Nat))])]) = some r ∧ r.id = "i1" ∧ r.addr = .error (.wrongType "to") :=
  ⟨_, rfl, rfl, rfl⟩

/-! ## With the flag on -/

/-- **The kept lines are exactly the lines of the snapshot that are kept** (against the running items of the whole snapshot). -/
theorem filter_keeps_exactly (lines : List String) (l : String) :
    l ∈ (filter true lines).1 ↔ l ∈ lines ∧ kept (runningOf lines) l = true := by
  simp [filter, List.mem_filter]

/-- Witness: a line that is kept is in the result. -/
example (l : String) (h : readRow l = none) : l ∈ (filter true [l]).1 := (filter_keeps_exactly _ _).2 ⟨by simp, (kept_iff _ _).2 (Or.inl h)⟩

/-- **The filter invents nothing and does not reorder**: the kept lines are a sublist of the snapshot. -/
theorem filter_sublist (on : Bool) (lines : List String) : List.Sublist (filter on lines).1 lines := by
  cases on
  · exact List.Sublist.refl _
  · exact List.filter_sublist

/-- Witness. -/
example : List.Sublist (filter true ["a", "b"]).1 ["a", "b"] := filter_sublist _ _

/-- **The filter commutes with the order of the rows**: rows in another order give the kept lines and the refusals in that order. -/
theorem filter_perm (on : Bool) {a b : List String} (h : a.Perm b) :
    (filter on a).1.Perm (filter on b).1 ∧ (filter on a).2.Perm (filter on b).2 := by
  cases on
  · exact ⟨h, List.Perm.refl _⟩
  · have hm : ∀ x, x ∈ runningOf a ↔ x ∈ runningOf b := fun x => (h.filterMap _).mem_iff
    have k : kept (runningOf b) = kept (runningOf a) := funext fun l => kept_congr l (fun x => (hm x).symm)
    have f : refusalOf (runningOf b) = refusalOf (runningOf a) := funext fun l => refusalOf_congr l (fun x => (hm x).symm)
    simp only [filter, ite_true, k, f]
    exact ⟨h.filter _, h.filterMap _⟩

/-- Witness: two rows swapped. -/
example : (filter true ["a", "b"]).1.Perm (filter true ["b", "a"]).1 ∧ (filter true ["a", "b"]).2.Perm (filter true ["b", "a"]).2 :=
  filter_perm true (List.Perm.swap _ _ _)

/-- **Rows with no address change nothing**: when every line is not a row, or a row whose address is the empty one (every item in the queue today: `Addressing.today_item_decodes_unchanged`), the flag on keeps every line and reports nothing. -/
theorem filter_today (lines : List String) (h : ∀ l ∈ lines, readRow l = none ∨ ∃ r, readRow l = some r ∧ r.addr = .ok {}) :
    filter true lines = (lines, []) := by
  have hk : ∀ l ∈ lines, kept (runningOf lines) l = true := by
    intro l hl
    rcases h l hl with h0 | ⟨r, hr, ha⟩
    · exact (kept_iff _ _).2 (Or.inl h0)
    · exact (kept_iff _ _).2 (Or.inr ⟨r, {}, hr, ha, servable_empty _⟩)
  have hr : ∀ l ∈ lines, refusalOf (runningOf lines) l = none := by
    intro l hl
    rcases h l hl with h0 | ⟨r, hr, ha⟩
    · simp [refusalOf, h0]
    · simp [refusalOf, hr, verdict, ha, servable_empty]
  simp only [filter, ite_true]
  rw [List.filter_eq_self.2 hk, List.filterMap_eq_nil_iff.2 hr]

/-- Witness: no lines; and the hypothesis can hold for a row, so the theorem is not vacuous. -/
example : filter true [] = ([], []) := filter_today [] (by simp)

example : ∃ r, rowOfJson (Json.mkObj [("visible", Json.bool true), ("body", Json.mkObj [("id", "i1"), ("intent", "x")])]) = some r ∧ r.addr = .ok {} :=
  ⟨_, rfl, rfl⟩

end LungSpec.AddressedRows
