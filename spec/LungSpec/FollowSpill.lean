import Init
/-! # FollowSpill: overflow-to-journal handle spilling for follow-ups (caps audit, slice 11 D10)

Replaces the fixed-capacity follow-up ring (`LungSpec.Ring`, `followCap` 16, `FailureKind.queueFull`
refusal in `Agent.lean:226` / `InboxIntake.lean`) with an in-memory hot buffer backed by journal
handles:

* **Bounded memory, unbounded acceptance**: `hot` holds at most `hotCap` items in memory
  (`hot_bounded`), while any overflow beyond `hotCap` is spilled to the journal as a handle
  (`spilled : List Handle`) instead of refusing with `queueFull`.
* **Never refuses, never drops, never evicts**: `enqueue` is total and always returns the updated
  queue plus an `Action` (`.kept` in memory or `.spill item` to write to the journal). Every
  previously accepted item remains present (`enqueue_mem`).
* **FIFO order**: `toList resolve q` (`hot ++ spilled.map resolve`) is preserved across `enqueue`
  (`enqueue_toList`: appending at the back, whether kept or spilled) and `drain` returns all items
  in arrival order while clearing the queue (`drain_toList`, `drain_empty`).

Pure: no I/O, no `queueFull` refusal. Unwired (`impl/` and `Agent.lean` do not import it yet);
wiring into `Agent`, `InboxIntake`, and deleting `followCap` / `queueFull` follow in the wiring
commit (decision 0081). -/
namespace LungSpec
namespace FollowSpill

/-- Journal handle of a spilled follow-up. -/
abbrev Handle := Nat

/-- What the runtime must do with an accepted follow-up: keep it in memory only, or persist it
to the journal under the returned handle. Never `refuse` / `queueFull`. -/
inductive Action (α : Type) where
  | kept
  | spill (handle : Handle) (item : α)
  deriving DecidableEq, Repr

/-- A follow-up queue with a bounded in-memory `hot` prefix and an unbounded `spilled` tail of
journal handles. -/
structure Queue (α : Type) where
  hotCap  : Nat
  hot     : List α
  spilled : List Handle
  hbound  : hot.length ≤ hotCap
  deriving DecidableEq, Repr

namespace Queue

/-- An empty follow-up queue with in-memory capacity `hotCap`. -/
def empty {α : Type} (hotCap : Nat) : Queue α :=
  ⟨hotCap, [], [], Nat.zero_le _⟩

/-- Total number of follow-ups held (in memory + spilled). -/
def len {α : Type} (q : Queue α) : Nat :=
  q.hot.length + q.spilled.length

/-- Whether no follow-ups are waiting. -/
def isEmpty {α : Type} (q : Queue α) : Bool :=
  q.hot.isEmpty && q.spilled.isEmpty

/-- Logical contents in FIFO arrival order, resolving spilled handles via `resolve`. -/
def toList {α : Type} (resolve : Handle → α) (q : Queue α) : List α :=
  q.hot ++ q.spilled.map resolve

/-- Enqueue a follow-up `x` with pre-allocated journal handle `h` (used when `hot` is full or
spilling has already begun). Never refuses: when `hot.length < hotCap` and `spilled = []` it
appends to `hot`; otherwise it appends `h` to `spilled` and emits `.spill h x`. -/
def enqueue {α : Type} (q : Queue α) (x : α) (h : Handle) : Queue α × Action α :=
  if hroom : q.hot.length < q.hotCap ∧ q.spilled.isEmpty then
    (⟨q.hotCap, q.hot ++ [x], q.spilled, by simp; omega⟩, .kept)
  else
    (⟨q.hotCap, q.hot, q.spilled ++ [h], q.hbound⟩, .spill h x)

/-- Drain all waiting follow-ups (hot first, then spilled handles in arrival order) and reset the
queue to empty while keeping `hotCap`. -/
def drain {α : Type} (q : Queue α) : (List α × List Handle) × Queue α :=
  ((q.hot, q.spilled), empty q.hotCap)

@[simp] theorem empty_hot {α : Type} (c : Nat) : (empty c : Queue α).hot = [] := rfl
@[simp] theorem empty_spilled {α : Type} (c : Nat) : (empty c : Queue α).spilled = [] := rfl
@[simp] theorem empty_len {α : Type} (c : Nat) : (empty c : Queue α).len = 0 := rfl
@[simp] theorem empty_isEmpty {α : Type} (c : Nat) : (empty c : Queue α).isEmpty = true := rfl
@[simp] theorem empty_toList {α : Type} (r : Handle → α) (c : Nat) :
    (empty c : Queue α).toList r = [] := rfl

theorem isEmpty_iff {α : Type} (q : Queue α) :
    q.isEmpty = true ↔ q.hot = [] ∧ q.spilled = [] := by
  simp [isEmpty]

theorem len_eq_zero_iff {α : Type} (q : Queue α) :
    q.len = 0 ↔ q.isEmpty = true := by
  simp [len, isEmpty]

/-- **Memory is bounded**: `hot` never exceeds `hotCap`. -/
theorem hot_bounded {α : Type} (q : Queue α) : q.hot.length ≤ q.hotCap :=
  q.hbound

/-- **Every enqueue increases `len` by exactly 1**: nothing is ever refused or dropped. -/
theorem enqueue_len {α : Type} (q : Queue α) (x : α) (h : Handle) :
    (q.enqueue x h).1.len = q.len + 1 := by
  unfold enqueue len
  split <;> simp <;> omega

/-- **Spill happens iff `hot` is full or spilling has already begun**: when `hot.length < hotCap`
and `spilled = []`, no journal spill is needed; otherwise the item is spilled to handle `h`. -/
theorem enqueue_spill_iff {α : Type} (q : Queue α) (x : α) (h : Handle) :
    (q.enqueue x h).2 = .spill h x ↔ q.hotCap ≤ q.hot.length ∨ q.spilled ≠ [] := by
  unfold enqueue
  split <;> rename_i hr
  · simp [Nat.not_le_of_gt hr.1, List.isEmpty_iff.mp hr.2]
  · simp only [not_and] at hr
    by_cases hlt : q.hot.length < q.hotCap
    · have hne : q.spilled ≠ [] := by intro hsp; exact absurd (by simp [hsp]) (hr hlt)
      simp [hne]
    · simp [Nat.le_of_not_lt hlt]

/-- **FIFO order is preserved across both hot and spilled items**: assuming `resolve h = x` for the
spilled handle, `enqueue` appends `x` at the back of `toList`. -/
theorem enqueue_toList {α : Type} (resolve : Handle → α) (q : Queue α) (x : α) (h : Handle)
    (hres : resolve h = x) :
    (q.enqueue x h).1.toList resolve = q.toList resolve ++ [x] := by
  unfold enqueue toList
  split <;> rename_i hr
  · simp [List.isEmpty_iff.mp hr.2]
  · simp [List.map_append, hres, List.append_assoc]

/-- **Nothing is lost or evicted**: every item in `toList` before `enqueue` is still in `toList`
after `enqueue`. -/
theorem enqueue_mem {α : Type} (resolve : Handle → α) (q : Queue α) (x : α) (h : Handle)
    (hres : resolve h = x) {y : α} (hy : y ∈ q.toList resolve) :
    y ∈ (q.enqueue x h).1.toList resolve := by
  rw [enqueue_toList resolve q x h hres]
  exact List.mem_append_left [x] hy

/-- **Drain returns everything in FIFO order** and leaves the queue empty. -/
theorem drain_toList {α : Type} (resolve : Handle → α) (q : Queue α) :
    let ((hs, sp), q') := q.drain
    hs ++ sp.map resolve = q.toList resolve ∧ q'.isEmpty = true ∧ q'.hotCap = q.hotCap := by
  simp [drain, toList, empty, isEmpty]

/-! ### Non-vacuity witnesses -/

/-- Witness: enqueuing within `hotCap` keeps in memory; enqueuing past `hotCap` spills to handle
without refusing, preserves FIFO order, and `drain` empties the queue. -/
example :
    let q0 : Queue String := empty 2
    let (q1, a1) := q0.enqueue "first" 101
    let (q2, a2) := q1.enqueue "second" 102
    let (q3, a3) := q2.enqueue "third" 103
    let resolve := fun h => if h == 103 then "third" else ""
    a1 = .kept ∧ a2 = .kept ∧ a3 = .spill 103 "third" ∧
    q3.len = 3 ∧ q3.hot.length = 2 ∧
    q3.toList resolve = ["first", "second", "third"] ∧
    q3.drain.2.isEmpty = true := by
  decide

/-- Witness: `hotCap = 0` spills every follow-up immediately without refusal. -/
example :
    let q0 : Queue String := empty 0
    let (q1, a1) := q0.enqueue "only" 7
    a1 = .spill 7 "only" ∧ q1.len = 1 ∧ q1.hot.length = 0 := by
  decide

end Queue
end FollowSpill
end LungSpec
