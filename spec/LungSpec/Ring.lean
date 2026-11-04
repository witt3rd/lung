import Init
/-! # A bounded ring (decision 0009): fixed storage, FIFO order, a refusal when full

The agent's queues are lists today: every append rebuilds the list (allocation) and nothing bounds them. `Ring` is a fixed array with a
head and a length. Its capacity is the array's size and never changes; `push` writes one slot in place (`Array.set`, bounds proved, so no
panic path in the C) and **refuses** when the ring is full instead of growing; `pop` moves the head. `toList` is the *model*: the contents
in arrival order. Every theorem is about `toList`, so a client proves its properties over a list and the ring refines it. -/
namespace LungSpec

structure Ring (α : Type) where
  buf  : Array α
  head : Nat
  len  : Nat
  hlen : len ≤ buf.size          -- erased: the ring never holds more than its array
  hhead : 0 < buf.size → head < buf.size
  deriving Repr

namespace Ring
set_option linter.unusedSectionVars false
variable {α : Type} [Inhabited α]

def empty (cap : Nat) : Ring α := ⟨Array.replicate cap default, 0, 0, by simp, by simp⟩

abbrev cap (r : Ring α) : Nat := r.buf.size

def full (r : Ring α) : Bool := r.cap ≤ r.len

/-- The contents, oldest first. -/
def toList (r : Ring α) : List α := (List.range r.len).map fun i => r.buf.getD ((r.head + i) % r.buf.size) default

/-- Append at the back, given room. One slot is written in place; there is no `Option` to build and no check left in the C (the proof of room is erased). -/
def push' (r : Ring α) (x : α) (h : r.len < r.cap) : Ring α :=
  ⟨r.buf.set ((r.head + r.len) % r.buf.size) x (Nat.mod_lt _ (by have := r.hlen; unfold cap at h; omega)), r.head, r.len + 1,
    by simp; unfold cap at h; omega, by simpa using r.hhead⟩

/-- Append at the back; `none` (nothing changed) when full. -/
def push (r : Ring α) (x : α) : Option (Ring α) :=
  if h : r.len < r.cap then some (r.push' x h) else none

/-- Take the oldest. -/
def pop (r : Ring α) : Option (α × Ring α) :=
  if _h : 0 < r.len then
    some (r.buf.getD r.head default, ⟨r.buf, (r.head + 1) % r.buf.size, r.len - 1, Nat.le_trans (Nat.sub_le _ _) r.hlen, fun hs => Nat.mod_lt _ hs⟩)
  else none

/-- Forget everything; the storage is kept for reuse. -/
def clear (r : Ring α) : Ring α := ⟨r.buf, 0, 0, by omega, fun hs => hs⟩

@[simp] theorem empty_toList (c : Nat) : (empty c : Ring α).toList = [] := by simp [toList, empty]
@[simp] theorem empty_cap (c : Nat) : (empty c : Ring α).cap = c := by simp [cap, empty]
@[simp, grind =] theorem clear_toList (r : Ring α) : r.clear.toList = [] := by simp [toList, clear]
@[simp] theorem clear_cap (r : Ring α) : r.clear.cap = r.cap := rfl
@[simp] theorem toList_length (r : Ring α) : r.toList.length = r.len := by simp [toList]

/-- **Never exceeds the bound.** -/
theorem len_le_cap (r : Ring α) : r.toList.length ≤ r.cap := by simpa [cap] using r.hlen

/-- **Refused exactly when full**, and a refusal changes nothing. -/
theorem push_none_iff (r : Ring α) (x : α) : r.push x = none ↔ r.full = true := by
  have := r.hlen
  unfold push full
  split <;> simp_all <;> omega

@[simp, grind =] theorem push'_cap (r : Ring α) (x : α) (h : r.len < r.cap) : (r.push' x h).cap = r.cap := by simp [push', cap]

/-- **FIFO.** A push adds exactly the new item at the back and disturbs nothing else. -/
@[simp, grind =] theorem push'_toList (r : Ring α) (x : α) (h : r.len < r.cap) : (r.push' x h).toList = r.toList ++ [x] := by
  have hl : r.len < r.buf.size := h
  have hn : 0 < r.buf.size := by omega
  simp only [push', toList, List.range_succ, List.map_append, List.map_cons, List.map_nil, Array.getD_eq_getD_getElem?,
    Array.getElem?_set, Array.size_set]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi' : i < r.len := List.mem_range.mp hi
    have hne : (r.head + r.len) % r.buf.size ≠ (r.head + i) % r.buf.size := by
      intro he
      have h1 := Nat.sub_mod_eq_zero_of_mod_eq he
      have h2 : r.head + r.len - (r.head + i) = r.len - i := by omega
      rw [h2, Nat.mod_eq_of_lt (by omega)] at h1
      omega
    simp [hne]

theorem push_toList {r r' : Ring α} {x : α} (h : r.push x = some r') : r'.toList = r.toList ++ [x] := by
  unfold push at h
  split at h
  · cases h; simp
  · simp at h

theorem push_cap {r r' : Ring α} {x : α} (h : r.push x = some r') : r'.cap = r.cap := by
  unfold push at h
  split at h
  · cases h; simp
  · simp at h

/-- **Pop is the head of the list**, and the rest is what remains. -/
theorem pop_toList {r r' : Ring α} {x : α} (h : r.pop = some (x, r')) : r.toList = x :: r'.toList := by
  unfold pop at h
  split at h
  · rename_i hl
    cases h
    obtain ⟨n, hn⟩ : ∃ n, r.len = n + 1 := ⟨r.len - 1, by omega⟩
    simp only [toList, hn, Nat.add_sub_cancel, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    refine List.cons_eq_cons.mpr ⟨?_, ?_⟩
    · have := r.hhead (by have := r.hlen; omega)
      simp [Nat.mod_eq_of_lt this]
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      rw [Nat.mod_add_mod, show r.head + 1 + i = r.head + (i + 1) by omega]
  · simp at h

/-- **The memory bound is items times the per-item bound, not the item count alone.** Weigh each item at least 1 (so empty items cannot defeat the
count), each at most `m`: the whole ring weighs at most `cap * max 1 m`. -/
theorem weight_le (r : Ring α) (w : α → Nat) (m : Nat) (h : ∀ x ∈ r.toList, w x ≤ m) :
    (r.toList.map fun x => max 1 (w x)).sum ≤ r.cap * max 1 m := by
  have key : ∀ l : List α, (∀ x ∈ l, w x ≤ m) → (l.map fun x => max 1 (w x)).sum ≤ l.length * max 1 m := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      have h1 := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have h2 : max 1 (w a) ≤ max 1 m := by have := hl a (by simp); omega
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have := key r.toList h
  have h3 : r.toList.length * max 1 m ≤ r.cap * max 1 m := Nat.mul_le_mul_right _ (len_le_cap r)
  omega

end Ring
end LungSpec
