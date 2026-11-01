/-! # Admission control and paging (docs/decisions/0002-context-economy.md, decisions 2, 3, 10)

Every observation that would enter a context is bounded at admission by a deterministic function of
its content and the cap in force. The model sees a bounded **excerpt** (head and tail kept, the middle
cut) plus a header saying what was cut; the whole content stays out of line and can be paged back.
The admitted bytes are immutable afterwards: admitting an excerpt again changes nothing
(`admit_idempotent`), so a later pass can never re-cut what an earlier request already sent. Generic
over the unit (`Char`, line, token). Locked specification.
-/
namespace LungSpec

/-- What admission keeps and what it saw. -/
structure Excerpt (α : Type) where
  kept  : List α
  total : Nat        -- the original size, for the header
  deriving Repr

/-- Admit `c` under `cap` units: whole if it fits, else the first half of the budget and the last
half (middle cut out). -/
def intake {α : Type} (cap : Nat) (c : List α) : Excerpt α :=
  if c.length ≤ cap then ⟨c, c.length⟩
  else ⟨c.take (cap / 2) ++ c.drop (c.length - (cap - cap / 2)), c.length⟩

def Excerpt.truncated {α : Type} (e : Excerpt α) : Bool := decide (e.kept.length < e.total)

/-- Size of an excerpt as it appears in context: kept units plus a fixed header when truncated. -/
def Excerpt.rendered {α : Type} (hdr : Nat) (e : Excerpt α) : Nat :=
  e.kept.length + (if e.truncated then hdr else 0)

theorem admit_kept_le {α : Type} (cap : Nat) (c : List α) : (intake cap c).kept.length ≤ cap := by
  unfold intake
  split
  · assumption
  · simp only [List.length_append, List.length_take, List.length_drop]
    omega

/-- Bounded by construction: the rendered excerpt never exceeds the cap plus the header. -/
theorem admit_rendered_le {α : Type} (hdr cap : Nat) (c : List α) :
    ((intake cap c).rendered hdr) ≤ cap + hdr := by
  unfold Excerpt.rendered
  have := admit_kept_le cap c
  split <;> omega

/-- Something that fits is kept whole and unmarked. -/
theorem admit_small {α : Type} {cap : Nat} {c : List α} (h : c.length ≤ cap) :
    intake cap c = ⟨c, c.length⟩ := by
  simp [intake, h]

/-- **Immutability.** Admitting an already admitted excerpt keeps exactly the same units. -/
theorem admit_idempotent {α : Type} (cap : Nat) (c : List α) :
    (intake cap (intake cap c).kept).kept = (intake cap c).kept := by
  rw [admit_small (admit_kept_le cap c)]

/-- Nothing is invented: every kept unit came from the original. -/
theorem admit_mem {α : Type} {cap : Nat} {c : List α} {x : α} (h : x ∈ (intake cap c).kept) : x ∈ c := by
  unfold intake at h
  split at h
  · exact h
  · simp only [List.mem_append] at h
    rcases h with h | h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop h

/-- Deterministic and total: same content, same cap, same excerpt (it is a function). When it
truncates it keeps exactly `cap` units: the head half and the tail half. -/
theorem admit_truncates {α : Type} {cap : Nat} {c : List α} (h : cap < c.length) :
    (intake cap c).kept = c.take (cap / 2) ++ c.drop (c.length - (cap - cap / 2)) ∧
    (intake cap c).kept.length = cap := by
  have hc : ¬ c.length ≤ cap := by omega
  refine ⟨by simp [intake, hc], ?_⟩
  simp only [intake, hc, ite_false, List.length_append, List.length_take, List.length_drop]
  omega

/-! ## Paging: the whole content stays retrievable in bounded pieces -/

/-- The window `[off, off+lim)` of `c`. -/
def page {α : Type} (c : List α) (off lim : Nat) : List α := (c.drop off).take lim

theorem page_length_le {α : Type} (c : List α) (off lim : Nat) : (page c off lim).length ≤ lim := by
  simp only [page, List.length_take, List.length_drop]
  exact Nat.min_le_left _ _

/-- The first `k` pages of size `lim`. -/
def pages {α : Type} (c : List α) (lim k : Nat) : List (List α) :=
  (List.range k).map fun i => page c (i * lim) lim

theorem pages_flatten {α : Type} (c : List α) (lim k : Nat) :
    (pages c lim k).flatten = c.take (k * lim) := by
  induction k with
  | zero => simp [pages]
  | succ k ih =>
    have e : pages c lim (k + 1) = pages c lim k ++ [page c (k * lim) lim] := by
      simp [pages, List.range_succ]
    rw [e, List.flatten_append, ih]
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, page]
    rw [Nat.succ_mul, List.take_add]

/-- Paging with `lim` units a page, enough pages cover the content exactly: nothing admission left
out of the window is unreachable. -/
theorem pages_cover {α : Type} (c : List α) {lim : Nat} (hl : 0 < lim) :
    (pages c lim ((c.length + lim - 1) / lim)).flatten = c := by
  rw [pages_flatten c]
  apply List.take_of_length_le
  have h := Nat.div_add_mod (c.length + lim - 1) lim
  have hm := Nat.mod_lt (c.length + lim - 1) hl
  have h' : (c.length + lim - 1) / lim * lim + (c.length + lim - 1) % lim = c.length + lim - 1 := by
    rw [Nat.mul_comm]; exact h
  generalize (c.length + lim - 1) / lim * lim = P at h' ⊢
  omega

end LungSpec
