import LungSpec.Actor
/-! # Fitting the window: elision as an explicit cache break (decision 0002, items 1 and 7)

A request must fit the model's window. When the context is too large the cheapest sanctioned move is
to **elide** the oldest bulky blocks, replacing each by a one-line placeholder, in one batch. That
changes bytes an earlier request had already sent, so it is a **cache break** and is counted: the
agent's `epoch` rises exactly when (and only when) the context was changed, and a request carries
its epoch. Nothing else ever edits an earlier block. Elision keeps every block (so roles and call
order survive), strictly shrinks the context each step, and is a no-op on a context that already
fits (no needless break). Locked specification.
-/
namespace LungSpec

/-- Estimated tokens of a context. -/
def ctxSize (l : List Block) : Nat := (l.map Block.size).sum

/-- A block replaced by its placeholder. -/
def Block.elide : Block → Block
  | .user _ p => .elided true p.handle
  | .assistant p => .elided false p.handle
  | .elided u h => .elided u h

/-- A block is bulky when eliding it would save space. -/
def Block.bulky (b : Block) : Bool := decide (elidedSize < b.size)

/-- Elide the oldest bulky block among the **middle** blocks: the first block (the commission, the
task itself) and the last block (the latest turn) are protected, because eliding them costs the model
its task or its immediate context (observed: eliding the commission made the model lose the task).
`none` when nothing elidable is left. -/
def elideMid : List Block → Option (List Block)
  | [] => none
  | [_] => none
  | b :: rest =>
    if b.bulky then some (b.elide :: rest)
    else (elideMid rest).map (b :: ·)

def elideFirst : List Block → Option (List Block)
  | [] => none
  | b :: rest => (elideMid rest).map (b :: ·)

/-- Number of bulky blocks among the elidable middle (the elision measure). -/
def midCount : List Block → Nat
  | [] => 0
  | [_] => 0
  | b :: rest => (if b.bulky then 1 else 0) + midCount rest

def bulkyCount : List Block → Nat
  | [] => 0
  | _ :: rest => midCount rest

/-- Elide oldest-first until the context fits `limit`, or nothing bulky is left, or the fuel is spent.
Returns the new context and whether anything changed (a break). -/
def elideUntil (limit : Nat) : Nat → List Block → List Block × Bool
  | 0, l => (l, false)
  | f + 1, l =>
    if ctxSize l ≤ limit then (l, false)
    else match elideFirst l with
      | none => (l, false)
      | some l' => ((elideUntil limit f l').1, true)

theorem elide_size_of_bulky {b : Block} (h : b.bulky = true) : b.elide.size < b.size := by
  have h' : elidedSize < b.size := by simpa [Block.bulky] using h
  cases b <;> simp [Block.elide, Block.size, elidedSize] at h' ⊢ <;> omega

theorem elide_not_bulky (b : Block) : b.elide.bulky = false := by
  cases b <;> simp [Block.elide, Block.bulky, Block.size, elidedSize]

theorem midCount_le (l : List Block) : midCount l ≤ l.length := by
  induction l with
  | nil => simp [midCount]
  | cons b rest ih =>
    cases rest with
    | nil => simp [midCount]
    | cons c cs => simp [midCount] at ih ⊢; split <;> omega

theorem bulkyCount_le (l : List Block) : bulkyCount l ≤ l.length := by
  cases l with
  | nil => simp [bulkyCount]
  | cons b rest => simp [bulkyCount]; have := midCount_le rest; omega

/-! ### `elideMid` -/

theorem elideMid_length {l l' : List Block} (h : elideMid l = some l') : l'.length = l.length := by
  induction l generalizing l' with
  | nil => simp [elideMid] at h
  | cons b rest ih =>
    cases rest with
    | nil => simp [elideMid] at h
    | cons c cs =>
      simp only [elideMid] at h
      split at h
      · cases h; rfl
      · cases hr : elideMid (c :: cs) with
        | none => simp [hr] at h
        | some r => simp [hr] at h; subst h; simp [ih hr]

theorem elideMid_size_lt {l l' : List Block} (h : elideMid l = some l') : ctxSize l' < ctxSize l := by
  induction l generalizing l' with
  | nil => simp [elideMid] at h
  | cons b rest ih =>
    cases rest with
    | nil => simp [elideMid] at h
    | cons c cs =>
      simp only [elideMid] at h
      split at h
      · rename_i hb
        cases h
        have := elide_size_of_bulky hb
        simp [ctxSize]; omega
      · cases hr : elideMid (c :: cs) with
        | none => simp [hr] at h
        | some r =>
          simp [hr] at h; subst h
          have := ih hr
          simp [ctxSize] at this ⊢; omega

theorem midCount_cons_ne (b : Block) {r : List Block} (hr : r ≠ []) :
    midCount (b :: r) = (if b.bulky then 1 else 0) + midCount r := by
  cases r with
  | nil => exact absurd rfl hr
  | cons x xs => simp [midCount]

theorem elideMid_count_lt {l l' : List Block} (h : elideMid l = some l') : midCount l' < midCount l := by
  induction l generalizing l' with
  | nil => simp [elideMid] at h
  | cons b rest ih =>
    cases rest with
    | nil => simp [elideMid] at h
    | cons c cs =>
      simp only [elideMid] at h
      split at h
      · rename_i hb
        cases h
        simp [midCount, hb, elide_not_bulky]
      · cases hr : elideMid (c :: cs) with
        | none => simp [hr] at h
        | some r =>
          simp [hr] at h; subst h
          have hne : r ≠ [] := by
            intro h0; have := elideMid_length hr; simp [h0] at this
          have := ih hr
          rw [midCount_cons_ne _ hne]
          simp [midCount] at this ⊢
          omega

theorem elideMid_none {l : List Block} (h : elideMid l = none) : midCount l = 0 := by
  induction l with
  | nil => simp [midCount]
  | cons b rest ih =>
    cases rest with
    | nil => simp [midCount]
    | cons c cs =>
      simp only [elideMid] at h
      split at h
      · simp at h
      · rename_i hb
        cases hr : elideMid (c :: cs) with
        | none => have := ih hr; simp [midCount, hb] at this ⊢; exact this
        | some r => simp [hr] at h

theorem elideMid_mem {l l' : List Block} (h : elideMid l = some l') {b : Block} (hb : b ∈ l') :
    b ∈ l ∨ ∃ u h, b = .elided u h := by
  induction l generalizing l' with
  | nil => simp [elideMid] at h
  | cons x rest ih =>
    cases rest with
    | nil => simp [elideMid] at h
    | cons c cs =>
      simp only [elideMid] at h
      split at h
      · cases h
        rcases List.mem_cons.mp hb with hb | hb
        · right; subst hb; cases x <;> simp [Block.elide]
        · left; exact List.mem_cons.mpr (Or.inr hb)
      · cases hr : elideMid (c :: cs) with
        | none => simp [hr] at h
        | some r =>
          simp [hr] at h; subst h
          rcases List.mem_cons.mp hb with hb | hb
          · left; exact List.mem_cons.mpr (Or.inl hb)
          · rcases ih hr hb with h1 | h1
            · left; exact List.mem_cons.mpr (Or.inr h1)
            · right; exact h1

theorem elideMid_keep {l l' : List Block} (h : elideMid l = some l') {b : Block} (hb : b ∈ l) :
    b ∈ l' ∨ ∃ u h, Block.elided u h ∈ l' := by
  induction l generalizing l' with
  | nil => simp at hb
  | cons x rest ih =>
    cases rest with
    | nil => simp [elideMid] at h
    | cons c cs =>
      simp only [elideMid] at h
      split at h
      · cases h
        rcases List.mem_cons.mp hb with hb | hb
        · right; subst hb
          cases b with
          | user sdr p => exact ⟨true, p.handle, List.mem_cons.mpr (Or.inl (by simp [Block.elide]))⟩
          | assistant p => exact ⟨false, p.handle, List.mem_cons.mpr (Or.inl (by simp [Block.elide]))⟩
          | elided u h => exact ⟨u, h, List.mem_cons.mpr (Or.inl (by simp [Block.elide]))⟩
        · left; exact List.mem_cons.mpr (Or.inr hb)
      · cases hr : elideMid (c :: cs) with
        | none => simp [hr] at h
        | some r =>
          simp [hr] at h; subst h
          rcases List.mem_cons.mp hb with hb | hb
          · left; exact List.mem_cons.mpr (Or.inl hb)
          · rcases ih hr hb with h1 | ⟨u, k, h1⟩
            · left; exact List.mem_cons.mpr (Or.inr h1)
            · right; exact ⟨u, k, List.mem_cons.mpr (Or.inr h1)⟩

/-! ### `elideFirst` (the head block is protected) -/

theorem elideFirst_length {l l' : List Block} (h : elideFirst l = some l') : l'.length = l.length := by
  cases l with
  | nil => simp [elideFirst] at h
  | cons b rest =>
    simp only [elideFirst] at h
    cases hr : elideMid rest with
    | none => simp [hr] at h
    | some r => simp [hr] at h; subst h; simp [elideMid_length hr]

theorem elideFirst_size_lt {l l' : List Block} (h : elideFirst l = some l') : ctxSize l' < ctxSize l := by
  cases l with
  | nil => simp [elideFirst] at h
  | cons b rest =>
    simp only [elideFirst] at h
    cases hr : elideMid rest with
    | none => simp [hr] at h
    | some r =>
      simp [hr] at h; subst h
      have := elideMid_size_lt hr
      simp [ctxSize] at this ⊢; omega

theorem elideFirst_bulky_lt {l l' : List Block} (h : elideFirst l = some l') :
    bulkyCount l' < bulkyCount l := by
  cases l with
  | nil => simp [elideFirst] at h
  | cons b rest =>
    simp only [elideFirst] at h
    cases hr : elideMid rest with
    | none => simp [hr] at h
    | some r => simp [hr] at h; subst h; simpa [bulkyCount] using elideMid_count_lt hr

theorem elideFirst_none {l : List Block} (h : elideFirst l = none) : bulkyCount l = 0 := by
  cases l with
  | nil => simp [bulkyCount]
  | cons b rest =>
    simp only [elideFirst] at h
    cases hr : elideMid rest with
    | none => simpa [bulkyCount] using elideMid_none hr
    | some r => simp [hr] at h

theorem elideFirst_mem {l l' : List Block} (h : elideFirst l = some l') {b : Block} (hb : b ∈ l') :
    b ∈ l ∨ ∃ u h, b = .elided u h := by
  cases l with
  | nil => simp [elideFirst] at h
  | cons x rest =>
    simp only [elideFirst] at h
    cases hr : elideMid rest with
    | none => simp [hr] at h
    | some r =>
      simp [hr] at h; subst h
      simp only [List.mem_cons] at hb ⊢
      rcases hb with hb | hb
      · left; left; exact hb
      · rcases elideMid_mem hr hb with h1 | h1
        · left; right; exact h1
        · right; exact h1

theorem elideFirst_keep {l l' : List Block} (h : elideFirst l = some l') {b : Block} (hb : b ∈ l) :
    b ∈ l' ∨ ∃ u h, Block.elided u h ∈ l' := by
  cases l with
  | nil => simp at hb
  | cons x rest =>
    simp only [elideFirst] at h
    cases hr : elideMid rest with
    | none => simp [hr] at h
    | some r =>
      simp [hr] at h; subst h
      simp only [List.mem_cons] at hb ⊢
      rcases hb with hb | hb
      · left; left; exact hb
      · rcases elideMid_keep hr hb with h1 | ⟨u, k, h1⟩
        · left; right; exact h1
        · right; exact ⟨u, k, Or.inr h1⟩

/-! ### `elideUntil` -/

theorem elideUntil_mem (limit : Nat) : ∀ f l {b : Block}, b ∈ (elideUntil limit f l).1 →
    b ∈ l ∨ ∃ u h, b = .elided u h := by
  intro f
  induction f with
  | zero => intro l b hb; left; simpa [elideUntil] using hb
  | succ f ih =>
    intro l b hb
    simp only [elideUntil] at hb
    split at hb
    · left; exact hb
    · split at hb
      · left; exact hb
      · rename_i l' hl'
        rcases ih l' hb with h | h
        · exact elideFirst_mem hl' h
        · right; exact h

theorem elideUntil_keep (limit : Nat) : ∀ f l {b : Block}, b ∈ l →
    b ∈ (elideUntil limit f l).1 ∨ ∃ u h, Block.elided u h ∈ (elideUntil limit f l).1 := by
  intro f
  induction f with
  | zero => intro l b hb; left; simpa [elideUntil] using hb
  | succ f ih =>
    intro l b hb
    simp only [elideUntil]
    split
    · left; exact hb
    · split
      · left; exact hb
      · rename_i l' hl'
        rcases elideFirst_keep hl' hb with h | ⟨u, k, h⟩
        · exact ih l' h
        · rcases ih l' (b := Block.elided u k) h with h2 | ⟨v, k2, h2⟩
          · right; exact ⟨u, k, h2⟩
          · right; exact ⟨v, k2, h2⟩

/-- Elision never removes or reorders a block. -/
theorem elideUntil_length (limit : Nat) : ∀ f l, ((elideUntil limit f l).1).length = l.length := by
  intro f
  induction f with
  | zero => intro l; simp [elideUntil]
  | succ f ih =>
    intro l
    simp only [elideUntil]
    split
    · rfl
    · split
      · rfl
      · rename_i l' hl'
        simp [ih l', elideFirst_length hl']

/-- Elision leaves a context that already fits exactly as it is: no needless break. -/
theorem elideUntil_noop {limit : Nat} {l : List Block} (h : ctxSize l ≤ limit) (f : Nat) :
    elideUntil limit f l = (l, false) := by
  cases f with
  | zero => rfl
  | succ f => simp [elideUntil, h]

/-- `changed` is reported exactly when the context changed. -/
theorem elideUntil_changed (limit : Nat) : ∀ f l, (elideUntil limit f l).2 = false →
    (elideUntil limit f l).1 = l := by
  intro f
  induction f with
  | zero => intro l _; rfl
  | succ f ih =>
    intro l h
    simp only [elideUntil] at h ⊢
    split at h
    · simp_all
    · split at h
      · simp_all
      · simp at h

/-- **Fits or stuck.** With fuel at least the number of elidable bulky blocks, the result fits the
limit or nothing elidable remains (the protected first and last blocks may still be large): the
caller then fails with `overflow` instead of sending a request that does not fit. -/
theorem elideUntil_fits_or_stuck (limit : Nat) : ∀ f l, bulkyCount l ≤ f →
    ctxSize (elideUntil limit f l).1 ≤ limit ∨ bulkyCount (elideUntil limit f l).1 = 0 := by
  intro f
  induction f with
  | zero =>
    intro l h
    right; simpa [elideUntil] using Nat.le_zero.mp h
  | succ f ih =>
    intro l h
    simp only [elideUntil]
    split
    · left; assumption
    · split
      · rename_i hn
        right
        exact elideFirst_none (by assumption)
      · rename_i l' hl'
        exact ih l' (by have := elideFirst_bulky_lt hl'; omega)

/-! ### The verbatim tail kept by a compaction (decision 0004, amended)

Compaction keeps the most recent work verbatim: the longest suffix that fits `keep` and **starts at an
assistant block**. A tool result is a user-role block that follows its call, so a cut at an assistant
block can never leave a result without its call (pi's rule: never cut at a result). -/

def startsAssistant : List Block → Bool
  | .assistant _ :: _ => true
  | _ => false

/-- The longest suffix of `l` that starts at an assistant block and fits `keep` tokens (else empty). -/
def tailOf (keep : Nat) : List Block → List Block
  | [] => []
  | b :: rest =>
    if startsAssistant (b :: rest) = true ∧ ctxSize (b :: rest) ≤ keep then b :: rest
    else tailOf keep rest

theorem tailOf_suffix (keep : Nat) : ∀ l : List Block, tailOf keep l <:+ l := by
  intro l
  induction l with
  | nil => simp [tailOf]
  | cons b rest ih =>
    unfold tailOf
    split
    · exact List.suffix_refl _
    · exact ih.trans (List.suffix_cons _ _)

theorem tailOf_size (keep : Nat) : ∀ l : List Block, ctxSize (tailOf keep l) ≤ keep := by
  intro l
  induction l with
  | nil => simp [tailOf, ctxSize]
  | cons b rest ih =>
    unfold tailOf
    split
    · rename_i h; exact h.2
    · exact ih

/-- The tail never begins with a user-role block (so never with an orphaned tool result). -/
theorem tailOf_starts_assistant (keep : Nat) : ∀ l : List Block,
    tailOf keep l = [] ∨ startsAssistant (tailOf keep l) = true := by
  intro l
  induction l with
  | nil => simp [tailOf]
  | cons b rest ih =>
    unfold tailOf
    split
    · rename_i h; exact Or.inr h.1
    · exact ih

theorem tailOf_mem {keep : Nat} {l : List Block} {b : Block} (h : b ∈ tailOf keep l) : b ∈ l :=
  (tailOf_suffix keep l).subset h

end LungSpec
