import LungSpec.Actor
import LungSpec.Policy
import VbmContext.Elide
/-! # Keeping the working context small: elision as an explicit cache break (decision 0002, items 1 and 7)

When the context passes the working budget the cheapest sanctioned move is to **elide** the old bulky blocks, replacing each by a one-line placeholder that names the store handle of its whole content,
in one batch. That changes bytes an earlier request had already sent, so it is a **cache break** and is counted: the agent's `epoch` rises exactly when (and only when) the context was changed, and a
request carries its epoch. Nothing else ever edits an earlier block. Elision keeps every block (so roles and call order survive) and is a no-op on a context that is within the budget (no needless
break). The budget is a fixed number (`Policy.ctxLimitOf`: the model's window is only a ceiling over it), and which blocks are elided is the pinned library's decision (`VbmContext.elide`). -/
namespace LungSpec

/-- Estimated tokens of a context. -/
def ctxSize (l : List Block) : Nat := (l.map Block.size).sum

/-- A block replaced by its placeholder. -/
def Block.elide : Block → Block
  | .user _ p => .elided true p.handle
  | .assistant p => .elided false p.handle
  | .elided u h => .elided u h

/-! ### Old-block elision, by the pinned library

Which blocks are elided is decided by `VbmContext.elide` (the pinned `vbm-context`, decision 0015): the first block (the commission) and the latest `keepTurns` turns are never edited, every bulky block
older than that is replaced in one batch, a block already elided is never elided again. It reads block roles and sizes only, from a view of each block (`Block.view`): no window, no token limit of a model.
This module only maps the library's decision back onto lung's blocks (`applyMarks`: a block the library marked elided becomes lung's placeholder block, every other block stays exactly as it is). -/

/-- A block as the library sees it: its role, the handle of its whole content and its size in bytes (the library's unit; lung sizes are estimated tokens, three bytes each). -/
def Block.view : Block → VbmContext.Block
  | .user _ p => { role := .user, kind := "input", handle := p.handle, size := Policy.bytesForTokens p.size }
  | .assistant p => { role := .assistant, kind := "reply", handle := p.handle, size := Policy.bytesForTokens p.size }
  | .elided u h => { role := if u then .user else .assistant, kind := "elided", handle := h, size := Policy.bytesForTokens elidedSize, elided := true }

/-- Put the library's marks onto lung's blocks: a block it marked elided becomes the placeholder block, the others are untouched (a list longer than the marks keeps its rest as it is). -/
def applyMarks : List Block → List VbmContext.Block → List Block
  | b :: bs, v :: vs => (if v.elided then b.elide else b) :: applyMarks bs vs
  | bs, _ => bs

/-- Elide the old bulky blocks, keeping the first block and the latest `k` turns: the library's decision over the views (`VbmContext.elideOld`), applied to lung's blocks. -/
def elideOld (k : Nat) (l : List Block) : List Block := applyMarks l (VbmContext.elideOld k (l.map Block.view))

theorem Block.elide_elided (b : Block) : ∃ u h, b.elide = Block.elided u h := by
  cases b <;> simp [Block.elide]

/-- Every block that survives is one of the old blocks or a placeholder. -/
theorem applyMarks_mem : ∀ (l : List Block) (v : List VbmContext.Block) {b : Block}, b ∈ applyMarks l v → b ∈ l ∨ ∃ u h, b = Block.elided u h
  | [], _, _, hb => by simp [applyMarks] at hb
  | c :: cs, [], b, hb => Or.inl (by simpa [applyMarks] using hb)
  | c :: cs, x :: xs, b, hb => by
    simp only [applyMarks, List.mem_cons] at hb
    rcases hb with hb | hb
    · by_cases hx : x.elided = true
      · right; rw [hb]; simp only [hx, ite_true]; exact Block.elide_elided c
      · left; rw [hb]; simp [hx]
    · rcases applyMarks_mem cs xs hb with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h

/-- Nothing vanishes: a block survives or a placeholder stands in. -/
theorem applyMarks_keep : ∀ (l : List Block) (v : List VbmContext.Block) {b : Block}, b ∈ l →
    b ∈ applyMarks l v ∨ ∃ u h, Block.elided u h ∈ applyMarks l v
  | [], _, _, hb => by simp at hb
  | c :: cs, [], b, hb => Or.inl (by simpa [applyMarks] using hb)
  | c :: cs, x :: xs, b, hb => by
    simp only [applyMarks, List.mem_cons] at hb ⊢
    rcases hb with hb | hb
    · by_cases hx : x.elided = true
      · right; subst hb; simp only [hx, ite_true]
        obtain ⟨u, h, e⟩ := Block.elide_elided b
        exact ⟨u, h, Or.inl e.symm⟩
      · left; subst hb; simp [hx]
    · rcases applyMarks_keep cs xs hb with h | ⟨u, k, h⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨u, k, Or.inr h⟩

theorem elideOld_mem {k : Nat} {l : List Block} {b : Block} (hb : b ∈ elideOld k l) : b ∈ l ∨ ∃ u h, b = Block.elided u h := applyMarks_mem _ _ hb

theorem elideOld_keep {k : Nat} {l : List Block} {b : Block} (hb : b ∈ l) : b ∈ elideOld k l ∨ ∃ u h, Block.elided u h ∈ elideOld k l := applyMarks_keep _ _ hb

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
