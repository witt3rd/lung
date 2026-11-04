import LungSpec.Policy
/-! # The excerpt: what a text bound for the context becomes when it is too long (decision 0002, 0007)

A text that enters the context is never refused for being big: past the budget its head and tail are kept and the whole is saved where the agent can read it back.
`Lung.Store.excerpt` used to decide all of it (whether to cut, the file name, the words of the note and how the pieces are joined) around the one proved cut
(`Policy.excerptCut`); here the whole text is a pure function, so the bound is a theorem about the characters the agent is shown, not about a handler.

* `excerpt_of_fits`: a text within the budget is returned whole (and only then is nothing saved: `needsSpill_iff`).
* `excerpt_len_le`: **the excerpt is at most the budget plus its own note**, in the unit the handler sizes a text in (UTF-8 bytes). With `Policy.excerpt_note_fits` a
  note within `Policy.noteBytes` fits the admission cap.
* `excerpt_keeps_head_tail`: the excerpt is `head ++ note ++ tail` where the head and the tail are whole characters from the two ends of the text, the omitted
  middle is exactly what lies between them, and the note says how many characters that is (`excerpt_omitted`); with room for a character each end keeps one
  (`excerpt_ends_nonempty`: the agent always sees how the text began and how it ended).

What is not proved: that the note fits `Policy.noteBytes` (it carries a path and two counts; the suite checks it at the sizes the binary meets), and that
the file the note names holds the whole text (that is the handler's write). -/
namespace LungSpec.Excerpt
open LungSpec.Policy

/-- The file the whole text of the `n`-th stored text is kept in, inside the spill directory. -/
def spillName (n : Nat) : String := s!"out-{n}.txt"

/-- The line that replaces the omitted middle: how much was omitted, how long the whole is, and where it is kept. -/
def note (omitted total : Nat) (path : String) : String :=
  s!"\n[... {omitted} characters omitted; the full text ({total} characters) is saved at {path}: read(path, offset=..) pages it ...]\n"

/-- A text within the budget is kept as it is. -/
def fits (budget : Nat) (out : String) : Bool := out.utf8ByteSize ≤ budget

/-- The excerpt of a text over the budget: head, note, tail. `path` is where the whole text is kept. -/
def cut (budget : Nat) (path : String) (out : String) : String :=
  let p := excerptCut budget out.toList
  String.ofList p.1 ++ note p.2.1.length out.length path ++ String.ofList p.2.2

/-- What the agent is shown for `out`. -/
def excerpt (budget : Nat) (path : String) (out : String) : String := if fits budget out then out else cut budget path out

/-- The whole text is written out of line exactly when it is cut. -/
def needsSpill (budget : Nat) (out : String) : Bool := !fits budget out

theorem excerpt_of_fits {budget : Nat} {path out : String} (h : out.utf8ByteSize ≤ budget) : excerpt budget path out = out := by
  simp [excerpt, fits, h]

theorem needsSpill_iff (budget : Nat) (out : String) : needsSpill budget out = true ↔ budget < out.utf8ByteSize := by
  simp [needsSpill, fits]

/-- **Bounded.** An excerpt is at most the budget plus its note, whatever the text and the widths of its characters. -/
theorem excerpt_len_le (budget : Nat) (path out : String) :
    (excerpt budget path out).utf8ByteSize ≤ budget + (note (excerptCut budget out.toList).2.1.length out.length path).utf8ByteSize := by
  by_cases h : fits budget out = true
  · have h' : out.utf8ByteSize ≤ budget := by simpa [fits] using h
    simp only [excerpt, h, ite_true]; omega
  · have h' : fits budget out = false := by simpa using h
    simp only [excerpt, h', ite_false, cut, String.utf8ByteSize_append, utf8ByteSize_ofList, Bool.false_eq_true]
    have := excerptCut_size budget out.toList
    omega

/-- **Head and tail kept.** The text is the head, the omitted middle and the tail, in order, and the excerpt is the head, the note, the tail. -/
theorem excerpt_keeps_head_tail (budget : Nat) (path out : String) (h : ¬ fits budget out = true) :
    ∃ hd mid tl : List Char, out.toList = hd ++ mid ++ tl ∧ bytesOf hd + bytesOf tl ≤ budget ∧
      excerpt budget path out = String.ofList hd ++ note mid.length out.length path ++ String.ofList tl := by
  refine ⟨(excerptCut budget out.toList).1, (excerptCut budget out.toList).2.1, (excerptCut budget out.toList).2.2,
    (excerptCut_parts budget out.toList).symm, excerptCut_size budget out.toList, ?_⟩
  have h' : fits budget out = false := by simpa using h
  simp [excerpt, h', cut]

/-- The note's count is exactly the characters between the kept head and tail. -/
theorem excerpt_omitted (budget : Nat) (cs : List Char) :
    (excerptCut budget cs).2.1.length + (excerptCut budget cs).1.length + (excerptCut budget cs).2.2.length = cs.length := by
  have := congrArg List.length (excerptCut_parts budget cs)
  simp only [List.length_append] at this; omega

theorem headBytes_ne_nil {n : Nat} {c : Char} {cs : List Char} (h : 4 ≤ n) : headBytes n (c :: cs) ≠ [] := by
  have : c.utf8Size ≤ n := Nat.le_trans (Char.utf8Size_le_four c) h
  simp [headBytes, this]

/-- With room for one character at each end (8 bytes), a cut text keeps something of both ends. -/
theorem excerpt_ends_nonempty (budget : Nat) (out : String) (hb : 8 ≤ budget) (h : ¬ fits budget out = true) :
    (excerptCut budget out.toList).1 ≠ [] ∧ (excerptCut budget out.toList).2.2 ≠ [] := by
  have hbig : budget < bytesOf out.toList := by
    have : ¬ out.utf8ByteSize ≤ budget := by simpa [fits] using h
    have e : out.utf8ByteSize = bytesOf out.toList := by
      have := utf8ByteSize_ofList out.toList
      rwa [String.ofList_toList] at this
    omega
  generalize out.toList = cs at hbig
  have h4 : 4 ≤ budget / 2 := by omega
  cases cs with
  | nil => simp [bytesOf] at hbig
  | cons c cs =>
    have hhead : headBytes (budget / 2) (c :: cs) ≠ [] := headBytes_ne_nil h4
    refine ⟨by simpa [excerptCut] using hhead, ?_⟩
    simp only [excerptCut, tailBytes]
    -- the rest after the head is not empty: the head is within half the budget, the whole is over it
    have hsz := headBytes_size (budget / 2) (c :: cs)
    obtain ⟨r, hr⟩ := headBytes_prefix (budget / 2) (c :: cs)
    have hrne : r ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hr
      rw [← hr] at hbig; omega
    have hdrop : (c :: cs).drop (headBytes (budget / 2) (c :: cs)).length = r := by
      generalize headBytes (budget / 2) (c :: cs) = hd at hr
      rw [← hr, List.drop_left]
    rw [hdrop]
    cases hrev : r.reverse with
    | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hrne
    | cons d ds =>
      have := headBytes_ne_nil (c := d) (cs := ds) h4
      simpa using this

end LungSpec.Excerpt
