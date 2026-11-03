import LungSpec.Persist
/-! # What the machine assumes of the C journal substrate (`substrate/journal.c`), as a contract

`LogPort` (Persist.lean) is the contract of a journal *backend*. The file backend is built on two C calls, `lung_journal_append` and
`lung_journal_truncate`, which are trusted and unverified (docs/trust-boundary.md). This module states, over the file's **bytes**, exactly what
the machine assumes of them, and proves what follows: the reader's view of the log (the complete lines) is the log the machine appended.
Whether the C meets the contract is *tested* (`scripts/test_substrate.sh`, `lung-check`), not proved.

The contract (`Appended`):
* a call that returns **ok** has extended the file by exactly the line and its newline, and that extension is durable (survives a crash);
* a call that returns an **error** has extended the file by some *prefix* of the line and its newline (a torn tail, or the whole line when only the
  `fsync` failed); the record is **unacknowledged** and may or may not be present. The caller must treat the error as fatal and never retry in
  process (the interpreter does: the exception escapes `drive`); recovery then repairs the tail.
Mutual exclusion between writers is not part of it: a single `write` to an `O_APPEND` file is not assumed atomic against another writer; the `flock`
fence (`Fence.lean`, `fileLogFenced`) is what keeps one writer. -/
namespace LungSpec.Substrate

abbrev Bytes := List UInt8

/-- The reader's view: the complete (newline-terminated) lines of a byte file; a final fragment is dropped. `cur` is the line so far. -/
def readLines (cur : Bytes) : Bytes → List Bytes
  | [] => []
  | b :: bs => if b = 10 then cur :: readLines [] bs else readLines (cur ++ [b]) bs

/-- The bytes of a log of lines. -/
def render : List Bytes → Bytes
  | [] => []
  | l :: ls => l ++ [10] ++ render ls

/-- A line is a record body: no newline inside. -/
def Line (w : Bytes) : Prop := (10 : UInt8) ∉ w

theorem readLines_frag (p cur : Bytes) (hp : Line p) : readLines cur p = [] := by
  induction p generalizing cur with
  | nil => rfl
  | cons b bs ih =>
    have hb : b ≠ 10 := fun h => hp (h ▸ List.mem_cons_self)
    have hbs : Line bs := fun h => hp (List.mem_cons_of_mem _ h)
    simp [readLines, hb, ih _ hbs]

theorem readLines_line (w rest cur : Bytes) (hw : Line w) :
    readLines cur (w ++ 10 :: rest) = (cur ++ w) :: readLines [] rest := by
  induction w generalizing cur with
  | nil => simp [readLines]
  | cons b bs ih =>
    have hb : b ≠ 10 := fun h => hw (h ▸ List.mem_cons_self)
    have hbs : Line bs := fun h => hw (List.mem_cons_of_mem _ h)
    simp [readLines, hb, ih _ hbs, List.append_assoc]

/-- The reader recovers exactly the lines written, and drops any torn fragment `p` after them. -/
theorem readLines_render (ls : List Bytes) (hls : ∀ l ∈ ls, Line l) (p : Bytes) (hp : Line p) :
    readLines [] (render ls ++ p) = ls := by
  induction ls with
  | nil => simpa [render] using readLines_frag p [] hp
  | cons l ls ih =>
    have := readLines_line l (render ls ++ p) [] (hls l List.mem_cons_self)
    simpa [render, List.append_assoc, ih (fun m hm => hls m (List.mem_cons_of_mem _ hm))] using this

/-- The contract of one `lung_journal_append` call on the file `f`, with `w` the line (without its newline): the file after, and the outcome. -/
def Appended (f : Bytes) (w : Bytes) (ok : Bool) (f' : Bytes) : Prop :=
  if ok then f' = f ++ (w ++ [10]) else ∃ p, p <+: w ++ [10] ∧ f' = f ++ p

theorem render_snoc (ls : List Bytes) (w : Bytes) : render (ls ++ [w]) = render ls ++ (w ++ [10]) := by
  induction ls with
  | nil => simp [render]
  | cons l ls ih => simp [render, ih]

/-- **Acknowledged append.** After an `ok`, the reader's log is the old log with the line added: nothing lost, nothing added, in order
(`LogPort.append_read`, at the file's bytes), provided the file held whole lines. -/
theorem append_ok_read (ls : List Bytes) (hls : ∀ l ∈ ls, Line l) (w : Bytes) (hw : Line w) (f' : Bytes)
    (h : Appended (render ls) w true f') : readLines [] f' = ls ++ [w] := by
  simp only [Appended, ite_true] at h
  have hall : ∀ l ∈ ls ++ [w], Line l := by
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact hls l h
    · simp at h; exact h ▸ hw
  have := readLines_render (ls ++ [w]) hall [] (by simp [Line])
  rw [render_snoc] at this
  simpa [h] using this

/-- **Unacknowledged append.** After an error the reader sees the old log, or the old log with the line (when only the `fsync` failed): never
anything else. A torn fragment is never half-read as a record. -/
theorem append_err_read (ls : List Bytes) (hls : ∀ l ∈ ls, Line l) (w : Bytes) (hw : Line w) (f' : Bytes)
    (h : Appended (render ls) w false f') : readLines [] f' = ls ∨ readLines [] f' = ls ++ [w] := by
  simp only [Appended, Bool.false_eq_true, ite_false] at h
  obtain ⟨p, hp, rfl⟩ := h
  rcases List.prefix_concat_iff.mp hp with rfl | hpw
  · right
    exact append_ok_read ls hls w hw _ (by simp [Appended])
  · left
    exact readLines_render ls hls p (fun hm => hw (hpw.subset hm))

/-- **Durable truncate.** `lung_journal_truncate` to the length of the whole lines cuts a torn tail and nothing else
(the contract of `repair`): the log the reader saw before is the log it sees after. -/
theorem truncate_repairs (ls : List Bytes) (hls : ∀ l ∈ ls, Line l) (p : Bytes) (hp : Line p) :
    (render ls ++ p).take (render ls).length = render ls ∧ readLines [] (render ls) = readLines [] (render ls ++ p) := by
  refine ⟨by simp, ?_⟩
  rw [readLines_render ls hls p hp]
  simpa using readLines_render ls hls [] (by simp [Line])

end LungSpec.Substrate
