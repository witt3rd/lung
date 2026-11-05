/-! # A log file's text (decision 0007: the file backend reads and writes; what its text means is here; glue D1b)

The file backend of the journal (`Lung.Jnl.fileLog`) appends a line with one `write` and `fsync`, and a crash can leave a final fragment with no newline. What the text
of the file holds is decided here: its complete lines (`completeLines`: every line closed by a newline), the torn tail (`tornBytes`: what follows the last newline), and where
the file is cut to drop it (`tornAt`: nothing to cut when there is no fragment). The handler reads the file, asks, and truncates; the test hooks' texts (`tearText`, `corrupt`)
are here too, so the handler holds no string work.

Proved: every piece but the last is a complete line (`completeLines_length`); the cut keeps the text less the fragment, and only when there is one (`tornAt_keep_le`,
`tornAt_keep`); there is no cut when there is no fragment (`tornAt_none_iff`). Not proved: `String.splitOn`'s own behaviour (the toolchain's); `Lung.InterpPlanCheck` pins the
decisions against the code they replaced over files with and without a tail. -/
namespace LungSpec.LogFile

/-- The complete lines of a file's text, in order: a final fragment with no newline is not one. -/
def completeLines (s : String) : List String := (s.splitOn "\n").dropLast

/-- The bytes after the last newline: the torn tail. -/
def tornBytes (s : String) : Nat := (((s.splitOn "\n").getLast?).getD "").utf8ByteSize

/-- Where to cut the file to drop the torn tail; none when there is none. -/
def tornAt (s : String) : Option Nat := if tornBytes s > 0 then some (s.utf8ByteSize - tornBytes s) else none

/-- A file of `k` newline-separated pieces holds `k - 1` complete lines: the last piece is the tail, whole or empty. -/
theorem completeLines_length (s : String) : (completeLines s).length = (s.splitOn "\n").length - 1 := by
  simp [completeLines]

theorem tornAt_none_iff (s : String) : tornAt s = none ↔ tornBytes s = 0 := by
  unfold tornAt; split <;> simp <;> omega

theorem tornAt_keep (s : String) (n : Nat) (h : tornAt s = some n) : n = s.utf8ByteSize - tornBytes s ∧ 0 < tornBytes s := by
  unfold tornAt at h; split at h <;> simp at h <;> omega

theorem tornAt_keep_le (s : String) (n : Nat) (h : tornAt s = some n) : n ≤ s.utf8ByteSize := by
  unfold tornAt at h; split at h <;> simp at h <;> omega

/-- The text the conformance suite's tear hook leaves as a crash would: a record cut short. -/
def tearText : String := "{\"k\":\"ev\",\"e\":{\"k\":\"ti"

/-- The file's text with line `i` altered in place (the tamper hook): one `x` appended to it. -/
def corrupt (s : String) (i : Nat) : String :=
  let ls := (s.splitOn "\n").toArray
  "\n".intercalate (ls.set! i (ls[i]! ++ "x")).toList

end LungSpec.LogFile
