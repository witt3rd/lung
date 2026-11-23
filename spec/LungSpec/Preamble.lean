import LungSpec.Calls
/-! # The solo coder's standing instructions, as text the spec holds (decision 0007: the driver performs, the spec decides)

`Lung.Llm` carried the solo coder's `python`-tool text as a constant string beside the I/O that sends it. It is spec data:
`Lung.Llm`/`Lung.Roles` read `nativePreamble`.

* **The text is here, byte for byte** (`nativePreamble`): `impl/Lung/PreambleCheck.lean` pins every byte against the constant
  the solo coder's text was rewritten to by decision 0034 item 1 (the helpers named, `read_many`, and the one instruction to
  read everything one decision needs in one call).
* **`ticks` reads the quoted words**: a backtick-quoted word in the text is a name the model is told to call or to fill
  (`python`, `read_many(items)`, `recall`), so it is read mechanically rather than trusted.

What is **not** proved: that the words are *good* instructions (that is the captain's text, not a theorem); that `ticks` sees a quoted word the prose
meant as code and not as a name. `decide` cannot evaluate `String.splitOn` (its well-founded recursion does not reduce in the kernel), so the tick list
is stated over the literal `nativeTicks`, and `impl/Lung/PreambleCheck.lean` asserts `ticks nativePreamble = nativeTicks` at runtime (the toolchain's
`splitOn` is the boundary here). -/
namespace LungSpec.Preamble

/-! ## The solo coder's text -/

/-- System text for native tool calling: one tool, `python`. -/
def nativePreamble : String :=
  "PYTHON-MODE-NATIVE. You work by calling the `python` tool: Python in a sandbox, your files the working directory, " ++
  "stdout and any error returned, variables kept between calls. Helpers: `read(path, offset=1, limit=None)`: a file whole, " ++
  "numbered lines from `offset` (give `limit` only for a range); " ++
  "`read_many(items)`: many paths, or (path, start, end) line ranges, in ONE call, in the order given, a bad path one error " ++
  "line and the rest returned; `recall` the same for a text moved out of your context; `write`, `edit`, `grep` (first when " ++
  "you do not know where something is), `find`, `ls`, `sh`. READ EVERYTHING ONE DECISION NEEDS IN ONE CALL: several paths " ++
  "at once, or a path and the files it names, never one file per step.\n\n"

/-! ## The quoted words -/

/-- Every second piece of a list (`splitOn "`"` gives the text before the first backtick, then each quoted word, then the rest). -/
def quoted : List String → List String
  | [] => []
  | [_] => []
  | _ :: t :: rest => t :: quoted rest

/-- The words a text quotes in backticks, in order: the names the model is told to call or to fill. -/
def ticks (s : String) : List String := quoted (s.splitOn "`")

/-- The quoted words of `nativePreamble`, in order: the tool it runs, the helpers it names, and the arguments it tells the model to pass. -/
def nativeTicks : List String :=
  ["python", "read(path, offset=1, limit=None)", "offset", "limit", "read_many(items)", "recall", "write", "edit", "grep", "find",
   "ls", "sh"]

/-- **Every quoted word is one word**: it carries no backtick and is not empty, so `ticks` cannot have glued two names into one. -/
theorem ticks_clean : ∀ w ∈ nativeTicks, w ≠ "" ∧ '`' ∉ w.toList := by decide

end LungSpec.Preamble
