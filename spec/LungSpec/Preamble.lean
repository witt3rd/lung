/-! # Shared Python tool instructions, as text the spec holds (decision 0007: the driver performs, the spec decides)

`Lung.Llm` carried the solo coder's `python`-tool text as a constant string beside the I/O that sends it. It is spec data:
`Lung.Llm`/`Lung.Roles` read `nativePreamble`.

* **The text is here** (`nativePreamble`): batch related ranges, not whole files by default.
  Job 7884 found the relevant code, then exhausted its fuse on broad reads before editing.
* **`ticks` reads the quoted words**: a backtick-quoted word in the text is a name the model is told to call or to fill
  (`python`, `read_many(items)`, `recall`), so it is read mechanically rather than trusted.

What is **not** proved: that the words are *good* instructions (that is the captain's text, not a theorem); that `ticks` sees a quoted word the prose
meant as code and not as a name. `decide` cannot evaluate `String.splitOn` (its well-founded recursion does not reduce in the kernel), so the tick list
is stated over the literal `nativeTicks`. -/
namespace LungSpec.Preamble

/-! ## Tool mechanics only. The profile supplies the assignment-specific working style. -/

/-- System text for native tool calling: one tool, `python`. -/
def nativePreamble : String :=
  "PYTHON-MODE-NATIVE. The `python` sandbox keeps variables between calls. Compute there; return only decisive evidence. " ++
  "Use `rg` (ripgrep, literal=True for exact text), `find`, `ls` and `par` for independent reads. " ++
  "`read(path, offset=1, limit=None)` takes a starting line and a line count, not an end line. " ++
  "`read_many(items)` takes paths or inclusive (path, start, end) ranges in one call. " ++
  "Use `recall` for stored text. Use `edit`, `write` and `sh` only as authorized.\n\n"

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
  ["python", "rg", "find", "ls", "par", "read(path, offset=1, limit=None)", "read_many(items)", "recall", "edit", "write", "sh"]

/-- **Every quoted word is one word**: it carries no backtick and is not empty, so `ticks` cannot have glued two names into one. -/
theorem ticks_clean : ∀ w ∈ nativeTicks, w ≠ "" ∧ '`' ∉ w.toList := by decide

end LungSpec.Preamble
