/-! # The solo coder's standing instructions, as text the spec holds (decision 0007: the driver performs, the spec decides)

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

/-! ## The solo coder's text -/

/-- System text for native tool calling: one tool, `python`. -/
def nativePreamble : String :=
  "PYTHON-MODE-NATIVE. You work by calling the `python` tool: Python in a sandbox, your working directory attached, " ++
  "stdout and any error returned, variables kept between calls. Printed output can cost tokens on every subsequent call. " ++
  "Start in the named files. Locate exact symbols with `grep` (literal=True for plain text), `find` or `ls`. " ++
  "Inspect large results in Python and print only relevant matches. `read(path, offset=1, limit=None)` starts at line " ++
  "`offset` and reads to the end unless you give a `limit`. Use `read_many(items)` to batch related (path, start, end) " ++
  "ranges in one call. Use `recall` for stored text. Once you know the change site and its contract, `edit` or `write` " ++
  "the smallest change, check the diff and run focused checks with `sh`. Expand the search only to resolve a specific " ++
  "uncertainty. If a check needs an unavailable service, report that limitation rather than debugging the host.\n\n"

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
  ["python", "grep", "find", "ls", "read(path, offset=1, limit=None)", "offset", "limit", "read_many(items)", "recall", "edit", "write", "sh"]

/-- **Every quoted word is one word**: it carries no backtick and is not empty, so `ticks` cannot have glued two names into one. -/
theorem ticks_clean : ∀ w ∈ nativeTicks, w ≠ "" ∧ '`' ∉ w.toList := by decide

end LungSpec.Preamble
