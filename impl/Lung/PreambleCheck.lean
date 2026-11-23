import LungSpec.Preamble
/-! # The preamble's golden: the spec's text against the bytes decision 0034 left

The solo coder's standing instructions moved from `Lung.Llm` to `LungSpec.Preamble` (decision 0007: the spec decides, the handler performs).
This is the oracle of that move (`legacyNative`), compared byte for byte with `nativePreamble`. A single changed character — a dropped comma,
a `\n\n` that became `\n` — fails the suite, because the text is what the model reads and a prompt cache is keyed on it (decision 0002).

The second half is the tick check: `ticks nativePreamble = nativeTicks` at runtime (the toolchain's `splitOn` is the boundary). -/
namespace Lung.PreambleCheck
open LungSpec.Preamble

/-- The solo coder's text as decision 0034 item 1 left it (verbatim; the oracle): the helpers it names, `read_many` among them, and the
one instruction to read everything one decision needs in one call. Not the bytes `Lung.Llm` had before the move: decision 0034 replaced
them, and this pin says so. -/
def legacyNative : String :=
  "PYTHON-MODE-NATIVE. You work by calling the `python` tool: Python in a sandbox, your files the working directory, " ++
  "stdout and any error returned, variables kept between calls. Helpers: `read(path, offset=1, limit=None)`: a file whole, " ++
  "numbered lines from `offset` (give `limit` only for a range); " ++
  "`read_many(items)`: many paths, or (path, start, end) line ranges, in ONE call, in the order given, a bad path one error " ++
  "line and the rest returned; `recall` the same for a text moved out of your context; `write`, `edit`, `grep` (first when " ++
  "you do not know where something is), `find`, `ls`, `sh`. READ EVERYTHING ONE DECISION NEEDS IN ONE CALL: several paths " ++
  "at once, or a path and the files it names, never one file per step.\n\n"

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[preamble conformance] FAILED: {what}"
    pure c
  ok := (← chk "the solo coder's text is the bytes decision 0034 left" (nativePreamble = legacyNative)) && ok
  ok := (← chk "`ticks` reads every second piece of `splitOn \"`\"`" (ticks "a`b`c`d" = ["b", "d"] && ticks "no ticks" = [] && ticks "`x`" = ["x"])) && ok
  ok := (← chk "the solo coder's quoted words are `nativeTicks`" (ticks nativePreamble = nativeTicks)) && ok
  ok := (← chk "no quoted word is empty or carries a backtick"
    ((ticks nativePreamble).all fun w => !w.isEmpty && !(w.toList.contains '`'))) && ok
  if ok then IO.println "preamble conformance: the solo coder's text is byte for byte decision 0034's, and every quoted word is clean: ok"; return 0
  else return 1

end Lung.PreambleCheck
