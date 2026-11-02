import LungSpec.Tools
import Lung.Admission
/-! The first real tool: `read_file(path, page)`, run through the spec's total `dispatch`.

Contract (decision 0002 item 7, paged retrieval): a call returns one page of at most `pageChars`
characters plus "page i of n", never the whole file; a page past the end is `badArgs`. The pure
dispatcher decides *whether* the call may run (known, valid, granted); only when it says yes does the
driver perform the file read, so a denied or invalid call has no effect. -/
open LungSpec

namespace Lung

def pageChars : Nat := 2000

/-- Tool ids in this build. 0 = read_file (granted), 1 = write_file (exists, never granted). -/
def readTool : ToolName := 0
def writeTool : ToolName := 1
/-- 2 = recall (read a stored record, by handle, in pages: the full text of an elided block). -/
def recallTool : ToolName := 2

def registry (pages : Nat) : Registry where
  known t := t == readTool || t == writeTool || t == recallTool
  valid _ page := page < max 1 pages

/-- Default deny: read_file and recall are granted (both read-only). -/
def grants : List (ToolName → Option Verdict) :=
  [fun t => if t == readTool || t == recallTool then some .allow else none]

/-- Run one call. `file` is the text of the file the call names. Returns the rendered result and the
spec's outcome. -/
def runRead (file : String) (c : ToolCall) : String × ToolOutcome :=
  let pgs := pageList file pageChars
  let reg := registry pgs.length
  -- the pure decision first, with a probe runner: nothing is read unless this says `ok`
  match (dispatch reg grants (fun _ => some 0) c).outcome with
  | .ok _ =>
    let body := pgs.getD c.args ""
    (s!"[page {c.args + 1} of {max 1 pgs.length}]\n" ++ body, .ok body.length)
  | o => ("", o)

end Lung
