import LeanJson.Compat
import LungSpec.JsonBridge
import LungSpec.RunSpecRead
/-! # DispatchRunCliRead: what `lung-dispatch run SPEC.json` decides before and after it supervises (decision 0042; roadmap section 3, decision 0047)

`Lung.DispatchRunCli.main` used to parse the spec text itself, pick the summary file a second time out of the same text, and hold the words and exit codes of its refusals. Those are decisions, so they live here as pure functions
and the CLI is a sequence of effects: read the file, `readText`, remove the summary, supervise, test the summary, print what this module says and exit with the code it says.

* **One decode of the text.** `readText` is the JSON grammar then `ofJson` (`RunSpecRead.read` with the refusal as words); a text that is not JSON is refused with the parser's own words (`readText_notJson`), a spec that does not decode with the refusal's (`readText_refused`), and one that
  decodes is returned exactly as `read` decodes it (`readText_decoded`). The summary file is the decoded spec's own `summaryFile`, never a second reading of the text.
* **The exit codes** are `exitClosed` (0) when the run closed and `exitRefused` (2) for a path that cannot be read, a spec that does not decode or a call with the wrong arguments; they differ (`exit_distinct`).
* **The words** the CLI prints (`unreadable`, `refused`, `usage`, `endedWithout`) are fixed here, once.

Not proved: that the CLI performs the effects in this order (the suite `Lung.DispatchRunCliCheck` runs it against fake workers), nor that `LeanJson.Compat.Json.parse` reads JSON as the grammar says (the library's own contract). -/
namespace LungSpec.DispatchRunCliRead
open LeanJson.Compat

/-- Exit code: the run closed. -/
def exitClosed : UInt32 := 0

/-- Exit code: a path that cannot be read, a spec that does not decode, or the wrong arguments. -/
def exitRefused : UInt32 := 2

/-- A parsed spec, decoded: the refusal's words when it does not decode. -/
def ofJson (j : Json) : Except String RunSpecRead.RunSpec :=
  match RunSpecRead.read (JsonBridge.toLean j) with
  | .error r => .error r.text
  | .ok d => .ok d

/-- **The decode of the spec's text.** The parser's own words for a text that is not JSON; the refusal's words for a spec that does not decode. -/
def readText (text : String) : Except String RunSpecRead.RunSpec :=
  match Json.parse text with
  | .error why => .error why
  | .ok j => ofJson j

/-- What the CLI prints when the spec file cannot be read. -/
def unreadable (path : String) : String := s!"dispatch: cannot read {path}"

/-- What the CLI prints when the spec is refused. -/
def refused (why : String) : String := s!"dispatch: {why}"

/-- What the CLI prints for the wrong arguments. -/
def usage : String := "usage: lung-dispatch run SPEC.json"

/-- What the CLI prints when the run ended without a finish (no summary was written): the item, its delivery and where the typed report should have been. -/
def endedWithout (msg gen : Nat) (reportFile : String) : String :=
  s!"dispatch: the run ended without finishing item {msg} (delivery {gen}): its worker left no typed report at {reportFile}, or was stopped or past the deadline; nothing was finished and the lease will lapse"

/-! ## What is proved -/

/-- A text that is not JSON is refused with the parser's words. -/
theorem readText_notJson (text e : String) (h : Json.parse text = .error e) : readText text = .error e := by
  simp [readText, h]

/-- A spec that does not decode is refused with the refusal's words. -/
theorem readText_refused (text : String) (j : Json) (r : RunSpecRead.Refusal) (hp : Json.parse text = .ok j) (hr : RunSpecRead.read (JsonBridge.toLean j) = .error r) :
    readText text = .error r.text := by
  simp [readText, ofJson, hp, hr]

/-- A spec that decodes is returned exactly as `read` decodes it. -/
theorem readText_decoded (text : String) (j : Json) (d : RunSpecRead.RunSpec) (hp : Json.parse text = .ok j) (hr : RunSpecRead.read (JsonBridge.toLean j) = .ok d) :
    readText text = .ok d := by
  simp [readText, ofJson, hp, hr]

/-- Closing and refusing are different exits. -/
theorem exit_distinct : exitClosed ≠ exitRefused := by decide

/-- The refusal of a missing field reaches the CLI as the words of `Refusal.text`, behind `dispatch: `. -/
theorem refused_missing (k : String) : refused (RunSpecRead.Refusal.missing k).text = s!"dispatch: the run spec has no {k}" := rfl

/-! ### Non-vacuity -/

/-- A complete spec decodes, and its summary file is its own. -/
example : ((ofJson (JsonBridge.ofLean RunSpecRead.sample)).toOption.map (·.summaryFile) == some "/tmp/s") = true := by decide +kernel

/-- A spec without the worker is refused with the refusal's words. -/
example : (match ofJson (Json.mkObj []) with | .error w => w == "the run spec has no worker" | .ok _ => false) = true := by decide +kernel

example : endedWithout 7 2 "/r" = "dispatch: the run ended without finishing item 7 (delivery 2): its worker left no typed report at /r, or was stopped or past the deadline; nothing was finished and the lease will lapse" := by decide +kernel

example : unreadable "p" = "dispatch: cannot read p" := by decide +kernel

end LungSpec.DispatchRunCliRead
