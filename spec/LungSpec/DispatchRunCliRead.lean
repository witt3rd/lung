import LeanJson.Compat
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
  match RunSpecRead.read j with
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

/-- The CLI arguments, read: a single spec path, or the usage message. -/
def specPathOf : List String → Except String String
  | [path] => .ok path
  | _ => .error usage

/-- The spec file's text, read: an unreadable file is refused with `unreadable`, a non-JSON or ill-typed spec with `refused`, and a valid spec is returned. -/
def readFileResult (path : String) (text? : Option String) : Except String RunSpecRead.RunSpec :=
  match text? with
  | none => .error (unreadable path)
  | some text =>
    match readText text with
    | .error why => .error (refused why)
    | .ok d => .ok d

/-- What the CLI prints and exits with after `supervise` returns, from whether the summary file exists. -/
def afterSupervise (d : RunSpecRead.RunSpec) (summaryExists : Bool) : Option String × UInt32 :=
  (if summaryExists then none else some (endedWithout d.msg d.gen d.worker.reportFile), exitClosed)

/-- The JSON line body passed to `finish` and written to `summaryFile`. -/
def finishBody (d : RunSpecRead.RunSpec) (r : VbmDispatcher.Report) (tj : Option Json) (wall : Nat) : String :=
  (RunSpecRead.eventOf d.base r tj wall).compress

/-- The line written to `summaryFile` on finish. -/
def summaryLine (body : String) : String :=
  body ++ "\n"

/-! ## What is proved -/

/-- A text that is not JSON is refused with the parser's words. -/
theorem readText_notJson (text e : String) (h : Json.parse text = .error e) : readText text = .error e := by
  simp [readText, h]

/-- A spec that does not decode is refused with the refusal's words. -/
theorem readText_refused (text : String) (j : Json) (r : RunSpecRead.Refusal) (hp : Json.parse text = .ok j) (hr : RunSpecRead.read j = .error r) :
    readText text = .error r.text := by
  simp [readText, ofJson, hp, hr]

/-- A spec that decodes is returned exactly as `read` decodes it. -/
theorem readText_decoded (text : String) (j : Json) (d : RunSpecRead.RunSpec) (hp : Json.parse text = .ok j) (hr : RunSpecRead.read j = .ok d) :
    readText text = .ok d := by
  simp [readText, ofJson, hp, hr]

/-- Closing and refusing are different exits. -/
theorem exit_distinct : exitClosed ≠ exitRefused := by decide

/-- The refusal of a missing field reaches the CLI as the words of `Refusal.text`, behind `dispatch: `. -/
theorem refused_missing (k : String) : refused (RunSpecRead.Refusal.missing k).text = s!"dispatch: the run spec has no {k}" := rfl

/-- A single CLI argument selects that path. -/
theorem specPathOf_one (path : String) : specPathOf [path] = .ok path := rfl

/-- Zero or two+ CLI arguments are refused with `usage`. -/
theorem specPathOf_empty : specPathOf [] = .error usage := rfl

theorem specPathOf_two (a b : String) (rest : List String) : specPathOf (a :: b :: rest) = .error usage := rfl

/-- An unreadable spec file is refused with `unreadable path`. -/
theorem readFileResult_none (path : String) : readFileResult path none = .error (unreadable path) := rfl

/-- A spec file whose text fails `readText` is refused with `refused why`. -/
theorem readFileResult_err (path text why : String) (h : readText text = .error why) :
    readFileResult path (some text) = .error (refused why) := by
  simp [readFileResult, h]

/-- A spec file whose text decodes returns the decoded `RunSpec`. -/
theorem readFileResult_ok (path text : String) (d : RunSpecRead.RunSpec) (h : readText text = .ok d) :
    readFileResult path (some text) = .ok d := by
  simp [readFileResult, h]

/-- When the summary file exists after `supervise`, nothing is printed and the exit is `exitClosed`. -/
theorem afterSupervise_exists (d : RunSpecRead.RunSpec) :
    afterSupervise d true = (none, exitClosed) := rfl

/-- When the summary file is absent after `supervise`, `endedWithout` is printed and the exit is `exitClosed`. -/
theorem afterSupervise_missing (d : RunSpecRead.RunSpec) :
    afterSupervise d false = (some (endedWithout d.msg d.gen d.worker.reportFile), exitClosed) := rfl

/-- `finishBody` compresses `RunSpecRead.eventOf d.base r tj wall`. -/
theorem finishBody_eq (d : RunSpecRead.RunSpec) (r : VbmDispatcher.Report) (tj : Option Json) (wall : Nat) :
    finishBody d r tj wall = (RunSpecRead.eventOf d.base r tj wall).compress := rfl

/-- `summaryLine` appends one newline to the finish body. -/
theorem summaryLine_eq (body : String) : summaryLine body = body ++ "\n" := rfl

/-! ### Non-vacuity -/

/-- A complete spec decodes, and its summary file is its own. -/
example : ((ofJson RunSpecRead.sample).toOption.map (·.summaryFile) == some "/tmp/s") = true := by decide +kernel

/-- A spec without the worker is refused with the refusal's words. -/
example : (match ofJson (Json.mkObj []) with | .error w => w == "the run spec has no worker" | .ok _ => false) = true := by decide +kernel

example : endedWithout 7 2 "/r" = "dispatch: the run ended without finishing item 7 (delivery 2): its worker left no typed report at /r, or was stopped or past the deadline; nothing was finished and the lease will lapse" := by decide +kernel

example : unreadable "p" = "dispatch: cannot read p" := by decide +kernel

end LungSpec.DispatchRunCliRead
