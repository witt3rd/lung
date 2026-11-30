import Lean.Data.Json
import LungSpec.JsonBridge
import LungSpec.ReviewWire
import LungSpec.Stored
import LungSpec.Codec
import LungSpec.Outcome
/-! # The reviewer's typed result: the `report_findings` tool and the reader of its call (decision 0031)

A reviewer is an ordinary lung agent (0031, 0006): a profile whose tools are the solo coder's plus one, `report_findings`, and whose run ends when it
calls it. The call's arguments ARE a `ReviewWire` review (`LungSpec.ReviewWire`: the landed contract — `Finding`, `Review`, `Verdict`, `decode`,
`verdict`, `schema`); this module adds only what the tool and its reader need, and never restates the wire:

* **The declaration** (`schema`): a function tool whose `parameters` ARE `ReviewWire.schema` (`schema_parameters`), so the shape the model is sent and the
  shape `decode` reads cannot drift apart.
* **When a call is valid** (`validArgs`: the arguments parse as JSON and `decode` accepts them; `validJson` for a port, which is handed the parsed
  arguments), and **what the tool answers** (`reportRun`): a valid report runs and ends the run; an invalid one is refused with the reason the wire named
  (`refusalOf`, `refusalText`), tells the reviewer to call again with a corrected report, and the run goes on.
* **The reader** (`putText`, `entryReports`, `reportsOf`, `reportedReview`, `verdictOfJournal`): the review of the **last valid** `report_findings` call
  in a journal, decoded from the assistant envelope the reply stored (`Stored.decodeAssistant`: the entries and the decoder `LungSpec.Outcome.finishOf`
  and `LungSpec.Session` read), and its verdict by `VbmWork.verdict`. A journal that holds no valid report — none at all, or only invalid ones — is
  `unreviewed`: **never** an approval.
* **The line a caller reads** (`verdictLine`): one JSON object, the verdict and the findings, written from the reader, never from prose.

The theorems: (a) an invalid call is refused and is no report (`invalid_refused_no_report`, `reportRun_ran`, witness `witness_refusal`); (b) a journal with
no valid call is `unreviewed` (`no_report_unreviewed`); (c) a journal's verdict is its last valid report's, an earlier one superseded (`verdict_last`,
`superseded_by_later_reports`, witness `witness_superseded`); (d) `validArgs` holds exactly when `decode` is `ok` (`validArgs_iff`); (e) a journal whose
only reports are invalid is `unreviewed` (`only_invalid_unreviewed`, witness `witness_only_invalid`). Each carries a witness that its hypothesis can hold.

What is **not** proved here: that `Json.compress` and `Json.parse` are inverse on text (the toolchain) nor that a stored envelope reads back as the calls it
was written from (`Stored.decodeAssistant_encode`, whose conclusion the witnesses take as a hypothesis, as `Outcome.outcomeOf_record` does); that the handler
puts this tool in the reviewer's profile (`Lung.Roles`; the number both sides compute is `reportNumber_eq`); that a model's structured output honours the
schema it is sent (the provider's contract, `docs/trust-boundary.md`). Pure: no I/O, no heuristic, no word list, no number of our own. -/
open Lean

namespace LungSpec.ReviewTool

open LungSpec (Entry ToolName)
open LungSpec.System (SEvent)

/-- The wire's types under the names this module uses. `LungSpec.Verdict` (in `LungSpec.System`'s scope) is the permission table, `allow`/`deny`: a review's
verdict is always `VbmWork.Verdict` here, so no reader has to guess which one a `.blocked` means. -/
abbrev Review := VbmWork.Review
abbrev Finding := VbmWork.Finding
abbrev DecodeError := VbmWork.DecodeError
abbrev Verdict := VbmWork.Verdict

/-! ## The tool: its name, its place in a reviewer's profile, and its declaration -/

/-- The tool's name: exactly what a reviewer calls, and what the reader looks for in the reply's own envelope. -/
def reportName : String := "report_findings"

/-- The tools of a reviewer's profile, in the order the request declares them: the solo coder's `python` and `recall` (every agent has them), then
`report_findings` last. -/
def reviewerTools : List String := ["python", "recall", reportName]

/-- The number of `report_findings` in a reviewer's profile: its place in `reviewerTools`, counted from one. -/
def reportNumber : ToolName := reviewerTools.length

/-- **`report_findings` is tool 3 of a reviewer's profile**: the third of `python`, `recall`, the report, counted from one. This is the number the reader
expects the driver to have given it; the driver computes it as the base tools' count plus one (`LungSpec.ReviewTool.endSlot`), and `toolsFor_third` says the
list it fills puts the report there. -/
theorem reportNumber_eq : reportNumber = 3 := rfl

/-- Its slot, counted from zero, as the ports are (`LungSpec.InterpPlan.toolSlot`): the third port of the profile. -/
def reportSlot : Nat := reportNumber - 1

/-- **The slot of `report_findings` is 2.** -/
theorem reportSlot_eq : reportSlot = 2 := rfl

/-- What the model is told the tool is for: report every finding; `fix` only for something wrong in a way that matters, `note` for the rest; an empty list
when there is nothing wrong; call it once, last. -/
def description : String :=
  "Report your findings on the change; the run ends with this call. Report EVERY finding you have. Severity `fix` only for something wrong in a way that matters (a claim, theorem or definition that is false; a name or docstring that claims more than the statement says; a hypothesis that cannot be met; a rule the code contradicts); `note` for everything else (wording, a missing explanation, a weaker claim). " ++
  "An empty findings list means there is nothing wrong. Each finding gives the `declaration` it is about, its `severity` and `why`. Call it ONCE and LAST: it ends the run, and plain text does not."

/-- The keys of the declaration's function object. -/
def functionKeys : List String := ["name", "description", "parameters"]

/-- The function object of the declaration: the tool's name, its description, and the wire's schema as its parameters. -/
def functionObj : Json := Json.mkObj [("name", reportName), ("description", description), ("parameters", JsonBridge.toLean ReviewWire.schema)]

/-- The tool's declaration: a function tool whose parameters ARE the wire's schema. -/
def schema : Json := Json.mkObj [("type", "function"), ("function", functionObj)]

/-- **The declaration's parameters are the wire's schema**: the same value, not a copy, so the shape the model is sent and the shape `decode` accepts cannot
drift apart. -/
theorem schema_parameters : functionObj.getObjVal? "parameters" = .ok (JsonBridge.toLean ReviewWire.schema) :=
  LungSpec.LeanRecords.mkObj_get _ functionKeys rfl (by decide) (by simp)

/-- **The declaration names `report_findings`**: the name the reader looks for is the name the model is given. -/
theorem schema_name : functionObj.getObjVal? "name" = .ok (Json.str reportName) :=
  LungSpec.LeanRecords.mkObj_get _ functionKeys rfl (by decide) (by simp)

/-! ## The arguments: what a call says, and whether it is a report -/

/-- The arguments of a call, as JSON: `none` when they are no JSON at all. -/
def argsJson (args : String) : Option Json := (Json.parse args).toOption

/-- The arguments, as JSON, when the parser read them. -/
theorem argsJson_eq {args : String} {j : Json} (h : Json.parse args = .ok j) : argsJson args = some j := by
  unfold argsJson; rw [h]; rfl

/-- The review a call's arguments hold: `none` when they are no JSON, or when `decode` refuses them. -/
def argsReview (args : String) : Option VbmWork.Review := (argsJson args).bind fun j => (ReviewWire.decode (JsonBridge.ofLean j)).toOption

/-- The tool's verdict on a value that is already JSON: a port is handed the parsed arguments, so this is `validArgs` after the parse. -/
def validJson (j : Json) : Bool := (ReviewWire.decode (JsonBridge.ofLean j)).toOption.isSome

/-- **The tool's validity over the arguments as the model sent them**: they parse as JSON and `decode` accepts them. -/
def validArgs (args : String) : Bool := (argsReview args).isSome

/-- **A call is valid exactly when its arguments hold a review.** -/
theorem validArgs_iff_argsReview (args : String) : validArgs args = true ↔ ∃ r, argsReview args = some r := by
  unfold validArgs
  cases argsReview args <;> simp

/-- A value the wire accepts is exactly a value `decode` answers `ok` for. -/
theorem validJson_iff (j : Json) : validJson j = true ↔ ∃ r, ReviewWire.decode (JsonBridge.ofLean j) = .ok r := by
  unfold validJson
  cases ReviewWire.decode (JsonBridge.ofLean j) <;> simp [Except.toOption]

/-- A value the wire rejected is not valid. -/
theorem validJson_false_of_error {j : Json} {e : VbmWork.DecodeError} (h : ReviewWire.decode (JsonBridge.ofLean j) = .error e) : validJson j = false := by
  unfold validJson; rw [h]; rfl

/-- **(d) `validArgs` holds exactly when `decode` is `ok`**: the arguments parse to a value, and `decode` answers a review for that value. A `DecodeError` is
never "almost a report", and a text that is no JSON is never one either. -/
theorem validArgs_iff (args : String) : validArgs args = true ↔ ∃ j, Json.parse args = .ok j ∧ ∃ r, ReviewWire.decode (JsonBridge.ofLean j) = .ok r := by
  unfold validArgs argsReview argsJson
  cases hp : Json.parse args with
  | error e => simp [Except.toOption]
  | ok j =>
    simp only [Except.toOption]
    cases hd : ReviewWire.decode (JsonBridge.ofLean j) <;> simp [hd]

/-- **(d) over the parsed value** (the form a port uses): on the value the parser read, `validArgs` is the wire's own verdict. -/
theorem validArgs_of_parse {args : String} {j : Json} (h : Json.parse args = .ok j) : validArgs args = validJson j := by
  unfold validArgs argsReview argsJson validJson
  rw [h]
  rfl

/-- An invalid call holds no review. -/
theorem invalid_not_a_report {args : String} (h : validArgs args = false) : argsReview args = none := by
  cases hr : argsReview args with
  | none => rfl
  | some r => rw [(validArgs_iff_argsReview args).mpr ⟨r, hr⟩] at h; exact absurd h (by simp)

/-! ## What the tool answers -/

/-- Why an argument text is not a report: the wire's own `DecodeError` (its `detail` is the reason, by constructor), or `notObject` when the arguments are no
JSON at all. `none` when they are a review. -/
def refusalOf (args : String) : Option VbmWork.DecodeError :=
  match argsJson args with
  | none => some ReviewWire.DecodeError.notObject
  | some j => match ReviewWire.decode (JsonBridge.ofLean j) with
    | .ok _ => none
    | .error e => some e

/-- The refusal of a value the wire rejected is the wire's own reason. -/
theorem refusalOf_of_error {args : String} {j : Json} {e : VbmWork.DecodeError}
    (hj : argsJson args = some j) (hd : ReviewWire.decode (JsonBridge.ofLean j) = .error e) : refusalOf args = some e := by
  unfold refusalOf; rw [hj]; simp [hd]

/-- The words an invalid call is answered with: the reason the wire named, and what to do about it. -/
def refusalText (e : VbmWork.DecodeError) : String :=
  "[report_findings refused: " ++ e.detail ++ ". Call it again with a corrected report: {\"findings\":[{\"declaration\":\"...\",\"severity\":\"fix\" or \"note\",\"why\":\"...\"}]}. Nothing was recorded, and the run goes on.]"

/-- **The refusal names the reason the wire gave, word for word.** -/
theorem refusalText_names (e : VbmWork.DecodeError) : ∃ a b : String, refusalText e = a ++ e.detail ++ b :=
  ⟨"[report_findings refused: ",
   ". Call it again with a corrected report: {\"findings\":[{\"declaration\":\"...\",\"severity\":\"fix\" or \"note\",\"why\":\"...\"}]}. Nothing was recorded, and the run goes on.]",
   by simp [refusalText, String.append_assoc]⟩

/-- The words a valid report is answered with: how many findings were recorded (the run is over; this is what the call's result says). -/
def recordedText (r : VbmWork.Review) : String := "[review recorded: " ++ toString r.length ++ " finding(s); the run ends]"

/-- **What `report_findings` does when called**: it runs and ends the run iff its arguments are a review, and says how many findings were recorded; otherwise
it is refused with the reason and the run goes on, so the reviewer can correct the report. -/
def reportRun (args : String) : Bool × String :=
  match argsReview args with
  | some r => (true, recordedText r)
  | none => (false, refusalText ((refusalOf args).getD ReviewWire.DecodeError.notObject))

/-- **(a), the run's side: an invalid call is refused** — the tool does not run. Whether that leaves the run going is the machine's rule (`Turn.endsRun` ends a
run on a successful call of the profile's end tool); this says the call is not a success. (What the model is told is `reportRun_invalid_text`.) -/
theorem reportRun_invalid {args : String} (h : argsReview args = none) : (reportRun args).1 = false := by
  unfold reportRun; rw [h]

/-- **An invalid call's answer is the refusal of its reason** (what the model is told, by the constructor the wire gave). -/
theorem reportRun_invalid_text {args : String} (h : argsReview args = none) {e : VbmWork.DecodeError} (he : refusalOf args = some e) :
    reportRun args = (false, refusalText e) := by
  unfold reportRun; rw [h]; simp [he]

/-- **The tool ran exactly when the arguments are a report**: the answer and the validity are one decision, not two. -/
theorem reportRun_ran (args : String) : (reportRun args).1 = validArgs args := by
  unfold reportRun validArgs
  cases argsReview args <;> rfl

/-- **(a) An invalid call is refused and is no report**: it does not run, and nothing of it is left to read. -/
theorem invalid_refused_no_report {args : String} (h : argsReview args = none) :
    (reportRun args).1 = false ∧ argsReview args = none := ⟨reportRun_invalid h, h⟩

/-! ## The reader: a journal's stored texts, its replies, and the reports they hold -/

/-- The text a journal's `put` records hold under a handle (`none`: no such record). A handle is written once (`LungSpec.Rebuild.rebuildBody` refuses a gap
or a repeat), so the first record with that handle is the one. -/
def putText (es : List Entry) (h : Nat) : Option String :=
  es.findSome? fun e => match e with
    | .put h' t => if h' = h then some t else none
    | _ => none

/-- A `put` record names its text. -/
theorem putText_single_put (h : Nat) (t : String) : putText [Entry.put h t] h = some t := by
  unfold putText; simp

/-- **A journal's stored texts are the ones it held, then the appended part's.** -/
theorem putText_append {es extra : List Entry} {h : Nat} :
    putText (es ++ extra) h = (putText es h).or (putText extra h) := by
  unfold putText; rw [List.findSome?_append]

/-- A stored text an appended journal holds, it held before. -/
theorem putText_append_of_some {es extra : List Entry} {h : Nat} {t : String} (hs : putText es h = some t) :
    putText (es ++ extra) h = some t := by
  rw [putText_append, hs]; rfl

/-- A record appended under another handle does not move this one. -/
theorem putText_append_other {es : List Entry} (h : Nat) (t : String) {h' : Nat} (hne : h' ≠ h) :
    putText (es ++ [Entry.put h t]) h' = putText es h' := by
  rw [show putText (es ++ [Entry.put h t]) h' = (putText es h').or (putText [Entry.put h t] h') from by
    unfold putText; rw [List.findSome?_append]]
  have hz : putText [Entry.put h t] h' = none := by
    simp [putText, Ne.symm hne]
  rw [hz]
  cases putText es h' <;> rfl

/-- A journal that knows the texts its replies name: every reply event's payload handle has a `put` record in the same journal (what the writer does: the
text is written before anything names it). -/
def knowsTexts (es : List Entry) : Prop :=
  ∀ h n u cs tr src, Entry.ev (SEvent.llmReply (.ref h n) u cs tr) src ∈ es → (putText es h).isSome = true

/-- **One call of a reply, as the run recorded it**: the call the model made (in the reply's envelope: its `name` and the `args` exactly as sent) and the
call the machine recorded for it (the number of the tool it named in the run's own tool list, and the handle its arguments were stored under, or `0` when
the machine refused them). The machine's record is the typed fact; the envelope is where the call's words are. -/
abbrev ReplyCall := Stored.Call × Option ToolCall

/-- **A call is a report of this run**: it names `report_findings` AND the machine recorded it with a tool number other than 0 — that is, the run's profile
really had that tool (`LungSpec.Reply.toolNumber` is 0 for a name the list does not hold). The model's words alone are never enough: a run whose profile had
no `report_findings` cannot report (decision 0031: the harness reads a call it made, not a string the model wrote). -/
def isReport (p : ReplyCall) : Bool :=
  (p.1.name == reportName) && (match p.2 with | some t => t.tool != 0 | none => false)

/-- The valid reports one reply holds: the reports among its calls, in the order the model made them, each read by the wire (`argsReview`). A call to another
tool is not a report, whatever its arguments say, and a call the machine did not record as this run's tool is not one either (`isReport`). -/
def reportsIn (pairs : List ReplyCall) : List Review :=
  pairs.filterMap fun p => if isReport p then argsReview p.1.args else none

/-- **A call the machine recorded with tool number 0 is no report**, whatever its arguments hold. (0 is what `LungSpec.Reply.toolNumber` gives a name the
run's tool list did not hold, so such a call names no tool of the run.) -/
theorem not_report_of_tool_zero {c : Stored.Call} {t : ToolCall} (ht : t.tool = 0) : isReport (c, some t) = false := by
  unfold isReport; simp [ht]

/-- **A report's call had the run's tool**: `isReport` is true only when the machine recorded a call with a tool number other than 0. -/
theorem isReport_tool {c : Stored.Call} {m : Option ToolCall} (h : isReport (c, m) = true) :
    ∃ t, m = some t ∧ t.tool ≠ 0 := by
  unfold isReport at h
  have h2 := (Bool.and_eq_true_iff.mp h).2
  cases m with
  | none => simp at h2
  | some t => exact ⟨t, rfl, by simpa using h2⟩

/-- **The reports one journal entry holds**: the valid `report_findings` calls of the assistant envelope its payload handle names
(`Stored.decodeAssistant`), each paired with the call the machine recorded at the same place (`cs[i]?`: the tool number it named in the run's own tool
list), so that only calls the run's profile had count (`isReport`). Nothing from any other record, and nothing from a text that is no envelope: no word of
the model's prose is read at all. -/
def entryReports (es : List Entry) (e : Entry) : List Review :=
  match e with
    | .ev (.llmReply (.ref h _) _ cs _) _ =>
      match (putText es h).bind Stored.decodeAssistant with
      | some d => reportsIn (d.2.toList.mapIdx fun i c => (c, cs[i]?))
      | none => []
    | _ => []

/-- A `put` record holds no report. -/
theorem entryReports_put (es : List Entry) (h : Nat) (t : String) : entryReports es (Entry.put h t) = [] := rfl

/-- A header holds no report. -/
theorem entryReports_header (es : List Entry) (t : String) : entryReports es (Entry.header t) = [] := rfl

/-- A queue record holds no report. -/
theorem entryReports_record (es : List Entry) (k j : String) : entryReports es (Entry.record k j) = [] := rfl

/-- A reply event's reports are the ones of the envelope its handle names, paired with the calls the machine recorded. -/
theorem entryReports_reply (es : List Entry) (h n u : Nat) (cs : List ToolCall) (tr : Bool) (src : Option String) :
    entryReports es (Entry.ev (.llmReply (.ref h n) u cs tr) src) =
      (match (putText es h).bind Stored.decodeAssistant with
        | some d => reportsIn (d.2.toList.mapIdx fun i c => (c, cs[i]?))
        | none => []) := rfl

/-- **The reports a journal holds, in the order they were made.** -/
def reportsOf (es : List Entry) : List Review := es.flatMap (entryReports es)

/-- **The review a journal records**: the review of the LAST valid `report_findings` call in it; `none` when it holds no valid one (no call at all, no call
the run's profile had the tool for, or only invalid ones). -/
def reportedReview (es : List Entry) : Option Review := (reportsOf es).getLast?

/-- The verdict of a list of reports: the last one's (`VbmWork.verdict`: `blocked` iff a finding is a `fix`, `notes` iff there are findings and none is,
`clean` iff the list is empty); `unreviewed` when the list is empty — never an approval. -/
def verdictOfReports (rs : List Review) : VbmWork.Verdict :=
  match rs.getLast? with
  | none => .unreviewed
  | some r => VbmWork.verdict r

/-- **The verdict of a journal**: the verdict of the reviews it records, in the order they were made, and `unreviewed` when it records none. -/
def verdictOfJournal (es : List Entry) : VbmWork.Verdict := verdictOfReports (reportsOf es)

/-- A journal's verdict is its reports', in the order they were made. -/
theorem verdictOfJournal_eq (es : List Entry) : verdictOfJournal es = verdictOfReports (reportsOf es) := rfl

/-- **(b) With no valid call the verdict is `unreviewed`**: a reviewer that reported nothing is an error, never an approval. -/
theorem no_report_unreviewed {es : List Entry} (h : reportedReview es = none) : verdictOfJournal es = VbmWork.Verdict.unreviewed := by
  unfold reportedReview at h
  unfold verdictOfJournal verdictOfReports
  rw [h]

/-- **(c) A journal's verdict is its LAST valid report's.** Whenever the reports a journal holds end with `r`, its verdict is `r`'s verdict: whatever it
reported before, that is superseded. -/
theorem verdict_last {es : List Entry} {rs : List Review} {r : Review} (h : reportsOf es = rs ++ [r]) :
    verdictOfJournal es = VbmWork.verdict r := by
  unfold verdictOfJournal verdictOfReports
  rw [h]
  simp

/-- **An appended non-empty list of reports keeps only its own last.** -/
theorem verdictOfReports_append_of_ne {rs rs' rs2 : List Review} (h : rs2 ≠ []) :
    verdictOfReports (rs ++ rs2) = verdictOfReports (rs' ++ rs2) := by
  unfold verdictOfReports
  rw [List.getLast?_append, List.getLast?_append]
  cases h2 : rs2.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h2) h
  | some x => rfl

/-- **(c) An earlier report is superseded**: two journals whose reports are extended by the same non-empty list of reports have one verdict — what they
reported before it leaves no trace. -/
theorem superseded_by_later_reports {es es' : List Entry} {rs rs' rs2 : List Review}
    (h : reportsOf es = rs ++ rs2) (h' : reportsOf es' = rs' ++ rs2) (h2 : rs2 ≠ []) :
    verdictOfJournal es = verdictOfJournal es' := by
  unfold verdictOfJournal
  rw [h, h', verdictOfReports_append_of_ne h2]

/-- **(c) An earlier report is superseded, as one fact**: two journals whose reports end with the same `r` have one verdict. -/
theorem earlier_report_superseded {es es' : List Entry} {rs rs' : List Review} {r : Review}
    (h : reportsOf es = rs ++ [r]) (h' : reportsOf es' = rs' ++ [r]) : verdictOfJournal es = verdictOfJournal es' := by
  rw [verdict_last h, verdict_last h']

/-! ### (e) A journal that reported nothing valid -/

/-- **(e) A journal whose only reports are invalid is `unreviewed`**: when no entry of it holds a valid report (a call of the run's report tool whose
arguments the wire decodes), it records no report at all — not `clean`, not `blocked`, not `notes`. -/
theorem only_invalid_unreviewed (es : List Entry) (h : ∀ e ∈ es, entryReports es e = []) :
    verdictOfJournal es = VbmWork.Verdict.unreviewed := by
  have hnil : reportsOf es = [] := by
    unfold reportsOf
    rw [List.flatMap_eq_nil_iff]
    exact h
  exact no_report_unreviewed (by unfold reportedReview; rw [hnil]; rfl)

/-! ### Reading a journal left to right: one more reply adds it after the ones it had -/

/-- Two lists mapped the same way, entry for entry, are one. -/
theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: t, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), flatMap_congr' (fun b hb => h b (by simp [hb]))]

/-- The machine's calls of a reply as the reader pairs them: one per call the model made, in its order (the writer's numbering:
`LungSpec.Reply.replyCalls` is `mapIdx` over the reply's calls). -/
def machineCalls (h : Nat) (calls : Array Stored.Call) : List ToolCall :=
  calls.toList.mapIdx fun i _ => ⟨i + 1, reportNumber, h⟩

/-- A reply as the writer records it: its stored envelope under handle `h`, then the reply event that names it, with the calls the machine recorded — the
report tool's number and that handle, one per call (which is what a run whose profile has the tool records; a run without it records tool numbers of other
tools, and then `isReport` is false). -/
def replyEntry (h : Nat) (content : String) (calls : Array Stored.Call) : List Entry :=
  [Entry.put h (Stored.encodeAssistant content calls),
   Entry.ev (.llmReply (.ref h 0) 0 (machineCalls h calls) false) none]

/-- **The envelope a reply appended under a fresh handle is found through that handle.** -/
theorem putText_replyEntry (es : List Entry) (h : Nat) (content : String) (calls : Array Stored.Call)
    (hfresh : putText es h = none) :
    putText (es ++ replyEntry h content calls) h = some (Stored.encodeAssistant content calls) := by
  have hext : es ++ replyEntry h content calls =
      (es ++ [Entry.put h (Stored.encodeAssistant content calls)]) ++
        [Entry.ev (.llmReply (.ref h 0) 0 (machineCalls h calls) false) none] := by
    simp [replyEntry]
  rw [hext, putText_append, putText_append, hfresh, putText_single_put]
  rfl

/-- **An appended reply does not move a handle the journal already had.** -/
theorem putText_replyEntry_other (es : List Entry) (h : Nat) (content : String) (calls : Array Stored.Call)
    {h' : Nat} (hne : h' ≠ h) : putText (es ++ replyEntry h content calls) h' = putText es h' := by
  have hz : putText (replyEntry h content calls) h' = none := by
    unfold putText replyEntry
    simp only [List.findSome?_cons, List.findSome?_nil]
    rw [ite_eq_right (show ¬ (h = h') from fun hh => hne hh.symm)]
  rw [putText_append, hz]
  cases putText es h' <;> rfl

/-- **An entry appended after the journal gives the reports it gave before**: an entry's reports are read from the texts the journal holds, and a journal
that knows its own keeps them. -/
theorem entryReports_same (es : List Entry) (h : Nat) (content : String) (calls : Array Stored.Call)
    (hknows : knowsTexts es) (hfresh : putText es h = none) :
    ∀ x ∈ es, entryReports (es ++ replyEntry h content calls) x = entryReports es x := by
  intro x hx
  match x with
  | .put h' t => exact entryReports_put _ _ _
  | .header t => exact entryReports_header _ _
  | .record k j => exact entryReports_record _ _ _
  | .ev e src =>
    match e with
    | .llmReply (.ref h' n) u cs tr =>
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hknows h' n u cs tr src hx)
      have hne : h' ≠ h := by intro he; rw [he, hfresh] at ht; exact absurd ht (by simp)
      rw [entryReports_reply, entryReports_reply, putText_replyEntry_other es h content calls hne, ht]
    | .llmReply (.failure k) u cs tr => rfl
    | .deliver ch env => rfl
    | .llmFailed f => rfl
    | .toolDone r hd n => rfl
    | .memoryReply k hd n => rfl
    | .tick n => rfl
    | .gateDone b hd n => rfl
    | .cancel => rfl

/-- **A journal's reports after one more reply**: the reports it had, then that reply's — so a later report comes after every earlier one, whatever handles
the earlier ones used (a later `put` never hides an earlier reply). -/
theorem reportsOf_append_reply (es : List Entry) (h : Nat) (content : String) (calls : Array Stored.Call)
    (hknows : knowsTexts es) (hfresh : putText es h = none)
    (hd : Stored.decodeAssistant (Stored.encodeAssistant content calls) = some (content, calls)) :
    reportsOf (es ++ replyEntry h content calls) =
      reportsOf es ++ reportsIn (calls.toList.mapIdx fun i c => (c, (machineCalls h calls)[i]?)) := by
  have hnew := putText_replyEntry es h content calls hfresh
  have hsame := entryReports_same es h content calls hknows hfresh
  have hput : entryReports (es ++ replyEntry h content calls) (Entry.put h (Stored.encodeAssistant content calls)) = []
    := entryReports_put _ _ _
  have hreply : entryReports (es ++ replyEntry h content calls)
      (Entry.ev (.llmReply (.ref h 0) 0 (machineCalls h calls) false) none)
      = reportsIn (calls.toList.mapIdx fun i c => (c, (machineCalls h calls)[i]?)) := by
    rw [entryReports_reply]
    simp only [hnew, Option.bind_some, hd]
  have hstep : (replyEntry h content calls).flatMap (entryReports (es ++ replyEntry h content calls))
      = reportsIn (calls.toList.mapIdx fun i c => (c, (machineCalls h calls)[i]?)) := by
    show ([Entry.put h (Stored.encodeAssistant content calls),
      Entry.ev (.llmReply (.ref h 0) 0 (machineCalls h calls) false) none] :
        List Entry).flatMap (entryReports (es ++ replyEntry h content calls))
      = reportsIn (calls.toList.mapIdx fun i c => (c, (machineCalls h calls)[i]?))
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, hput, hreply]
    simp
  unfold reportsOf
  rw [List.flatMap_append, flatMap_congr' hsame, hstep]

/-- **A one-reply journal's reports are that reply's.** -/
theorem reportsOf_oneReply (h : Nat) (content : String) (calls : Array Stored.Call)
    (hd : Stored.decodeAssistant (Stored.encodeAssistant content calls) = some (content, calls)) :
    reportsOf (replyEntry h content calls) = reportsIn (calls.toList.mapIdx fun i c => (c, (machineCalls h calls)[i]?)) := by
  have h := reportsOf_append_reply (es := []) h content calls
    (by intro h' n u cs tr src hx; simp at hx) (by simp [putText]) hd
  simp only [List.nil_append] at h
  exact h

/-- **(c) One more reply supersedes everything before it**: two journals that reported differently and are each extended by the same reply whose reports
are not empty have one verdict — what either reported earlier leaves no trace, and `verdict_last` names that verdict. -/
theorem verdict_of_two_replies (es es' : List Entry) (h : Nat) (content : String) (calls : Array Stored.Call)
    (hknows : knowsTexts es) (hfresh : putText es h = none) (hknows' : knowsTexts es') (hfresh' : putText es' h = none)
    (hd : Stored.decodeAssistant (Stored.encodeAssistant content calls) = some (content, calls))
    (hne : reportsIn (calls.toList.mapIdx fun i c => (c, (machineCalls h calls)[i]?)) ≠ []) :
    verdictOfJournal (es ++ replyEntry h content calls) = verdictOfJournal (es' ++ replyEntry h content calls) := by
  rw [verdictOfJournal_eq, reportsOf_append_reply es h content calls hknows hfresh hd,
      verdictOfJournal_eq, reportsOf_append_reply es' h content calls hknows' hfresh' hd]
  exact verdictOfReports_append_of_ne hne

/-! ## The line a caller reads -/

/-- The name a verdict is printed under: the four, each once. -/
def verdictName : VbmWork.Verdict → String
  | .clean => "clean" | .notes => "notes" | .blocked => "blocked" | .unreviewed => "unreviewed"

/-- A finding on the wire, hand built: the object `schema` names, with its severity's own name. -/
def findingJson (f : VbmWork.Finding) : Json := JsonBridge.toLean (ReviewWire.oneJson f.declaration f.severity.name f.why)

/-- A review on the wire (or an empty list): the object `ReviewWire.schema` names. -/
def reviewJsonOf (r : Option VbmWork.Review) : Json := JsonBridge.toLean (ReviewWire.reviewJson ((r.getD []).map (fun f => ReviewWire.oneJson f.declaration f.severity.name f.why)))

/-- The findings field of the line: the findings of the journal's review, as the wire's array, or an empty list when it records none. -/
def findingsJson (es : List Entry) : Json := Json.arr (((reportedReview es).getD []).map findingJson).toArray

/-- **The one JSON line of a journal's verdict**: `{"verdict":"clean|notes|blocked|unreviewed","findings":[...]}`, the findings being the journal's review
(an empty list when there is none: an unreviewed run approves nothing, so it reports nothing). -/
def verdictLine (es : List Entry) : String :=
  (Json.mkObj [("verdict", verdictName (verdictOfJournal es)), ("findings", findingsJson es)]).compress

/-- **The object a journal's line is printed from carries the journal's verdict**: its `verdict` field is `verdictName` of `verdictOfJournal`, which reads the
typed records alone — no word of an agent's is read to find it. (That the line is the compression of this object is `verdictLine`'s definition.) -/
theorem verdictLine_verdict (es : List Entry) :
    (Json.mkObj [("verdict", verdictName (verdictOfJournal es)), ("findings", findingsJson es)]).getObjVal? "verdict" =
      .ok (Json.str (verdictName (verdictOfJournal es))) :=
  LungSpec.LeanRecords.mkObj_get _ ["verdict", "findings"] rfl (by decide) (by simp)

/-- **An unreviewed journal's line says `unreviewed` and reports no finding.** -/
theorem verdictLine_unreviewed {es : List Entry} (h : reportedReview es = none) :
    verdictLine es = (Json.mkObj [("verdict", "unreviewed"), ("findings", Json.arr #[])]).compress := by
  unfold verdictLine findingsJson
  rw [no_report_unreviewed h, h]
  rfl

/-! ## Not vacuous: reports the wire accepts, a candidate it rejects, and the journals that report nothing -/

/-- A report the wire accepts: one `fix`. -/
def fixReport : VbmWork.Review :=
  [⟨"delivery_reopens", .fix, "the docstring says a run end reopens a session; the code never does"⟩]

/-- A report the wire accepts: one `note`. -/
def noteReport : VbmWork.Review := [⟨"verdict_mono_of_add", .note, "the name could say where the order comes from"⟩]

/-- A candidate whose severity is no severity: what an invalid report carries. -/
def badJson : Json := JsonBridge.toLean (ReviewWire.reviewJson [ReviewWire.oneJson "d" "high" "w"])

/-- **The wire's own answer on the three reports and on the candidate it rejects** — computed, so every witness below is about values that exist. -/
theorem witness_values :
    ReviewWire.decode (JsonBridge.ofLean (reviewJsonOf (some fixReport))) = .ok fixReport ∧
      ReviewWire.decode (JsonBridge.ofLean (reviewJsonOf (some noteReport))) = .ok noteReport ∧
      ReviewWire.decode (JsonBridge.ofLean (reviewJsonOf none)) = .ok ([] : VbmWork.Review) ∧
      ReviewWire.decode (JsonBridge.ofLean badJson) = .error ReviewWire.DecodeError.severity :=
  by
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h : (match ReviewWire.decode (JsonBridge.ofLean (reviewJsonOf (some fixReport))) with
          | .ok [f] => f == ⟨"delivery_reopens", .fix, "the docstring says a run end reopens a session; the code never does"⟩
          | _ => false) = true := by decide +kernel
      cases hd : ReviewWire.decode (JsonBridge.ofLean (reviewJsonOf (some fixReport))) with
      | error _ => simp [hd] at h
      | ok xs => cases xs with
        | nil => simp [hd] at h
        | cons f tl => cases tl with
          | cons _ _ => simp [hd] at h
          | nil => simp only [hd, beq_iff_eq] at h; subst h; rfl
    · have h : (match ReviewWire.decode (JsonBridge.ofLean (reviewJsonOf (some noteReport))) with
          | .ok [f] => f == ⟨"verdict_mono_of_add", .note, "the name could say where the order comes from"⟩
          | _ => false) = true := by decide +kernel
      cases hd : ReviewWire.decode (JsonBridge.ofLean (reviewJsonOf (some noteReport))) with
      | error _ => simp [hd] at h
      | ok xs => cases xs with
        | nil => simp [hd] at h
        | cons f tl => cases tl with
          | cons _ _ => simp [hd] at h
          | nil => simp only [hd, beq_iff_eq] at h; subst h; rfl
    · have h : (match ReviewWire.decode (JsonBridge.ofLean (reviewJsonOf none)) with | .ok [] => true | _ => false) = true := by decide +kernel
      cases hd : ReviewWire.decode (JsonBridge.ofLean (reviewJsonOf none)) with
      | error _ => simp [hd] at h
      | ok xs => cases xs with
        | nil => rfl
        | cons _ _ => simp [hd] at h
    · have h : (match ReviewWire.decode (JsonBridge.ofLean badJson) with
          | .error e => e == ReviewWire.DecodeError.severity
          | _ => false) = true := by decide +kernel
      cases hd : ReviewWire.decode (JsonBridge.ofLean badJson) with
      | ok _ => simp [hd] at h
      | error e => simp only [hd, beq_iff_eq] at h; subst h; rfl

/-- **(d)'s hypothesis can hold**: an argument text the parser read as the `fix` report is valid, and one it read as the bad-severity candidate is not —
`validArgs` is neither vacuously true nor vacuously false. -/
theorem witness_validArgs {fixArgs badArgs : String} (hf : Json.parse fixArgs = .ok (reviewJsonOf (some fixReport)))
    (hb : Json.parse badArgs = .ok badJson) : validArgs fixArgs = true ∧ validArgs badArgs = false := by
  refine ⟨?_, ?_⟩
  · rw [validArgs_of_parse hf, validJson_iff]; exact ⟨fixReport, witness_values.1⟩
  · rw [validArgs_of_parse hb]; exact validJson_false_of_error witness_values.2.2.2

/-- A candidate the wire rejects is no report at all. -/
theorem bad_not_a_report {badArgs : String} (hb : Json.parse badArgs = .ok badJson) : argsReview badArgs = none := by
  refine invalid_not_a_report ?_
  rw [validArgs_of_parse hb]
  exact validJson_false_of_error witness_values.2.2.2

/-- **(a)'s hypothesis can hold**: a call whose arguments are the bad-severity candidate is refused, with the wire's own reason (`DecodeError.severity`) in
its answer, and the refusal names it word for word. -/
theorem witness_refusal {badArgs : String} (hb : Json.parse badArgs = .ok badJson) :
    (reportRun badArgs).1 = false ∧ refusalOf badArgs = some ReviewWire.DecodeError.severity ∧
      ∃ a b : String, (reportRun badArgs).2 = a ++ ReviewWire.DecodeError.severity.detail ++ b := by
  have hnr : argsReview badArgs = none := bad_not_a_report hb
  have hro : refusalOf badArgs = some ReviewWire.DecodeError.severity :=
    refusalOf_of_error (argsJson_eq hb) witness_values.2.2.2
  obtain ⟨a, b, hab⟩ := refusalText_names ReviewWire.DecodeError.severity
  exact ⟨reportRun_invalid hnr, hro, ⟨a, b, by rw [reportRun_invalid_text hnr hro, hab]⟩⟩

/-- **(b)'s hypothesis can hold**: the empty journal holds no report, and its verdict is `unreviewed`. -/
theorem witness_empty_journal : reportedReview ([] : List Entry) = none ∧ verdictOfJournal ([] : List Entry) = VbmWork.Verdict.unreviewed :=
  ⟨rfl, rfl⟩

/-- The calls of a reply that reports: the tool's name and the arguments' text, as the driver stores them. -/
def reportCalls (args : String) : Array Stored.Call := #[⟨"call_1_0", reportName, args⟩]

/-- The same reply, paired with the calls the machine records for it (`machineCalls`: the report tool's number, one per call). -/
def reportPairs (args : String) : List ReplyCall :=
  (reportCalls args).toList.mapIdx fun i c => (c, (machineCalls 0 (reportCalls args))[i]?)

/-- **The pair of a one-call reply carries that call and the machine's record of it.** -/
theorem reportPairs_eq (args : String) :
    reportPairs args = [((⟨"call_1_0", reportName, args⟩ : Stored.Call), (some ⟨1, reportNumber, 0⟩ : Option ToolCall))] := by
  unfold reportPairs reportCalls machineCalls
  rfl

/-- **The reports of a one-call reply that names the tool are the review its arguments hold**: the machine recorded the run's report tool for it
(`isReport`), so the wire's own answer on the arguments decides. -/
theorem reportsIn_reportPairs (args : String) : reportsIn (reportPairs args) = (argsReview args).toList := by
  unfold reportsIn
  rw [reportPairs_eq]
  simp only [List.filterMap_cons, List.filterMap_nil]
  have hrep : isReport ((⟨"call_1_0", reportName, args⟩ : Stored.Call), (some ⟨1, reportNumber, 0⟩ : Option ToolCall)) = true := by
    simp [isReport, reportName, reportNumber_eq]
  rw [hrep]
  cases argsReview args <;> simp

/-- Two calls of one reply: a note and then a fix (the shape of a report that supersedes an earlier one). -/
def twoCalls (noteArgs fixArgs : String) : Array Stored.Call :=
  #[⟨"call_1_0", reportName, noteArgs⟩, ⟨"call_1_1", reportName, fixArgs⟩]

/-- The calls of the same reply, held in a journal's past: the same lists, one call per signature. -/
def reportEntries (noteArgs fixArgs : String) : List (Stored.Call) := (twoCalls noteArgs fixArgs).toList

/-- **The machine's record of a two-call reply**: both calls recorded with the report tool's number. -/
theorem machineCalls_twoCalls (noteArgs fixArgs : String) :
    machineCalls 0 (twoCalls noteArgs fixArgs) = [(⟨1, reportNumber, 0⟩ : ToolCall), ⟨2, reportNumber, 0⟩] := by
  unfold machineCalls twoCalls
  rfl

/-- **Both calls of a two-call reply that name the tool are reports**: their arguments decoded, in the order they were made. -/
theorem reportsIn_twoCalls {noteArgs fixArgs : String} (hn : argsReview noteArgs = some noteReport)
    (hf : argsReview fixArgs = some fixReport) :
    reportsIn ((twoCalls noteArgs fixArgs).toList.mapIdx fun i c => (c, (machineCalls 0 (twoCalls noteArgs fixArgs))[i]?))
      = [noteReport, fixReport] := by
  rw [machineCalls_twoCalls]
  unfold reportsIn twoCalls
  simp [isReport, reportName, reportNumber_eq, hn, hf]

/-- **A call the run recorded with no tool of its profile is no report**, whatever the model's words say: the same envelope and argument text, recorded
with tool number 0 (a name the run's tool list did not hold) — the switch-off case, which must never approve. -/
theorem reportsIn_not_report (args : String) :
    reportsIn [(⟨"call_1_0", reportName, args⟩, (some ⟨1, 0, 0⟩ : Option ToolCall))] = [] := by
  unfold reportsIn
  simp only [List.filterMap_cons, List.filterMap_nil]
  have hrep : isReport ((⟨"call_1_0", reportName, args⟩ : Stored.Call), (some ⟨1, 0, 0⟩ : Option ToolCall)) = false := by
    unfold isReport; simp
  rw [hrep]
  rfl

/-- The machine's calls as a journal records one whose profile had no report tool: a zero tool number (`LungSpec.Reply.toolNumber` of a name the tool list
does not hold). -/
def noToolCalls : List ToolCall := [⟨1, 0, 0⟩]

/-- A reply as a run records one whose profile had no `report_findings`: the same envelope, the machine's call recorded with tool number 0. -/
def unreportedEntry (h : Nat) (content : String) (calls : Array Stored.Call) : List Entry :=
  [Entry.put h (Stored.encodeAssistant content calls),
   Entry.ev (.llmReply (.ref h 0) 0 noToolCalls false) none]

/-- The pairs a journal of one call recorded with no tool gives the reader. -/
theorem pairs_unreported (args : String) :
    ((reportCalls args).toList.mapIdx fun i c => (c, noToolCalls[i]?))
      = [((⟨"call_1_0", reportName, args⟩ : Stored.Call), (some ⟨1, 0, 0⟩ : Option ToolCall))] := by
  unfold reportCalls noToolCalls
  rfl

/-- **A journal of one reply the run had no report tool for records no report**, so its verdict is `unreviewed`: the words are there, the tool was not. -/
theorem witness_not_a_report (args : String)
    (hd : Stored.decodeAssistant (Stored.encodeAssistant "" (reportCalls args)) = some ("", reportCalls args)) :
    verdictOfJournal (unreportedEntry 0 "" (reportCalls args)) = VbmWork.Verdict.unreviewed := by
  have hput : putText (unreportedEntry 0 "" (reportCalls args)) 0 = some (Stored.encodeAssistant "" (reportCalls args)) := by
    simp [unreportedEntry, putText]
  refine only_invalid_unreviewed _ ?_
  intro e he
  have hentries : unreportedEntry 0 "" (reportCalls args) =
      [Entry.put 0 (Stored.encodeAssistant "" (reportCalls args)),
       Entry.ev (.llmReply (.ref 0 0) 0 noToolCalls false) none] := by
    unfold unreportedEntry
    rfl
  rw [hentries] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact entryReports_put _ _ _
  · rw [entryReports_reply]
    simp only [hput, Option.bind_some, hd, pairs_unreported, reportsIn_not_report]

/-- **(c)'s hypothesis can hold**: a journal whose reply reported a `note` and then a `fix`, and one whose only reply reported the same `fix`, have ONE
verdict — `blocked`, from the later report — so the earlier `note` left no trace, and a journal of reports does reach a verdict. -/
theorem witness_superseded {noteArgs fixArgs : String}
    (hn : Json.parse noteArgs = .ok (reviewJsonOf (some noteReport)))
    (hf : Json.parse fixArgs = .ok (reviewJsonOf (some fixReport)))
    (hd2 : Stored.decodeAssistant (Stored.encodeAssistant "" (twoCalls noteArgs fixArgs)) = some ("", twoCalls noteArgs fixArgs))
    (hd1 : Stored.decodeAssistant (Stored.encodeAssistant "" (reportCalls fixArgs)) = some ("", reportCalls fixArgs)) :
    verdictOfJournal (replyEntry 0 "" (twoCalls noteArgs fixArgs)) =
        verdictOfJournal (replyEntry 0 "" (reportCalls fixArgs)) ∧
      verdictOfJournal (replyEntry 0 "" (reportCalls fixArgs)) = VbmWork.Verdict.blocked := by
  have hnp : argsReview noteArgs = some noteReport := by
    unfold argsReview; rw [argsJson_eq hn]; simp [Option.bind, witness_values.2.1, Except.toOption]
  have hfp : argsReview fixArgs = some fixReport := by
    unfold argsReview; rw [argsJson_eq hf]; simp [Option.bind, witness_values.1, Except.toOption]
  have h2 : reportsOf (replyEntry 0 "" (twoCalls noteArgs fixArgs)) = [noteReport] ++ [fixReport] := by
    rw [reportsOf_oneReply 0 "" _ hd2, reportsIn_twoCalls hnp hfp]
    rfl
  have h1 : reportsOf (replyEntry 0 "" (reportCalls fixArgs)) = ([] : List Review) ++ [fixReport] := by
    rw [reportsOf_oneReply 0 "" _ hd1]
    have hpp : reportsIn (reportPairs fixArgs) = [fixReport] := by
      rw [reportsIn_reportPairs, hfp]; rfl
    show reportsIn (reportPairs fixArgs) = ([] : List Review) ++ [fixReport]
    rw [hpp]; rfl
  refine ⟨earlier_report_superseded h2 h1, ?_⟩
  rw [verdict_last h1]
  exact VbmWork.verdict_fix (List.mem_singleton_self _) rfl

/-- **(e)'s hypothesis can hold**: a reply whose only call names the tool but carries arguments the wire rejects records no report, and its verdict is
`unreviewed` — not `clean`. -/
theorem witness_only_invalid {badArgs : String} (hb : Json.parse badArgs = .ok badJson)
    (hd : Stored.decodeAssistant (Stored.encodeAssistant "" (reportCalls badArgs)) = some ("", reportCalls badArgs)) :
    verdictOfJournal (replyEntry 0 "" (reportCalls badArgs)) = VbmWork.Verdict.unreviewed := by
  have hnr : argsReview badArgs = none := bad_not_a_report hb
  have hr : reportsOf (replyEntry 0 "" (reportCalls badArgs)) = [] := by
    rw [reportsOf_oneReply 0 "" _ hd]
    show reportsIn (reportPairs badArgs) = []
    rw [reportsIn_reportPairs, hnr]
    rfl
  exact no_report_unreviewed (by unfold reportedReview; rw [hr]; rfl)

/-! ## The profile switch: what a reviewer's run adds to a solo coder's -/

/-- The tools of a run's profile, in the order the request declares them: the base tools (a solo coder's `python` and `recall`), then `report_findings` when
the reviewer switch is on (`LUNG_REVIEWER=1`), then the finish tool when the typed-outcome contract is on (`outcomesOn` keeps it out of a
reviewer's profile, which ends with the report). -/
def toolsFor {α : Type} (reviewer outcomes : Bool) (base : List α) (report finish : α) : List α :=
  base ++ (if reviewer then [report] else []) ++ (if outcomes then [finish] else [])

/-- **With the reviewer switch off, no tool is added**: the list is the base tools and, only under the outcome contract, the finish tool after them — the list
`LungSpec.Outcome.toolsFor` makes, tool for tool. -/
theorem toolsFor_off {α : Type} (outcomes : Bool) (base : List α) (report finish : α) :
    toolsFor false outcomes base report finish = LungSpec.Outcome.toolsFor outcomes base finish := by
  unfold toolsFor LungSpec.Outcome.toolsFor
  cases outcomes <;> simp

/-- **With the reviewer switch on, `report_findings` comes right after the base tools**, before the finish tool: the numbering of everything already there
is unchanged, and the report is `reportNumber` in a solo coder's run (`python`, `recall`, `report_findings`). -/
theorem toolsFor_on {α : Type} (outcomes : Bool) (base : List α) (report finish : α) :
    toolsFor true outcomes base report finish = base ++ [report] ++ (if outcomes then [finish] else []) := rfl

/-- **The report tool is the third of a reviewer's profile** (`reportNumber` counted from one: `python`, `recall`, the report), whatever the outcome
contract says about the tools after it. -/
theorem toolsFor_third (outcomes : Bool) (report finish : String) :
    (toolsFor true outcomes ["python", "recall"] report finish)[2]? = some report ∧
      (toolsFor true outcomes ["python", "recall"] report finish).length = 3 + (if outcomes then 1 else 0) := by
  refine ⟨rfl, ?_⟩
  unfold toolsFor
  cases outcomes <;> rfl

/-- How many tools a run's profile has: the base tools, `report_findings` in a reviewer's run, the `finish` tool under the outcome contract. -/
def toolCountFor (reviewer outcomes : Bool) (nBase : Nat) : Nat :=
  nBase + (if reviewer then 1 else 0) + (if outcomes then 1 else 0)

/-- The number of the tool that ends a run, in that profile: `report_findings` (`nBase + 1`, `reportNumber` for a solo coder's base tools) in a reviewer's run;
else the `finish` tool of the typed-outcome contract (`LungSpec.Outcome.finishSlot`: the last tool, or 0 when it is off). `Profile.finishTool` is this number:
the machine's `Turn.endsRun` ends the run when that tool ran and succeeded, which is exactly "the report decoded" (`LungSpec.ReviewTool.reportRun_ran`). -/
def endSlot (reviewer outcomes : Bool) (nBase : Nat) : ToolName :=
  if reviewer then nBase + 1 else LungSpec.Outcome.finishSlot outcomes nBase

/-- **With the reviewer switch off, both numbers are what they always were** (`LungSpec.Outcome.toolCount`, `LungSpec.Outcome.finishSlot`). -/
theorem off_is_as_before (outcomes : Bool) (nBase : Nat) :
    toolCountFor false outcomes nBase = LungSpec.Outcome.toolCount outcomes nBase ∧
      endSlot false outcomes nBase = LungSpec.Outcome.finishSlot outcomes nBase := by
  unfold toolCountFor endSlot LungSpec.Outcome.toolCount LungSpec.Outcome.finishSlot
  cases outcomes <;> simp

/-- **A run ends with one tool, so the two contracts are exclusive**: a reviewer's profile keeps the typed-outcome contract's `finish` out (`Lung.Roles.buildEnv`
asks this, `outcomesOn`), so a reviewer's run has three tools and ends with tool 3 (`reportNumber`). -/
def outcomesOn (reviewer solo : Bool) : Bool :=
  !reviewer && LungSpec.Outcome.enabled solo

/-- **A reviewer's run has the outcome contract off**. -/
theorem outcomesOn_reviewer (solo : Bool) : outcomesOn true solo = false := rfl

/-- **A reviewer's profile counts three tools and ends with the report**: with the outcome contract off for a reviewer
(`outcomesOn_reviewer`) and two base tools, `toolCountFor` is 3 and `endSlot` is `reportNumber`. That the driver fills the list with `toolsFor true
(outcomesOn true solo)` and the number with these two is `Lung.Roles.buildEnv`'s; this is the arithmetic it is held to. -/
theorem reviewer_endSlot (solo : Bool) :
    endSlot true (outcomesOn true solo) 2 = reportNumber ∧ toolCountFor true (outcomesOn true solo) 2 = 3 := by
  refine ⟨rfl, rfl⟩

/-- A reviewer's system text says the profile is one: the run ends by calling `report_findings`, its arguments the report, and plain text does not end it. -/
def reviewerNote : String :=
  "REVIEWER. You end the run by calling the `report_findings` tool with your findings — each the `declaration` it is about, its `severity` (`fix` only for something wrong in a way that matters, `note` for the rest) and `why` — or with an empty list when there is nothing wrong. Call it once, last: plain text does not end the run, and a report that does not decode is refused and the run goes on.\n\n"

/-- What a reviewer's run adds to the system text: the note when the switch is on, nothing when it is off (so a run with the switch off keeps the text it always
had, byte for byte). -/
def sysNote (on : Bool) : String := if on then reviewerNote else ""

/-- **With the reviewer switch off, the note adds nothing to the system text** (so a solo coder's text is the bytes it always was). -/
theorem sysNote_off : sysNote false = "" := rfl

/-- **The switch is on exactly when the environment says `LUNG_REVIEWER=1`.** That it is read nowhere but in the branch that builds a solo coder's kit (a
steward or a chief is not a reviewer, and the tools and the text it decides are those of that branch) is the handler's: `Lung.Roles.setupKit` asks it after its
chief and steward branches, and `Lung.Roles.buildEnv` reads the flag it stored. -/
def enabled (var : Option String) : Bool := var == some "1"

/-- Unset is off: a process without `LUNG_REVIEWER` is no reviewer. -/
theorem enabled_off : enabled none = false := rfl

/-- Any other value is off too, and `1` is on: the switch is one value, not a family of them. -/
theorem enabled_iff (v : Option String) : enabled v = true ↔ v = some "1" := by
  simp [enabled]

end LungSpec.ReviewTool
