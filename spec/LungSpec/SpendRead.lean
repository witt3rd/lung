import Lean.Data.Json
import LungSpec.Stored
import LungSpec.System
import LungSpec.SpendRun
/-! # LungSpec.SpendRead: what `Lung.Spend` decides, as pure functions (decision 0043, 0047)

`Lung.Spend` (the handler of the money step) reads the environment, posts the checkpoint's questions and appends the audit record. Everything it DECIDED is here, as total functions of typed data, so that the handler only moves bytes:

* **The text the judge reads** (`recentText`): the request's messages, one after another, each with its role.
* **The item's intent** (`intentOf`): the text of the first delivery of a run's journal, or `""`.
* **The reply read** (`parseReply`): a reply that is not JSON is `none` (the fail-closed `failed` judgement follows).
* **The checkpoint** (`askOf`, `bound`, `progressOf`, `successOf`, `nextK`, `idle`): whether a plan asks the judge, the bound the substrate is given, the two answers of a set, the extensions taken after a decision, and the step with the money off.

Proved, each beside a non-vacuity witness: `recentText_nil`, `recentText_text`, `recentText_tool`, `recentText_asst_nocalls`, `intentOf_nil`, `intentOf_ref`, `intentOf_failure`, `readReply_error`, `readReply_ok`, `askOf_iff`, `bound_none`, `bound_some`, `nextK_extend`, `nextK_other`, `progressOf_absent`, `successOf_absent`, `progress_success_names`.

Not proved: that the audit record's content or the judge's answers are right (those are the judge's and `LungSpec.JudgeRun`'s). -/
namespace LungSpec.SpendRead
open Lean LungSpec

/-! ## The text a checkpoint's judge reads -/

/-- **One message as text**: its role (or `assistant`, or `tool result (id)`) and its content; an assistant turn adds the calls it made, each as `[called name args]`. -/
def msgText (m : Stored.Msg) : String :=
  match m with
  | .text role s => role ++ ": " ++ s
  | .asst content calls => "assistant: " ++ content ++
      (if calls.isEmpty then "" else " " ++ String.intercalate " " (calls.toList.map fun c => s!"[called {c.name} {c.args}]"))
  | .tool id content => "tool result (" ++ id ++ "): " ++ content

/-- **The last events of the run, as TEXT for the model to read**: every message, whole, separated by a blank line. No code parses it. -/
def recentText (msgs : Array Stored.Msg) : String :=
  String.intercalate "\n\n" (msgs.toList.map msgText)

/-- No message, no text. -/
theorem recentText_nil : recentText #[] = "" := rfl

/-- A text message is its role, a colon and its content. -/
theorem recentText_text (role s : String) : recentText #[.text role s] = role ++ ": " ++ s := by
  simp [recentText, msgText, String.intercalate_singleton]

/-- A tool result names the call it answers. -/
theorem recentText_tool (id s : String) : recentText #[.tool id s] = "tool result (" ++ id ++ "): " ++ s := by
  simp [recentText, msgText, String.intercalate_singleton]

/-- An assistant turn with no calls is its content alone. -/
theorem recentText_asst_nocalls (s : String) : recentText #[.asst s #[]] = "assistant: " ++ s := by
  simp [recentText, msgText, String.intercalate_singleton]

example : recentText #[.text "user" "hi", .tool "7" "ok"] = "user: hi\n\ntool result (7): ok" := by decide +kernel

/-! ## The item's intent -/

/-- The payload of the first delivery of a journal, if any. -/
def firstDelivery (evs : List System.SEvent) : Option Payload :=
  evs.findSome? (fun e => match e with | .deliver _ env => some env.payload | _ => none)

/-- **The item's intent, as a run's own journal holds it**: the text of the first delivery (the commission), whole, or `""` when the journal holds none or the delivery is a failure report. -/
def intentOf (texts : Array String) (evs : List System.SEvent) : String :=
  match firstDelivery evs with
  | some (.ref h _) => texts[h]?.getD ""
  | some (.failure _) => ""
  | none => ""

/-- No journal, no intent. -/
theorem intentOf_nil (texts : Array String) : intentOf texts [] = "" := rfl

/-- The first delivery's text is the intent, whatever comes after. -/
theorem intentOf_ref (texts : Array String) (ch : System.Channel) (s : ActorId) (h n : Nat) (rest : List System.SEvent) :
    intentOf texts (.deliver ch ⟨s, .ref h n⟩ :: rest) = texts[h]?.getD "" := by
  simp [intentOf, firstDelivery, List.findSome?]

/-- A failure report as the first delivery is no intent. -/
theorem intentOf_failure (texts : Array String) (ch : System.Channel) (s : ActorId) (k : FailureKind) (rest : List System.SEvent) :
    intentOf texts (.deliver ch ⟨s, .failure k⟩ :: rest) = "" := by
  simp [intentOf, firstDelivery, List.findSome?]

example : intentOf #["a", "b"] [.cancel, .deliver .owner ⟨0, .ref 1 1⟩] = "b" := by
  simp [intentOf, firstDelivery, List.findSome?]

/-! ## A reply read -/

/-- **A parse's outcome, read**: the JSON when the text parsed, `none` when it did not (the judgement is then `failed`, which extends). -/
def readReply (r : Except String Json) : Option Json := r.toOption

/-- **The reply of a call, as JSON**: `none` when the text is not JSON. -/
def parseReply (reply : String) : Option Json := readReply (Json.parse reply)

/-- A reply that does not parse is `none`. -/
theorem readReply_error (e : String) : readReply (.error e) = none := rfl

/-- A reply that parses is read as it parsed. -/
theorem readReply_ok (j : Json) : readReply (.ok j) = some j := rfl

/-- The non-vacuity witnesses: both outcomes occur. -/
example : (readReply (.ok (Json.mkObj []))).isSome = true ∧ (readReply (.error "x")).isNone = true := ⟨rfl, rfl⟩

/-! ## The checkpoint -/

/-- **Does this plan ask the judge?** `some ()` for `ask` and nothing for any other plan. -/
def askOf (s : Spend.Step) : Option Unit :=
  if s = .ask then some () else none

/-- `askOf` is exactly the plan being `ask`. -/
theorem askOf_iff (s : Spend.Step) : askOf s = some () ↔ s = .ask := by
  cases s <;> simp [askOf]

example : askOf .ask = some () ∧ askOf .continue = none := ⟨rfl, rfl⟩

/-- **The bound the substrate is given**: the deadline when it fits, and `0` when it does not (the call is then not made and `failed` extends the run). -/
def bound (d : Option UInt32) : UInt32 := d.getD 0

theorem bound_none : bound none = 0 := rfl

theorem bound_some (b : UInt32) : bound (some b) = b := rfl

example : bound (some 5) = 5 := rfl

/-- **The extensions taken after a decision**: one more for an `extend`, the same for any other. -/
def nextK (k : Nat) (decided : Spend.Step) : Nat :=
  match decided with
  | .extend => k + 1
  | _ => k

theorem nextK_extend (k : Nat) : nextK k .extend = k + 1 := rfl

theorem nextK_other (k : Nat) (d : Spend.Step) (h : d ≠ .extend) : nextK k d = k := by
  cases d <;> simp_all [nextK]

example : nextK 2 .extend = 3 ∧ nextK 2 .continue = 2 := ⟨rfl, rfl⟩

/-- **With the money off**: nothing is recorded, nothing is asked, nothing stops. -/
def idle : Spend.Step := .continue

/-- The judgement of the `progress` question of a set; `failed` when the set did not answer it. -/
def progressOf (js : List (String × Judge.Judgment)) : Judge.Judgment := SpendRun.judgmentOf js "progress"

/-- The judgement of the `success` question of a set; `failed` when the set did not answer it. -/
def successOf (js : List (String × Judge.Judgment)) : Judge.Judgment := SpendRun.judgmentOf js "success"

theorem progressOf_absent (js : List (String × Judge.Judgment)) (h : js.find? (·.1 == "progress") = none) :
    progressOf js = .failed := SpendRun.judgmentOf_absent js "progress" h

theorem successOf_absent (js : List (String × Judge.Judgment)) (h : js.find? (·.1 == "success") = none) :
    successOf js = .failed := SpendRun.judgmentOf_absent js "success" h

/-- The two names read are the two questions a checkpoint asks. -/
theorem progress_success_names : SpendRun.questions.map (·.1) = ["progress", "success"] := by
  decide +kernel

example : progressOf [("progress", .failed)] = .failed := by decide +kernel

end LungSpec.SpendRead
