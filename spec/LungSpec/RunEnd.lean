import Lean.Data.Json
import LungSpec.Codec
/-! # How a run whose first model call was refused ends (a refusal is not a quiet success)

A run whose **first model call is refused** by the provider (a spent quota, a credential that is no longer accepted) used to exit 0 and say nothing on stderr
about it: the failure was worded on the transcript (`[core] provider failure (...)`) and the run's end was a typed `[failed: ...]` on stdout, which is how a run
that ended reports, so the command's exit said "done". Nobody was told, and a caller that reads only the exit code (a timer, a lane, a supervisor) saw a success
where the work never started.

What such a run is, is decided here from what the run itself recorded: the calls its journal holds as refused (`refusals`) and whether any call was ever
answered (`answered`). The decision is a function of those two facts alone:

* **A refusal before any answer** (`refusedFirst_iff`): no call completed and at least one was refused: the run never got to ask its question.
* **A success is never turned into a failure** (`refusedFirst_answered`): one completed call and the run is not refused-first, whatever failed after it.
* **A run in which nothing failed is not refused-first** (`refusedFirst_clean`).
* **The refusal named is the first one's** (`refusal_first`), its class in the words `quota`, `auth` or `refused` (`refusalWord`), so a spent quota is told
  from a bad key without parsing the provider's text.
* **The line names the refusal** (`refusalSay_names`), and it is never exit 0 (`refusalExit_ne_zero`).

The line goes to **stderr** (never stdout: the run's report stays what it was) and the run's exit code is `refusalExit`. The class of a refused call is the one
its journal record carries (`Completion.toJson`: `{"failed": {"cls": ..}}`), which the classifier (`LungSpec.WireError.classify`) wrote when the call failed;
this reads that field and nothing else.

What is **not** proved: that the handler reads the journal it wrote, prints `refusalSay` and exits `refusalExit` (`Lung.CoreMain.runPrompt`); that a provider's
status means the class the classifier gives it (that table is `LungSpec.WireError`, pinned by `impl/Lung/WireErrorCheck.lean`). -/
namespace LungSpec.RunEnd

open Lean

/-- The kind of a journal line: for an event line, the event's own kind (`Entry.toJson`: `{"k": "ev", "e": {"k": ..}}`); otherwise the line's own. -/
def kindOf (j : Json) : Option String :=
  match (j.getObjVal? "k").toOption.bind (·.getStr?.toOption) with
  | some "ev" => ((j.getObjVal? "e").toOption.bind fun e => (e.getObjVal? "k").toOption).bind (·.getStr?.toOption)
  | k => k

/-- The event of a journal line (a bare event is its own line). -/
def recordOf (j : Json) : Json :=
  match (j.getObjVal? "k").toOption.bind (·.getStr?.toOption) with
  | some "ev" => (j.getObjVal? "e").toOption.getD j
  | _ => j

def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- The class a refused call was classified as (`llm_failed` carries `{"f": {"failed": {"cls": ..}}}`); a record that does not say is `"refused"`. -/
def refusedClass (j : Json) : String :=
  let f := recordOf j
  ((((field f "f").bind fun f => field f "failed").bind fun f => field f "cls").bind fun c => c.getStr?.toOption).getD "refused"

/-- The model calls a run's journal holds: the machine's `llm_reply` and `llm_failed` events. -/
def calls (records : List String) : List Json :=
  records.filterMap fun l => ((Json.parse l).toOption).filter fun j => kindOf j == some "llm_reply" || kindOf j == some "llm_failed"

/-- Did any model call complete? (an `llm_reply`: the run was answered, whatever came before or after). -/
def answered (records : List String) : Bool := (calls records).any fun j => kindOf j == some "llm_reply"

/-- The calls refused, in the order they happened: each one's class. -/
def refusals (records : List String) : List String :=
  (calls records).filterMap fun j => if kindOf j == some "llm_failed" then some (refusedClass j) else none

/-- **Is this a run whose first model call was refused**: nothing was answered, and something was refused. -/
def refusedFirst (records : List String) : Bool :=
  match refusals records with
  | [] => false
  | _ :: _ => !answered records

theorem refusedFirst_iff (records : List String) : refusedFirst records = true ↔ answered records = false ∧ refusals records ≠ [] := by
  unfold refusedFirst
  cases h2 : refusals records with
  | nil => simp
  | cons c cs => simp

/-- **A run that was answered is never refused-first.** -/
theorem refusedFirst_answered (records : List String) (h : answered records = true) : refusedFirst records = false := by
  unfold refusedFirst
  cases h2 : refusals records <;> simp [h]

/-- **A run in which nothing failed is not refused-first.** -/
theorem refusedFirst_clean (records : List String) (h : refusals records = []) : refusedFirst records = false := by
  simp [refusedFirst, h]

/-- The class a line names: the first refusal's, for a run whose first call was refused (`none` for any other run). -/
def refusal (records : List String) : Option String := if refusedFirst records then (refusals records).head? else none

/-- **The class named is the first refusal's**, for a run whose first call was refused. -/
theorem refusal_first (records : List String) (c : String) (cs : List String) (h : refusals records = c :: cs) (ha : answered records = false) :
    refusal records = some c := by
  unfold refusal refusedFirst
  rw [h]
  simp [ha]

/-- The word the line gives a refused call's class: a spent quota, a refused credential, or anything else the provider refused. -/
def refusalWord (cls : String) : String := if cls == "quota" then "quota" else if cls == "auth" then "auth" else "refused"

theorem refusalWord_quota : refusalWord "quota" = "quota" := rfl

theorem refusalWord_auth : refusalWord "auth" = "auth" := rfl

theorem refusalWord_other (c : String) (h : c ≠ "quota") (h2 : c ≠ "auth") : refusalWord c = "refused" := by
  simp [refusalWord, h, h2]

/-- The one line such a run prints (stderr): who it was, that its first call was refused, and the class in one word. -/
def refusalSay (role cls : String) : String := "[" ++ role ++ "] the first model call was refused (" ++ refusalWord cls ++ ")"

theorem refusalSay_names (role cls : String) : ∃ a b, refusalSay role cls = a ++ refusalWord cls ++ b :=
  ⟨"[" ++ role ++ "] the first model call was refused (", ")", by simp [refusalSay]⟩

/-- The exit code of such a run: never 0 (a refusal is not a success). -/
def refusalExit : UInt32 := 1

theorem refusalExit_ne_zero : refusalExit ≠ 0 := by decide

end LungSpec.RunEnd
