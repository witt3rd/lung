import LungSpec.ReviewTool
import LungSpec.Session

/-! Decision 0030 §2: keep the reviewer's prior reasoning, not its approval.
Only a unique, successfully executed report in the latest completed round
can answer the launcher. The launcher must independently require the next
round number: a process which never appended anything left the old journal. -/
namespace LungSpec.ReviewRound
open LeanJson.Compat
open ReviewTool (Review)

/-- A reviewer ends a round without claiming a coder outcome. This marker
records only that the process finished, never a judgment. -/
private def markerJson := "{\"review\":true}"
def marker : Entry := .record Session.roundKind markerJson

def compatible (reviewer : Bool) (es : List Entry) : Bool := es.all fun
  | .record k j => k != Session.roundKind || ((j == markerJson) == reviewer)
  | _ => true

theorem marker_compatible (r : Bool) (es : List Entry) :
    compatible r (es ++ [marker]) = (compatible r es && r) := by
  cases r <;> simp [compatible, marker]

structure Cursor where
  rounds : Nat := 0
  pending : Option (Nat × Review) := none
  ran : Option Review := none
  completed : Option Review := none

/-- Reuse the wire decoder and resolve handles on the whole signed log.
Keep the call ID so an unrelated successful tool cannot confirm a report. -/
def proposed (es : List Entry) (h : Nat) (cs : List ToolCall) : Option (Nat × Review) := do
  let (_, calls) ← (ReviewTool.putText es h).bind Stored.decodeAssistant
  guard (calls.size == cs.length)
  let [(c, t)] := (calls.toList.zip cs).filter (fun pair => pair.1.name == ReviewTool.reportName) | none
  guard (ReviewTool.isReport (c, some t))
  return (t.id, ← ReviewTool.argsReview c.args)

def advance (es : List Entry) (s : Cursor) : Entry → Cursor
  | .ev (.llmReply (.ref h _) _ cs false) _ => { rounds := s.rounds, pending := proposed es h cs }
  | .ev (.llmReply ..) _ | .ev (.llmFailed ..) _ => { rounds := s.rounds }
  | .ev (.toolDone t _ _) _ =>
    match s.pending with
    | some (id, r) => if t.callId == id then { rounds := s.rounds, ran := if t.outcome.isOk then some r else none } else s
    | none => s
  | .ev e _ => if Session.isInput e then { rounds := s.rounds } else s
  | .record k j =>
    if k == Session.roundKind then { rounds := s.rounds + 1, completed := if j == markerJson then s.ran else none }
    else if k == "outcome" then { rounds := s.rounds } else s
  | _ => s

def read (es : List Entry) := es.foldl (advance es) {}

/-- Every new owner input clears both a pending finding and an old verdict. -/
theorem reset (es : List Entry) (s : Cursor) (e : System.SEvent) (src : Option String)
    (h : Session.isInput e = true) : advance es s (.ev e src) = { rounds := s.rounds } := by
  cases e <;> simp_all [Session.isInput, advance]

/-- The only result transferred at a boundary is the current execution, not
an earlier completion or merely a tool request. -/
theorem finish (es : List Entry) (s : Cursor) :
    advance es s marker = { rounds := s.rounds + 1, completed := s.ran } := by
  simp [marker, advance]

theorem success (es : List Entry) (n id h size : Nat) (r : Review) :
    advance es { rounds := n, pending := some (id, r) } (.ev (.toolDone ⟨id, .ok size⟩ h size) none) =
      { rounds := n, ran := some r } := by simp [advance, ToolOutcome.isOk]

theorem failed (es : List Entry) (n id h size : Nat) (r : Review) :
    advance es { rounds := n, pending := some (id, r) } (.ev (.toolDone ⟨id, .failed⟩ h size) none) =
      { rounds := n } := by simp [advance, ToolOutcome.isOk]

/-- Replaying any prefix before a new delivery cannot contribute its
approval to the suffix. Handle resolution still uses the whole log. -/
theorem fresh (prior next : List Entry) (e : System.SEvent) (src : Option String)
    (h : Session.isInput e = true) :
    let es := prior ++ (.ev e src :: next)
    read es = next.foldl (advance es) { rounds := (prior.foldl (advance es) {}).rounds } := by
  simp only [read, List.foldl_append, List.foldl_cons, reset _ _ _ _ h]

/-- Preserve the single-run wire. Session launchers require `rounds` and
must reject an absent, stale or unexpected count before binding a request. -/
def line (es : List Entry) : String :=
  let s := read es
  if s.rounds == 0 then ReviewTool.verdictLine es else
    let v := s.completed.map VbmWork.verdict |>.getD .unreviewed
    ((ReviewTool.reviewJsonOf s.completed).setObjVal! "verdict" (.str (ReviewTool.verdictName v))
      |>.setObjVal! "rounds" (toJson s.rounds)).compress

private def input : Entry := .ev (.deliver .owner ⟨1,.ref 9 1⟩) none
example : Session.isInput (.deliver .owner ⟨1,.ref 9 1⟩) = true := rfl
private def roundOne := ReviewTool.replyEntry 0 "" (ReviewTool.reportCalls "{\"findings\":[]}") ++
  [.ev (.toolDone ⟨1,.ok 1⟩ 1 1) none, marker]
#guard (read roundOne).completed == some []
#guard (read (roundOne ++ [Session.roundRecord (.done [])])).completed == none
#guard (read (roundOne ++ [input])).completed == none
#guard (read (roundOne ++ [input, marker])).completed == none
#guard line [] == ReviewTool.verdictLine []
#guard line roundOne == "{\"findings\":[],\"rounds\":1,\"verdict\":\"clean\"}"
#guard line (roundOne ++ [input, marker]) == "{\"findings\":[],\"rounds\":2,\"verdict\":\"unreviewed\"}"
end LungSpec.ReviewRound
