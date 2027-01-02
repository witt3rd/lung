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
  requested : Bool := false

/-- Reuse the wire decoder and resolve handles on the whole signed log.
Keep the call ID so an unrelated successful tool cannot confirm a report. -/
def proposed (es : List Entry) (h : Nat) (cs : List ToolCall) : Option ((Nat × Review) × Bool) := do
  let (_, calls) ← (ReviewTool.putText es h).bind Stored.decodeAssistant
  guard (calls.size == cs.length)
  let [(c, t)] := (calls.toList.zip cs).filter (fun pair => pair.1.name == ReviewTool.reportName) | none
  guard (ReviewTool.isReport (c, some t))
  return ((t.id, ← ReviewTool.argsReview c.args), ((ReviewTool.argsJson c.args).bind ReviewEvidence.question).isSome)

def advance (es : List Entry) (s : Cursor) : Entry → Cursor
  | .ev (.llmReply (.ref h _) _ cs false) _ =>
    let p := proposed es h cs
    { rounds := s.rounds, pending := p.map Prod.fst, requested := p.any Prod.snd }
  | .ev (.llmReply ..) _ | .ev (.llmFailed ..) _ => { rounds := s.rounds }
  | .ev (.toolDone t _ _) _ =>
    match s.pending with
    | some (id, r) => if t.callId == id then
        { rounds := s.rounds, ran := if t.outcome.isOk then some r else none
          requested := s.requested && t.outcome.isOk } else s
    | none => s
  | .ev e _ => if Session.isInput e then { rounds := s.rounds } else s
  | .record k j =>
    if k == Session.roundKind then
      { rounds := s.rounds + 1, completed := if j == markerJson then s.ran else none
        requested := s.requested && s.ran.isSome && j == markerJson }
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
    advance es s marker =
      { rounds := s.rounds + 1, completed := s.ran, requested := s.requested && s.ran.isSome } := by
  simp [marker, advance]

theorem success (es : List Entry) (n id h size : Nat) (r : Review) :
    advance es { rounds := n, pending := some (id, r) } (.ev (.toolDone ⟨id, .ok size⟩ h size) none) =
      { rounds := n, ran := some r } := by simp [advance, ToolOutcome.isOk]

theorem failed (es : List Entry) (n id h size : Nat) (r : Review) :
    advance es { rounds := n, pending := some (id, r) } (.ev (.toolDone ⟨id, .failed⟩ h size) none) =
      { rounds := n } := by simp [advance, ToolOutcome.isOk]

/-- **Exact matching execution for review evidence requests**: starting from a
cursor with `rounds := n`, `pending := some (id, r)`, `requested := b` (and
remaining fields at defaults), advancing through `toolDone ⟨actual, outcome⟩ h size`
followed by `marker` leaves `requested = true` iff `b = true`, `actual = id`,
and `outcome.isOk = true`.

Limit: this proves only the two-transition cursor law (`toolDone` then `marker`),
not authentication of the caller or signer. -/
theorem requested_iff_matched_ok (es : List Entry) (n id actual h size : Nat)
    (r : Review) (b : Bool) (outcome : ToolOutcome) :
    (advance es (advance es { rounds := n, pending := some (id, r), requested := b }
      (.ev (.toolDone ⟨actual, outcome⟩ h size) none)) marker).requested = true ↔
      b = true ∧ actual = id ∧ outcome.isOk = true := by
  by_cases hmatch : actual = id
  · subst hmatch
    cases b <;> cases outcome <;> simp [advance, marker, ToolOutcome.isOk]
  · have hbeq : (actual == id) = false := beq_false_of_ne hmatch
    cases b <;> simp [advance, marker, hbeq, hmatch]

/-- Joint success witness for `requested_iff_matched_ok`: matching `callId = 1`
with `.ok 1` and `requested = true` yields `requested = true` after `marker`. -/
example :
    (advance [] (advance [] { rounds := 0, pending := some (1, ([] : Review)), requested := true }
      (.ev (.toolDone ⟨1, .ok 1⟩ 1 1) none)) marker).requested = true := by
  decide

/-- Nonmatching successful call control for `requested_iff_matched_ok`: an
unrelated successful tool call (`callId = 2 ≠ 1`) leaves `requested = false`
after `marker` even when `requested = true` was pending. -/
example :
    (advance [] (advance [] { rounds := 0, pending := some (1, ([] : Review)), requested := true }
      (.ev (.toolDone ⟨2, .ok 1⟩ 1 1) none)) marker).requested = false := by
  decide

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
private def asking := ReviewTool.replyEntry 0 "" (ReviewTool.reportCalls "{\"request_evidence\":\"comparison\"}")
#guard !(read (asking ++ [marker])).requested
#guard !(read (asking ++ [.ev (.toolDone ⟨1,.failed⟩ 1 1) none, marker])).requested
#guard (read (asking ++ [.ev (.toolDone ⟨1,.ok 1⟩ 1 1) none, marker])).requested
#guard !(read (asking ++ [.ev (.toolDone ⟨1,.ok 1⟩ 1 1) none, marker, input])).requested
#guard (read roundOne).completed == some []
#guard (read (roundOne ++ [Session.roundRecord (.done [])])).completed == none
#guard (read (roundOne ++ [input])).completed == none
#guard (read (roundOne ++ [input, marker])).completed == none
#guard line [] == ReviewTool.verdictLine []
#guard line roundOne == "{\"findings\":[],\"rounds\":1,\"verdict\":\"clean\"}"
#guard line (roundOne ++ [input, marker]) == "{\"findings\":[],\"rounds\":2,\"verdict\":\"unreviewed\"}"

/-- **Reviewed output law**: whenever at least one round has been recorded
(`rounds > 0`) and the latest completed round has a review (`completed = some r`),
`line es` serializes the actual `rounds` count, the findings of `r` in order
(`ReviewTool.reviewJsonOf (some r)`), and verdict `"blocked"` if `VbmWork.hasFix r`,
otherwise `"clean"` for empty `r` and `"notes"` for nonempty `r`. -/
theorem line_reviewed (es : List Entry) (r : Review)
    (hrounds : (read es).rounds > 0) (hcomp : (read es).completed = some r) :
    line es = ((ReviewTool.reviewJsonOf (some r)).setObjVal! "verdict"
      (.str (if VbmWork.hasFix r then "blocked" else if r.isEmpty then "clean" else "notes"))
      |>.setObjVal! "rounds" (toJson (read es).rounds)).compress := by
  have hne : ((read es).rounds == 0) = false := by
    cases h : (read es).rounds <;> simp_all
  simp only [line, hne, hcomp, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
  cases hfix : VbmWork.hasFix r <;> cases hempty : r.isEmpty <;>
    simp [VbmWork.verdict, ReviewTool.verdictName, hfix, hempty]

/-- **Fresh unreviewed output law**: whenever at least one round has been recorded
and the latest completed round has no review (`completed = none`), `line es` emits
empty findings, verdict `unreviewed`, and the actual rounds count. -/
theorem line_unreviewed (es : List Entry)
    (hrounds : (read es).rounds > 0) (hcomp : (read es).completed = none) :
    line es = (Json.mkObj [("findings", Json.arr #[]), ("verdict", .str "unreviewed"),
      ("rounds", toJson (read es).rounds)]).compress := by
  have hne : ((read es).rounds == 0) = false := by
    cases h : (read es).rounds <;> simp_all
  simp only [line, hne, hcomp, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none,
    ReviewTool.verdictName]
  rfl

/-- **One-shot output law**: when no round has been recorded (`rounds = 0`),
`line es` preserves `ReviewTool.verdictLine es` verbatim. -/
theorem line_zero_rounds (es : List Entry) (hrounds : (read es).rounds = 0) :
    line es = ReviewTool.verdictLine es := by
  simp [line, hrounds]

/-- Non-vacuity witness for `line_unreviewed`: `roundOne ++ [input, marker]` has
`rounds > 0` and `completed = none`, so `line_unreviewed` applies. -/
example : (read (roundOne ++ [input, marker])).rounds > 0 ∧
    (read (roundOne ++ [input, marker])).completed = none ∧
    line (roundOne ++ [input, marker]) =
      (Json.mkObj [("findings", Json.arr #[]), ("verdict", .str "unreviewed"),
        ("rounds", toJson (read (roundOne ++ [input, marker])).rounds)]).compress :=
  ⟨by decide, rfl, line_unreviewed _ (by decide) rfl⟩

/-- Non-vacuity witness for `line_zero_rounds`: `[]` has `rounds = 0`, so
`line_zero_rounds` applies. -/
example : (read []).rounds = 0 ∧ line [] = ReviewTool.verdictLine [] :=
  ⟨rfl, line_zero_rounds [] rfl⟩

/-- Non-vacuity witness for `line_reviewed`: `roundOne` has `rounds > 0` and
`completed = some []`, so `line_reviewed` applies unconditionally. -/
example : (read roundOne).rounds > 0 ∧
    (read roundOne).completed = some [] ∧
    line roundOne =
      ((ReviewTool.reviewJsonOf (some ([] : Review))).setObjVal! "verdict"
        (.str (if VbmWork.hasFix ([] : Review) then "blocked" else if ([] : Review).isEmpty then "clean" else "notes"))
        |>.setObjVal! "rounds" (toJson (read roundOne).rounds)).compress := by
  have hd : Stored.decodeAssistant (Stored.encodeAssistant "" (ReviewTool.reportCalls "{\"findings\":[]}")) =
      some ("", ReviewTool.reportCalls "{\"findings\":[]}") := by native_decide
  have ha : ReviewTool.argsReview "{\"findings\":[]}" = some ([] : Review) := by native_decide
  have hcomp : (read roundOne).completed = some [] := by
    dsimp only [ReviewTool.reportCalls, ReviewTool.reportName] at hd
    dsimp only [read, roundOne, ReviewTool.replyEntry, ReviewTool.reportCalls, ReviewTool.machineCalls, marker]
    simp [advance, proposed, ReviewTool.putText, ReviewTool.isReport, ReviewTool.reportName,
      ReviewTool.reportNumber, ReviewTool.reviewerTools, hd, ha, guard, ToolOutcome.isOk, Option.bind]
  exact ⟨by decide, hcomp, line_reviewed roundOne [] (by decide) hcomp⟩

end LungSpec.ReviewRound
