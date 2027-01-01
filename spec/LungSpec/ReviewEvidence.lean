import LeanJson.Compat
import VbmWork

/-! Stories 1.2.5 and 2.2.4, incident 8408. The reviewer can ask for a
supervisor observation instead of asking the author to change code. The
question is opaque data, never a command, selector, path or approval.
The supervisor authenticates and authorizes the source and observation;
exact echo checks correspondence, not truth. -/
namespace LungSpec.ReviewEvidence
open LeanJson.Compat

private def nonblank (j : Json) (key : String) : Option String := do
  let v ← (j.getObjValAs? String key).toOption
  guard (!v.trimAscii.isEmpty)
  return v

/-- A disjoint one-member alternative to the ordinary findings object. -/
def question (j : Json) : Option String := do
  let fields ← j.getObj?.toOption
  guard (fields.size == 1)
  nonblank j "request_evidence"

def objection (q : String) : VbmWork.Review := [⟨"verification evidence", .fix, q⟩]

theorem not_approval (q : String) : VbmWork.verdict (objection q) = .blocked := rfl

/-- The subject is the entire native receipt: including delivery, policy,
role, round, base, candidate, tree, producer qualifications, reviewer,
signed session position, cost and the outstanding question. -/
def packet (subject : Json) (out : IO.Process.Output) : Option Json := do
  guard (out.exitCode == 0)
  let j ← (Json.parse out.stdout).toOption
  guard ((j.getObjVal? "subject").toOption == some subject)
  guard (j.getObjValD "status" == .str "observed")
  let source ← nonblank j "source"
  let verification ← nonblank j "verification"
  return Json.mkObj [("subject",subject),("source",.str source),("verification",.str verification)]

theorem packet_bound (s : Json) (out : IO.Process.Output) (p : Json) (h : packet s out = some p) :
    out.exitCode = 0 ∧ ∃ j, (Json.parse out.stdout).toOption = some j ∧
      (j.getObjVal? "subject").toOption = some s ∧ j.getObjValD "status" = .str "observed" ∧
      ∃ src obs, nonblank j "source" = some src ∧ nonblank j "verification" = some obs ∧
        p = Json.mkObj [("subject",s),("source",.str src),("verification",.str obs)] := by
  simp only [packet, bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, he, j, hj, _, hs, _, hv, src, hsrc, obs, hobs, hp⟩ := h
  refine ⟨?_, j, ?_, ?_, ?_, src, obs, hsrc, hobs, ?_⟩
  · unfold guard at he; split at he <;> simp_all
  · exact hj
  · unfold guard at hs; split at hs <;> simp_all
  · unfold guard at hv; split at hv <;> simp_all
  · exact (Option.some.inj hp).symm

/-- A single exchange per invocation. A second evidence request cannot
cycle through the coder or count as a review. A real fix remains a fix. -/
inductive Move where
  | report | obtain | unavailable
  deriving DecidableEq, Repr

def next (supplied requested : Bool) : Move :=
  if !requested then .report else if supplied then .unavailable else .obtain

theorem report_iff (sent asked : Bool) : next sent asked = .report ↔ asked = false := by
  cases sent <;> cases asked <;> decide

theorem exhausted : next true true = .unavailable := rfl

private def sample : IO.Process.Output := { exitCode := 0, stderr := "", stdout :=
  r#"{"subject":{"round":1},"status":"observed","source":"context","verification":"paired outputs"}"# }
#guard (packet (Json.mkObj [("round",toJson 1)]) sample).isSome
#guard (packet (Json.mkObj [("round",toJson 2)]) sample).isNone
#guard question (Json.mkObj [("request_evidence",.str "comparison")]) == some "comparison"
#guard (question (Json.mkObj [("request_evidence",.str "comparison"),("findings",.arr #[])])).isNone

end LungSpec.ReviewEvidence
