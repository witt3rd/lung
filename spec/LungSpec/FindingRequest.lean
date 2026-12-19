import LeanJson.Compat
import VbmJournal.Sha256

/-! Composable engagements L03/L10. A Captain requests an investigation;
    PostgreSQL binds the project, checks the profile and gates disclosure.
    No provider, grants, executable, or routing overrides on the command line. -/
namespace LungSpec.FindingRequest
open LeanJson.Compat

/-- Evidence travels on the query stream, never in psql's argv. -/
def query (session request profile version source : String) : String × List (String × String) :=
  let hex := String.fromUTF8! (VbmJournal.hexOf source.toUTF8.toList).toByteArray
  ("select lung_engagement.request_finding(:'session',:'request'::uuid,:'profile',:'version'::bigint," ++
   "convert_from(decode('" ++ hex ++ "','hex'),'UTF8')::jsonb)",
   [("session",session),("request",request),("profile",profile),("version",version)])

theorem evidence_off_argv (s r p v a b : String) :
    (query s r p v a).2 = (query s r p v b).2 := rfl

/-- Submission is not completion. Do not promote an approval request to a
    receipt on the strength of an item UUID, or expose unexpected fields. -/
def statusFields (status : String) (msg : Option Nat) : Option (List (String × Json)) :=
  match status, msg with
  | "awaiting_approval", none | "approval_expired", none => some []
  | "submitted", some (n+1) => some [("message",toJson (n+1))]
  | _, _ => none

theorem submitted_requires_message (msg : Option Nat) (h : (statusFields "submitted" msg).isSome) :
    ∃ n, msg = some (n+1) := by
  cases msg with
  | none => contradiction
  | some n => cases n with
    | zero => contradiction
    | succ k => exact ⟨k,rfl⟩

#guard (statusFields "submitted" (some 1)).isSome
#guard (statusFields "awaiting_approval" none).isSome
#guard (statusFields "awaiting_approval" (some 1)).isNone

def decode (j : Json) : Option String := do
  let item ← (j.getObjValAs? String "item").toOption
  let eng ← (j.getObjValAs? String "engagement").toOption
  let status ← (j.getObjValAs? String "status").toOption
  let fields ← statusFields status (← match j.getObjVal? "message" with
    | .error _ => some none
    | .ok v => v.getNat?.toOption.map some)
  let out := Json.mkObj ([("item",.str item),("engagement",.str eng),("status",.str status)] ++ fields)
  guard (out == j && !eng.isEmpty && !item.isEmpty)
  return out.compress

def read (raw : String) : Except String (Option String) := do
  if raw.isEmpty then return none
  let some result := (Json.parse raw).toOption.bind decode | throw "invalid finding request receipt"
  return some result
end LungSpec.FindingRequest
