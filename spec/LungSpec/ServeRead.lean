import Lean.Data.Json
import LungSpec.ServePlan
/-! # LungSpec.ServeRead: the claim `lung-serve` is handed, decoded with typed refusals

The tick prints the claim as one JSON line: the item's id (`claimed`), the store's message and delivery numbers (`msg`, `gen`) and the item's body. `pool/claim` read each with a `jq` that gave a missing field the
string "null" or an empty one. This reads the four the run needs (the id, the two numbers, the body's `project` and `intent`) and REFUSES, naming the field, when one is absent or of the wrong type: a claim that
cannot be understood is never run under a made-up id. Pure; `host` is the caller's (the profile's `id`). Proved: `claimOf_carries` (an accepted claim holds the line's own values), `claimOf_refuses_no_id` and
`claimOf_refuses_no_project`, each beside a non-vacuity witness. -/
namespace LungSpec.ServeRead
open Lean

/-- Why a claim is not understood: the field that is absent, or present with the wrong type. -/
inductive Refusal where
  | missing (field : String)
  | wrongType (field : String)
  deriving DecidableEq, Repr

def Refusal.text : Refusal → String
  | .missing f => s!"the claim has no `{f}`"
  | .wrongType f => s!"the claim's `{f}` is not of its type"

def field (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok Json.null => none
  | .ok v => some v
  | .error _ => none

def strOf (j : Json) (k : String) : Except Refusal String :=
  match field j k with
  | none => .error (.missing k)
  | some v => match v.getStr? with
    | .ok s => .ok s
    | .error _ => .error (.wrongType k)

def natOf (j : Json) (k : String) : Except Refusal Nat :=
  match field j k with
  | none => .error (.missing k)
  | some v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType k)

/-- **The claim**: the tick's line and the host that claimed it. -/
def claimOf (host : String) (line : Json) : Except Refusal ServePlan.Claim := do
  let id ← strOf line "claimed"
  let msg ← natOf line "msg"
  let gen ← natOf line "gen"
  let some body := field line "body" | .error (.missing "body")
  let project ← strOf body "project"
  let intent ← strOf body "intent"
  pure { id, msg, gen, project, intent, host }

/-- A line the tick could print. -/
def witnessLine : Json :=
  Json.mkObj [("claimed", "item9"), ("msg", 9), ("gen", 1), ("body", Json.mkObj [("project", "lung"), ("intent", "make it")])]

theorem claimOf_carries : ∃ c, claimOf "h1" witnessLine = .ok c ∧ c.id = "item9" ∧ c.msg = 9 ∧ c.gen = 1 ∧ c.project = "lung" ∧ c.intent = "make it" ∧ c.host = "h1" :=
  ⟨⟨"item9", 9, 1, "lung", "make it", "h1"⟩, by rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem claimOf_refuses_no_id : claimOf "h1" (Json.mkObj [("msg", 9), ("gen", 1)]) = .error (.missing "claimed") := by rfl

theorem claimOf_refuses_no_project :
    claimOf "h1" (Json.mkObj [("claimed", "i"), ("msg", 1), ("gen", 1), ("body", Json.mkObj [("intent", "x")])]) = .error (.missing "project") := by rfl

theorem claimOf_refuses_wrong_type :
    claimOf "h1" (Json.mkObj [("claimed", "i"), ("msg", "nine"), ("gen", 1)]) = .error (.wrongType "msg") := by rfl

end LungSpec.ServeRead
