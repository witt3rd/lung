import LeanJson.Compat
import LungSpec.ServePlan
/-! # LungSpec.ServeRead: the claim `lung-serve` is handed, decoded with typed refusals

The tick prints the claim as one JSON line: the item's id (`claimed`), the store's message and delivery numbers (`msg`, `gen`) and the item's body. `pool/claim` read each with a `jq` that gave a missing field the
string "null" or an empty one. This reads the four the run needs (the id, the two numbers, the body's `project` and `intent`) and REFUSES, naming the field, when one is absent or of the wrong type: a claim that
cannot be understood is never run under a made-up id. Pure; `host` is the caller's (the profile's `id`). Proved: `claimOf_carries` (an accepted claim holds the line's own values), `claimOf_refuses_no_id` and
`claimOf_refuses_no_project`, each beside a non-vacuity witness. -/
namespace LungSpec.ServeRead
open LeanJson.Compat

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

def optNatOf (j : Json) (k : String) : Except Refusal (Option Nat) :=
  match field j k with
  | none => .ok none
  | some v => match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error (.wrongType k)

/-- **The claim**: the tick's line and the host that claimed it.
    `enq` and `dbNow` are optional whole seconds of the database clock: absent or `null` reads as `none` so a claim line written before they were added still decodes.
    Steward wakes (`kind = "outcome_wake" | "timer_wake" | "ask_answered" | "wake_hint"`) carry `steward` and `project` without `intent`; accept them with `intent := kind`. -/
def claimOf (host : String) (line : Json) : Except Refusal ServePlan.Claim := do
  let id ← strOf line "claimed"
  let msg ← natOf line "msg"
  let gen ← natOf line "gen"
  let enq ← optNatOf line "enq"
  let dbNow ← optNatOf line "dbNow"
  let some body := field line "body" | .error (.missing "body")
  let project ← strOf body "project"
  let intent ← match field body "intent" with
    | some _ => strOf body "intent"
    | none =>
      match field body "kind" with
      | some (Json.str k) =>
        if k == "outcome_wake" || k == "timer_wake" || k == "ask_answered" || k == "wake_hint" then .ok k
        else .error (.missing "intent")
      | _ => .error (.missing "intent")
  pure { id, msg, gen, project, intent, host, enq, dbNow }

/-- True when a claimed item's `body` is a steward wake message rather than a worker task. -/
def isStewardWakeBody (body : Json) : Bool :=
  match field body "kind" with
  | some (Json.str k) => k == "outcome_wake" || k == "timer_wake" || k == "ask_answered" || k == "wake_hint"
  | _ => false

/-- A line the tick could print. -/
def witnessLine : Json :=
  Json.mkObj [("claimed", "item9"), ("msg", 9), ("gen", 1), ("body", Json.mkObj [("project", "lung"), ("intent", "make it")])]

theorem claimOf_carries : ∃ c, claimOf "h1" witnessLine = .ok c ∧ c.id = "item9" ∧ c.msg = 9 ∧ c.gen = 1 ∧ c.project = "lung" ∧ c.intent = "make it" ∧ c.host = "h1" ∧ c.enq = none ∧ c.dbNow = none :=
  ⟨⟨"item9", 9, 1, "lung", "make it", "h1", none, none⟩, by rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A claim line with `enq` and `dbNow` carries both timestamps verbatim. -/
theorem claimOf_times :
    ∃ c, claimOf "h1" (Json.mkObj [("claimed", "item9"), ("msg", 9), ("gen", 1), ("enq", 1000), ("dbNow", 2000),
      ("body", Json.mkObj [("project", "lung"), ("intent", "make it")])]) = .ok c ∧
      c.enq = some 1000 ∧ c.dbNow = some 2000 :=
  ⟨⟨"item9", 9, 1, "lung", "make it", "h1", some 1000, some 2000⟩, by rfl, rfl, rfl⟩

theorem claimOf_refuses_no_id : claimOf "h1" (Json.mkObj [("msg", 9), ("gen", 1)]) = .error (.missing "claimed") := by rfl

theorem claimOf_refuses_no_project :
    claimOf "h1" (Json.mkObj [("claimed", "i"), ("msg", 1), ("gen", 1), ("body", Json.mkObj [("intent", "x")])]) = .error (.missing "project") := by rfl

theorem claimOf_refuses_wrong_type :
    claimOf "h1" (Json.mkObj [("claimed", "i"), ("msg", "nine"), ("gen", 1)]) = .error (.wrongType "msg") := by rfl

theorem claimOf_steward_wake :
    ∃ c, claimOf "h1" (Json.mkObj [("claimed", "w1"), ("msg", 2), ("gen", 1),
      ("body", Json.mkObj [("kind", "outcome_wake"), ("steward", "steward:proj"), ("project", "proj")])]) = .ok c ∧
      c.intent = "outcome_wake" ∧ isStewardWakeBody (Json.mkObj [("kind", "outcome_wake")]) = true := by
  refine ⟨⟨"w1", 2, 1, "proj", "outcome_wake", "h1", none, none⟩, by rfl, rfl, rfl⟩

end LungSpec.ServeRead
