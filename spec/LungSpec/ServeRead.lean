import LeanJson.Compat
import LungSpec.ServePlan
/-! # LungSpec.ServeRead: the claim `lung-serve` is handed, decoded with typed refusals

The tick prints the claim as one JSON line: the item's id (`claimed`), the store's message and delivery numbers (`msg`, `gen`) and the item's body. `pool/claim` read each with a `jq` that gave a missing field the
string "null" or an empty one. This reads the four the run needs (the id, the two numbers, the body's `project` and `intent`) and REFUSES, naming the field, when one is absent or of the wrong type: a claim that
cannot be understood is never run under a made-up id. Pure; `host` is the caller's (the profile's `id`).

Steward wakes carry `"kind"` in `stewardWakeKinds` (all 13 kinds handled by `lung-steward`, matching `StewardRun.run` + `StewardWakes`) and may identify their project via `"project"`, `"project_slug"`, or `"project_id"` (or, for `blocked_digest_wake`, `"to"` when no project field is present), without an `"intent"` field.

Proved: `claimOf_carries`, `claimOf_times`, `claimOf_refuses_no_id`, `claimOf_refuses_no_project`, `claimOf_refuses_wrong_type`, `claimOf_steward_wake`, `isStewardWakeBody_all_kinds`, `claimOf_all_steward_wakes`, `claimOf_steward_wake_missing_project_refused`, `isStewardWakeBody_non_wake_false`, each beside a concrete witness. -/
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

/-- All 13 steward wake kinds dispatched by `lung-steward`. -/
def stewardWakeKinds : List String :=
  [ "outcome_wake"
  , "timer_wake"
  , "ask_answered"
  , "wake_hint"
  , "blocked_digest_wake"
  , "red_main_wake"
  , "kept_patch_wake"
  , "binary_landed_wake"
  , "host_roll_approved_wake"
  , "allowance_low_wake"
  , "provider_failure_wake"
  , "hygiene_wake"
  , "onboard_request"
  ]

/-- Closed predicate recognizing all 13 steward wake kind strings. -/
def isStewardWakeKind (k : String) : Bool :=
  stewardWakeKinds.contains k

/-- True when a claimed item's `body` is a steward wake message rather than a worker task. -/
def isStewardWakeBody (body : Json) : Bool :=
  match field body "kind" with
  | some (Json.str k) => isStewardWakeKind k
  | _ => false

/-- Resolve the project identifier for a steward wake body:
    prefer `"project"`, then `"project_slug"`, then `"project_id"`, and for `blocked_digest_wake` fall back to `"to"`.
    If `"project"` is present with a non-string type, fail with `wrongType "project"` rather than falling back. -/
private def wakeProjectOf (body : Json) (k : String) : Except Refusal String :=
  match field body "project" with
  | some _ => strOf body "project"
  | none =>
    match field body "project_slug" with
    | some _ => strOf body "project_slug"
    | none =>
      match field body "project_id" with
      | some _ => strOf body "project_id"
      | none =>
        if k == "blocked_digest_wake" then
          match field body "to" with
          | some _ => strOf body "to"
          | none => .error (.missing "project")
        else
          .error (.missing "project")

/-- **The claim**: the tick's line and the host that claimed it.
    `enq` and `dbNow` are optional whole seconds of the database clock: absent or `null` reads as `none` so a claim line written before they were added still decodes.
    Steward wakes (`isStewardWakeKind k`) carry `project` (or `project_slug` / `project_id`, or `to` for `blocked_digest_wake`) without `intent`; accept them with `intent := k`. -/
def claimOf (host : String) (line : Json) : Except Refusal ServePlan.Claim := do
  let id ← strOf line "claimed"
  let msg ← natOf line "msg"
  let gen ← natOf line "gen"
  let enq ← optNatOf line "enq"
  let dbNow ← optNatOf line "dbNow"
  let some body := field line "body" | .error (.missing "body")
  match field body "kind" with
  | some (Json.str k) =>
    if isStewardWakeKind k then
      let project ← wakeProjectOf body k
      let intent ← match field body "intent" with
        | some _ => strOf body "intent"
        | none => .ok k
      pure { id, msg, gen, project, intent, host, enq, dbNow }
    else
      let project ← strOf body "project"
      let intent ← strOf body "intent"
      pure { id, msg, gen, project, intent, host, enq, dbNow }
  | _ =>
    let project ← strOf body "project"
    let intent ← strOf body "intent"
    pure { id, msg, gen, project, intent, host, enq, dbNow }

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

/-- Every kind in `stewardWakeKinds` (all 13 steward wake kinds) is recognized by `isStewardWakeBody`. -/
theorem isStewardWakeBody_all_kinds (k : String) (hk : k ∈ stewardWakeKinds) :
    isStewardWakeBody (Json.mkObj [("kind", Json.str k)]) = true := by
  simp only [stewardWakeKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Every kind in `stewardWakeKinds` decodes cleanly through `claimOf` with `project_id` and no `intent`. -/
theorem claimOf_all_steward_wakes (k : String) (hk : k ∈ stewardWakeKinds) :
    claimOf "h1" (Json.mkObj [("claimed", "w1"), ("msg", 2), ("gen", 1),
      ("body", Json.mkObj [("kind", Json.str k), ("steward", "steward:proj"), ("project_id", "proj")])]) =
      .ok ⟨"w1", 2, 1, "proj", k, "h1", none, none⟩ := by
  simp only [stewardWakeKinds, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A steward wake without any project identifier (`project`, `project_slug`, `project_id`, or `to` for `blocked_digest_wake`) is refused fail-closed. -/
theorem claimOf_steward_wake_missing_project_refused :
    claimOf "h1" (Json.mkObj [("claimed", "w1"), ("msg", 2), ("gen", 1),
      ("body", Json.mkObj [("kind", "red_main_wake"), ("steward", "steward:proj")])]) = .error (.missing "project") := by
  rfl

/-- Non-wake bodies and unknown `kind` values return `false` from `isStewardWakeBody`. -/
theorem isStewardWakeBody_non_wake_false :
    isStewardWakeBody (Json.mkObj [("project", "lung"), ("intent", "make it")]) = false ∧
    isStewardWakeBody (Json.mkObj [("kind", "unknown_wake")]) = false := by
  exact ⟨rfl, rfl⟩

/-- Non-vacuity witnesses for `isStewardWakeBody_all_kinds` and `claimOf_all_steward_wakes` across all 13 kinds,
    plus `blocked_digest_wake` (`to` fallback) and `onboard_request` (`project_slug` fallback). -/
example :
    stewardWakeKinds.length = 13 ∧
    (stewardWakeKinds.all fun k => isStewardWakeBody (Json.mkObj [("kind", Json.str k)])) = true ∧
    (claimOf "h1" (Json.mkObj [("claimed", "w-bd"), ("msg", 3), ("gen", 1),
      ("body", Json.mkObj [("kind", "blocked_digest_wake"), ("to", "steward:proj")])])).isOk = true ∧
    (claimOf "h1" (Json.mkObj [("claimed", "w-ob"), ("msg", 4), ("gen", 1),
      ("body", Json.mkObj [("kind", "onboard_request"), ("project_slug", "proj"), ("project_id", "uuid-1")])])).isOk = true := by
  decide +kernel

end LungSpec.ServeRead
