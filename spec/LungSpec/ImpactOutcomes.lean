import LeanJson.Compat
import LungSpec.JsonRead
/-! # LungSpec.ImpactOutcomes: independent `OutcomeFact` records & source adapters (I-09, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/` and
does not import `VbmImpact.*` until `vbm-impact` is born in `witt3rd/vbm` and pinned in `.land/pins.lock`.

Translates independent lung outcome sources into typed `OutcomeFact` records while enforcing
`recorder_id ≠ acting_agent` (mirroring the Postgres `CHECK (recorder_id <> acting_agent)`
constraint on `impact_outcome`):
1. `.land/land-direct` landings (`landed`)
2. `BlockDigest` pool blocks (`blocked`)
3. `git revert` (`reverted`)
4. CI/RC red `main` (`red_main`)
5. Self-healing reopened incidents (`incident_reopened`)
6. Telemetry `(commit_sha, image_digest)` regressions (`regression`)
7. Accountable-human flags (`owner_flag`)

## What is proved (each conditional theorem has a `witness_*` beside it)
- `OutcomeKind.ofName_toName`, `OutcomeKind.mem_all`: closed 7-variant enumeration.
- `self_outcome_rejected`: an acting agent recording an outcome for its own action (`recorderId = actingAgent`) is refused.
- `recordOutcome_independent`: every accepted `OutcomeFact` satisfies `recorderId ≠ actingAgent` and non-empty identifiers.
- `harmful_kinds_emit_harmful`: `reverted`, `redMain`, `incidentReopened`, `regression`, and `ownerFlag` always emit `.harmful`.
- `rubber_stamped_never_clean`, `open_window_never_clean`: `landed` never emits `.clean` when `rubberStamped = true` or `windowClosed = false`.
- `ofJson_toJson`: fail-closed JSON round-trip for every valid `OutcomeFact`.

Generic: names no machine, network address, project, forge, or person.
incubating: candidate vbm-impact (generic `OutcomeKind`/`OutcomeFact` core; lung source adapters stay in `LungSpec`). -/

namespace LungSpec.ImpactOutcomes

open LeanJson.Compat
open LungSpec.Records (mkObj_get)

/-- Closed 7-variant outcome taxonomy matching `impact_outcome.outcome_kind`. -/
inductive OutcomeKind where
  | landed
  | blocked
  | reverted
  | redMain
  | incidentReopened
  | regression
  | ownerFlag
  deriving DecidableEq, Repr

namespace OutcomeKind

def all : List OutcomeKind :=
  [.landed, .blocked, .reverted, .redMain, .incidentReopened, .regression, .ownerFlag]

theorem mem_all (k : OutcomeKind) : k ∈ all := by
  cases k <;> simp [all]

def toName : OutcomeKind → String
  | .landed => "landed"
  | .blocked => "blocked"
  | .reverted => "reverted"
  | .redMain => "red_main"
  | .incidentReopened => "incident_reopened"
  | .regression => "regression"
  | .ownerFlag => "owner_flag"

def ofName? : String → Option OutcomeKind
  | "landed" => some .landed
  | "blocked" => some .blocked
  | "reverted" => some .reverted
  | "red_main" => some .redMain
  | "incident_reopened" => some .incidentReopened
  | "regression" => some .regression
  | "owner_flag" => some .ownerFlag
  | _ => none

theorem ofName_toName (k : OutcomeKind) : ofName? k.toName = some k := by
  cases k <;> rfl

/-- Harmful outcomes immediately lower autonomous `cut` and reset `streak`. -/
def isHarmful : OutcomeKind → Bool
  | .reverted => true
  | .redMain => true
  | .incidentReopened => true
  | .regression => true
  | .ownerFlag => true
  | .landed => false
  | .blocked => false

end OutcomeKind

/-- Typed refusal reasons for `ImpactOutcomes` validation and JSON decoding. -/
inductive Refusal where
  | notObject
  | missing (key : String)
  | wrongType (key : String)
  | emptyField (key : String)
  | unknownKind (raw : String)
  | selfOutcome (agentId : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Independent outcome fact recorded against an `impact_decision`. -/
structure OutcomeFact where
  outcomeId   : String
  decisionId  : String
  actingAgent : String
  recorderId  : String
  kind        : OutcomeKind
  riskRank    : Nat
  commitSha   : Option String := none
  imageDigest : Option String := none
  windowRef   : Option String := none
  createdAt   : Nat := 0
  deriving DecidableEq, Repr

/-- Independence and non-emptiness predicate enforced at the boundary. -/
def OutcomeFact.Independent (f : OutcomeFact) : Prop :=
  f.outcomeId ≠ "" ∧ f.decisionId ≠ "" ∧ f.actingAgent ≠ "" ∧ f.recorderId ≠ "" ∧
  f.recorderId ≠ f.actingAgent

/-- Fail-closed gate enforcing non-empty ids and `recorder_id ≠ acting_agent`. -/
def recordOutcome (f : OutcomeFact) : Except Refusal OutcomeFact :=
  if f.outcomeId == "" then .error (.emptyField "outcome_id")
  else if f.decisionId == "" then .error (.emptyField "decision_id")
  else if f.actingAgent == "" then .error (.emptyField "acting_agent")
  else if f.recorderId == "" then .error (.emptyField "recorder_id")
  else if f.recorderId == f.actingAgent then .error (.selfOutcome f.actingAgent)
  else .ok f

theorem self_outcome_rejected (f : OutcomeFact)
    (ho : f.outcomeId ≠ "") (hd : f.decisionId ≠ "")
    (ha : f.actingAgent ≠ "")
    (heq : f.recorderId = f.actingAgent) :
    recordOutcome f = .error (.selfOutcome f.actingAgent) := by
  simp [recordOutcome, ho, hd, ha, heq]

theorem recordOutcome_independent {f f' : OutcomeFact}
    (h : recordOutcome f = .ok f') : f'.Independent ∧ f' = f := by
  unfold recordOutcome at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · cases h
            refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩ <;> simp_all

/-! ## Source Adapters -/

def fromLanding (outcomeId decisionId actingAgent recorderId : String) (riskRank : Nat)
    (commitSha : String) (windowRef : Option String) (createdAt : Nat) : Except Refusal OutcomeFact :=
  recordOutcome ⟨outcomeId, decisionId, actingAgent, recorderId, .landed, riskRank, some commitSha, none, windowRef, createdAt⟩

def fromBlock (outcomeId decisionId actingAgent recorderId : String) (riskRank : Nat)
    (createdAt : Nat) : Except Refusal OutcomeFact :=
  recordOutcome ⟨outcomeId, decisionId, actingAgent, recorderId, .blocked, riskRank, none, none, none, createdAt⟩

def fromRevert (outcomeId decisionId actingAgent recorderId : String) (riskRank : Nat)
    (commitSha : String) (createdAt : Nat) : Except Refusal OutcomeFact :=
  recordOutcome ⟨outcomeId, decisionId, actingAgent, recorderId, .reverted, riskRank, some commitSha, none, none, createdAt⟩

def fromRedMain (outcomeId decisionId actingAgent recorderId : String) (riskRank : Nat)
    (commitSha : String) (createdAt : Nat) : Except Refusal OutcomeFact :=
  recordOutcome ⟨outcomeId, decisionId, actingAgent, recorderId, .redMain, riskRank, some commitSha, none, none, createdAt⟩

def fromIncidentReopened (outcomeId decisionId actingAgent recorderId : String) (riskRank : Nat)
    (windowRef : String) (createdAt : Nat) : Except Refusal OutcomeFact :=
  recordOutcome ⟨outcomeId, decisionId, actingAgent, recorderId, .incidentReopened, riskRank, none, none, some windowRef, createdAt⟩

def fromRegression (outcomeId decisionId actingAgent recorderId : String) (riskRank : Nat)
    (commitSha imageDigest : String) (createdAt : Nat) : Except Refusal OutcomeFact :=
  recordOutcome ⟨outcomeId, decisionId, actingAgent, recorderId, .regression, riskRank, some commitSha, some imageDigest, none, createdAt⟩

def fromOwnerFlag (outcomeId decisionId actingAgent recorderId : String) (riskRank : Nat)
    (createdAt : Nat) : Except Refusal OutcomeFact :=
  recordOutcome ⟨outcomeId, decisionId, actingAgent, recorderId, .ownerFlag, riskRank, none, none, none, createdAt⟩

/-! ## Learning Signal Projection -/

/-- Learning signal derived from an independent `OutcomeFact` and its decision context. -/
inductive LearnSignal where
  | harmful (riskRank : Nat)
  | clean (riskRank : Nat)
  | none
  deriving DecidableEq, Repr

/-- Project a validated `OutcomeFact` to a `LearnSignal`.
    Only `landed` after a closed observation window with a non-rubber-stamped human frontier answer
    produces `.clean`; any harmful outcome produces `.harmful`. -/
def toLearnSignal (f : OutcomeFact) (windowClosed humanFrontierAnswered rubberStamped : Bool) : LearnSignal :=
  if f.kind.isHarmful then .harmful f.riskRank
  else match f.kind with
    | .landed =>
        if windowClosed && humanFrontierAnswered && !rubberStamped then .clean f.riskRank
        else .none
    | _ => .none

theorem harmful_kinds_emit_harmful (f : OutcomeFact) (hk : f.kind.isHarmful = true)
    (wc hfa rs : Bool) : toLearnSignal f wc hfa rs = .harmful f.riskRank := by
  simp [toLearnSignal, hk]

theorem rubber_stamped_never_clean (f : OutcomeFact) (hk : f.kind = .landed)
    (wc hfa : Bool) : toLearnSignal f wc hfa true = .none := by
  simp [toLearnSignal, hk, OutcomeKind.isHarmful]

theorem open_window_never_clean (f : OutcomeFact) (hk : f.kind = .landed)
    (hfa rs : Bool) : toLearnSignal f false hfa rs = .none := by
  simp [toLearnSignal, hk, OutcomeKind.isHarmful]

/-! ## JSON Codec -/

private def optStrJson : Option String → Json
  | some s => Json.str s
  | none => Json.null

def OutcomeFact.fields (f : OutcomeFact) : List (String × Json) :=
  [ ("outcome_id", Json.str f.outcomeId)
  , ("decision_id", Json.str f.decisionId)
  , ("acting_agent", Json.str f.actingAgent)
  , ("recorder_id", Json.str f.recorderId)
  , ("outcome_kind", Json.str f.kind.toName)
  , ("risk_rank", (f.riskRank : Json))
  , ("commit_sha", optStrJson f.commitSha)
  , ("image_digest", optStrJson f.imageDigest)
  , ("window_ref", optStrJson f.windowRef)
  , ("created_at", (f.createdAt : Json))
  ]

def OutcomeFact.toJson (f : OutcomeFact) : Json := Json.mkObj f.fields

private def reqStr (j : Json) (k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .error _ => .error (.missing k)
  | .ok (.str s) => .ok s
  | .ok _ => .error (.wrongType k)

private def reqNat (j : Json) (k : String) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .error _ => .error (.missing k)
  | .ok v => match v.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType k)

private def optStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error (.wrongType k)

def OutcomeFact.ofJson (j : Json) : Except Refusal OutcomeFact := do
  match j with
  | .obj _ => pure ()
  | _ => throw .notObject
  let oid ← reqStr j "outcome_id"
  let did ← reqStr j "decision_id"
  let aa ← reqStr j "acting_agent"
  let rid ← reqStr j "recorder_id"
  let kraw ← reqStr j "outcome_kind"
  let k ← match OutcomeKind.ofName? kraw with
    | some k => .ok k
    | none => .error (.unknownKind kraw)
  let rr ← reqNat j "risk_rank"
  let sha ← optStr j "commit_sha"
  let img ← optStr j "image_digest"
  let wref ← optStr j "window_ref"
  let cat ← reqNat j "created_at"
  recordOutcome ⟨oid, did, aa, rid, k, rr, sha, img, wref, cat⟩

private theorem mkObj_is_obj (l : List (String × Json)) : ∃ m, Json.mkObj l = .obj m := ⟨_, rfl⟩

private theorem reqStr_mkObj (f : OutcomeFact) {k s : String}
    (hm : (k, Json.str s) ∈ f.fields) : reqStr f.toJson k = .ok s := by
  have hget := mkObj_get f.fields
    ["outcome_id", "decision_id", "acting_agent", "recorder_id", "outcome_kind",
     "risk_rank", "commit_sha", "image_digest", "window_ref", "created_at"]
    rfl (by decide) hm
  simp [OutcomeFact.toJson, reqStr, hget]

private theorem reqNat_mkObj (f : OutcomeFact) {k : String} {n : Nat}
    (hm : (k, (n : Json)) ∈ f.fields) : reqNat f.toJson k = .ok n := by
  have hget := mkObj_get f.fields
    ["outcome_id", "decision_id", "acting_agent", "recorder_id", "outcome_kind",
     "risk_rank", "commit_sha", "image_digest", "window_ref", "created_at"]
    rfl (by decide) hm
  simp [OutcomeFact.toJson, reqNat, hget, getNat_coe]

private theorem optStr_mkObj (f : OutcomeFact) {k : String} {v : Option String}
    (hm : (k, optStrJson v) ∈ f.fields) : optStr f.toJson k = .ok v := by
  have hget := mkObj_get f.fields
    ["outcome_id", "decision_id", "acting_agent", "recorder_id", "outcome_kind",
     "risk_rank", "commit_sha", "image_digest", "window_ref", "created_at"]
    rfl (by decide) hm
  cases v <;> simp [OutcomeFact.toJson, optStr, optStrJson, hget]

theorem ofJson_toJson {f : OutcomeFact} (h : recordOutcome f = .ok f) :
    OutcomeFact.ofJson f.toJson = .ok f := by
  have h1 : reqStr f.toJson "outcome_id" = .ok f.outcomeId := reqStr_mkObj f (by simp [OutcomeFact.fields])
  have h2 : reqStr f.toJson "decision_id" = .ok f.decisionId := reqStr_mkObj f (by simp [OutcomeFact.fields])
  have h3 : reqStr f.toJson "acting_agent" = .ok f.actingAgent := reqStr_mkObj f (by simp [OutcomeFact.fields])
  have h4 : reqStr f.toJson "recorder_id" = .ok f.recorderId := reqStr_mkObj f (by simp [OutcomeFact.fields])
  have h5 : reqStr f.toJson "outcome_kind" = .ok f.kind.toName := reqStr_mkObj f (by simp [OutcomeFact.fields])
  have h6 : reqNat f.toJson "risk_rank" = .ok f.riskRank := reqNat_mkObj f (by simp [OutcomeFact.fields])
  have h7 : optStr f.toJson "commit_sha" = .ok f.commitSha := optStr_mkObj f (by simp [OutcomeFact.fields])
  have h8 : optStr f.toJson "image_digest" = .ok f.imageDigest := optStr_mkObj f (by simp [OutcomeFact.fields])
  have h9 : optStr f.toJson "window_ref" = .ok f.windowRef := optStr_mkObj f (by simp [OutcomeFact.fields])
  have h10 : reqNat f.toJson "created_at" = .ok f.createdAt := reqNat_mkObj f (by simp [OutcomeFact.fields])
  have hobj : ∃ m, f.toJson = .obj m := mkObj_is_obj f.fields
  obtain ⟨m, hm⟩ := hobj
  unfold OutcomeFact.ofJson
  rw [hm]
  simp only [bind, Except.bind, ← hm, h1, h2, h3, h4, h5,
    OutcomeKind.ofName_toName, h6, h7, h8, h9, h10, h]

/-! ## Non-vacuity Witnesses -/

/-- Acting agent attempting to record `landed` for its own action is rejected. -/
theorem witness_self_outcome_rejected :
    fromLanding "out-1" "dec-1" "agent-1" "agent-1" 2 "abc123" none 1000 =
      .error (.selfOutcome "agent-1") := by
  decide

/-- Independent recorder recording `red_main` for `agent-1` succeeds. -/
theorem witness_independent_red_main :
    fromRedMain "out-2" "dec-1" "agent-1" "ci-runner" 1 "abc123" 2000 =
      .ok ⟨"out-2", "dec-1", "agent-1", "ci-runner", .redMain, 1, some "abc123", none, none, 2000⟩ := by
  decide

/-- `reverted` emits `.harmful` regardless of window/answer flags. -/
theorem witness_harmful_reverted :
    toLearnSignal ⟨"out-3", "dec-2", "agent-1", "git-watcher", .reverted, 2, some "def456", none, none, 3000⟩
      true true false = .harmful 2 := by
  decide

/-- Rubber-stamped `landed` never emits `.clean`. -/
theorem witness_rubber_stamped_never_clean :
    toLearnSignal ⟨"out-4", "dec-3", "agent-1", "lander", .landed, 2, some "ghi789", none, none, 4000⟩
      true true true = .none := by
  decide

/-- Open window `landed` never emits `.clean`. -/
theorem witness_open_window_never_clean :
    toLearnSignal ⟨"out-5", "dec-4", "agent-1", "lander", .landed, 2, some "jkl012", none, none, 5000⟩
      false true false = .none := by
  decide

/-- JSON round-trip witness for a validated `OutcomeFact`. -/
theorem witness_json_roundtrip :
    let f : OutcomeFact := ⟨"out-6", "dec-5", "agent-1", "telemetry-join", .regression, 1,
      some "sha1", some "img1", some "win-1", 6000⟩
    OutcomeFact.ofJson f.toJson = .ok f :=
  ofJson_toJson (by decide)

end LungSpec.ImpactOutcomes
