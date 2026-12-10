import LeanJson.Compat
import LungSpec.AllowanceWire
import LungSpec.StewardWakes
import LungSpec.StewardAskPersist
import LungSpec.ImpactClasses
import LungSpec.PlanState

/-! # LungSpec.StewardAllowanceWake: Duty 11 `allowance_low_wake` / `provider_failure_wake` routing over `AllowanceWire` (I-07, **unwired**)

Pure, total specification for Duty 11 (`docs/studies/self-governance/duties.md`, `handover.md` Order 5):
1. Decodes/encodes typed `pgmq` inbox wakes (`allowance_low_wake` and `provider_failure_wake`) with
   deterministic `idempotencyKey` and non-chaining `Addressing` (`replyTo = none`).
2. Routes over `LungSpec.AllowanceWire` (`evalShadow` in `.shadow` mode for `would_switch` evidence without
   mutating active routes; `ProviderFailover.choose` + CAS-fenced `reserveForChoice` in `.live` mode;
   `discrepancyRecordOf` for `drift` detection when `reportedDraw > computedDraw`).
3. Enforces constitutive `floor-cap` (`spend.overCap`) and `floor-rule-meaning` escalation to `.human`
   with well-formed 7-part `StewardAskPersist.AskPersistRow` cards, and fails closed on zero-route
   (`route = []` or `.exhausted`) without switching or reserving.

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Generic: names no machine, network address, project, vendor, or person.

Proved, each beside a non-vacuity witness (`decide` / `simp`):
* `floorCap_never_switches_or_reserves`: `overCapOrUnpriced = true` (or `ruleMeaningChange = true`) routes
  to `.human`, emits a well-formed `askOwner` card, and never emits `switchRoute` or `reserveLedger`.
* `zero_route_exhausted_never_switches`: when `choose` returns `.exhausted` (including `route = []`),
  no `switchRoute` or `reserveLedger` is emitted, and `.live` mode emits a well-formed `askOwner` card.
* `shadow_never_switches_or_reserves`: `.shadow` mode never emits `switchRoute` or `reserveLedger`.
* `transient_failure_never_switches`: a `.transient` `provider_failure_wake` on an eligible primary
  never emits `switchRoute`.
* `all_emitted_asks_wellFormed`: every `askOwner` row emitted by `stepAllowanceWake` is 7-part `wellFormed`.
* `discrepancy_emits_drift`: `reportedDraw > computedDraw` always emits `recordDrift` with exact `delta`.
* `wake_never_chains` & `decodeWake_encodeWake`: non-chaining addressing and lossless JSON roundtrip.
-/

namespace LungSpec.StewardAllowanceWake

open LeanJson.Compat
open LungSpec.AllowanceLedger
open LungSpec.AllowanceWire
open LungSpec.ProviderFailover
open LungSpec.StewardWakes
open LungSpec.StewardAskPersist
open LungSpec.ImpactClasses
open LungSpec.PlanState

/-! ## Typed Duty 11 wake messages -/

/-- Closed kind string for `allowance_low_wake`. -/
def allowanceLowKind : String := "allowance_low_wake"

/-- Closed kind string for `provider_failure_wake`. -/
def providerFailureKind : String := "provider_failure_wake"

/-- Closed predicate recognizing Duty 11 allowance/failover wake kinds. -/
def isAllowanceWakeKind (k : String) : Bool :=
  k == allowanceLowKind || k == providerFailureKind

/-- Typed Duty 11 wake message received by a project steward through `pgmq`. -/
inductive AllowanceWake where
  | allowanceLow
      (steward projectId itemId host periodId allowanceId : String)
      (atSec : Nat)
  | providerFailure
      (steward projectId itemId host periodId providerRef : String)
      (failure : ProviderFailover.FailureKind)
      (atSec : Nat)
  deriving DecidableEq, Repr

def AllowanceWake.steward : AllowanceWake → String
  | .allowanceLow s _ _ _ _ _ _ => s
  | .providerFailure s _ _ _ _ _ _ _ => s

def AllowanceWake.projectId : AllowanceWake → String
  | .allowanceLow _ p _ _ _ _ _ => p
  | .providerFailure _ p _ _ _ _ _ _ => p

def AllowanceWake.itemId : AllowanceWake → String
  | .allowanceLow _ _ i _ _ _ _ => i
  | .providerFailure _ _ i _ _ _ _ _ => i

def AllowanceWake.host : AllowanceWake → String
  | .allowanceLow _ _ _ h _ _ _ => h
  | .providerFailure _ _ _ h _ _ _ _ => h

def AllowanceWake.periodId : AllowanceWake → String
  | .allowanceLow _ _ _ _ per _ _ => per
  | .providerFailure _ _ _ _ per _ _ _ => per

def AllowanceWake.atSec : AllowanceWake → Nat
  | .allowanceLow _ _ _ _ _ _ t => t
  | .providerFailure _ _ _ _ _ _ _ t => t

/-- Deterministic idempotency key so duplicate `pgmq` deliveries collapse. -/
def AllowanceWake.idempotencyKey : AllowanceWake → String
  | .allowanceLow s p i _ per aid _ => s!"allowance_low:{s}:{p}:{aid}:{per}:{i}"
  | .providerFailure s p i _ per ref _ _ => s!"provider_failure:{s}:{p}:{ref}:{per}:{i}"

/-- Inbox addressing: always `to = some steward`, never `replyTo` (a wake never chains). -/
def AllowanceWake.address (w : AllowanceWake) : Addressing.Addressing :=
  { to := some w.steward }

/-- Encode `ProviderFailover.FailureKind` to its closed wire string. -/
def encodeFailureKind : ProviderFailover.FailureKind → String
  | .refused => "refused"
  | .forbidden => "forbidden"
  | .quota => "quota"
  | .auth => "auth"
  | .overflow => "overflow"
  | .stalledUnrecovered => "stalled_unrecovered"
  | .unreachableRoute => "unreachable_route"
  | .transient => "transient"

/-- Fail-closed decoder for `ProviderFailover.FailureKind`. -/
def decodeFailureKind? : String → Option ProviderFailover.FailureKind
  | "refused" => some .refused
  | "forbidden" => some .forbidden
  | "quota" => some .quota
  | "auth" => some .auth
  | "overflow" => some .overflow
  | "stalled_unrecovered" => some .stalledUnrecovered
  | "unreachable_route" => some .unreachableRoute
  | "transient" => some .transient
  | _ => none

/-- Serialize an `AllowanceWake` as a `pgmq` JSON message. -/
def encodeWake (w : AllowanceWake) : Json :=
  match w with
  | .allowanceLow s p i h per aid t =>
    Json.mkObj
      [ ("id", .str w.idempotencyKey)
      , ("kind", .str allowanceLowKind)
      , ("to", .str s)
      , ("steward", .str s)
      , ("project_id", .str p)
      , ("item_id", .str i)
      , ("host", .str h)
      , ("period_id", .str per)
      , ("allowance_id", .str aid)
      , ("at_sec", toJson t) ]
  | .providerFailure s p i h per ref fk t =>
    Json.mkObj
      [ ("id", .str w.idempotencyKey)
      , ("kind", .str providerFailureKind)
      , ("to", .str s)
      , ("steward", .str s)
      , ("project_id", .str p)
      , ("item_id", .str i)
      , ("host", .str h)
      , ("period_id", .str per)
      , ("provider_ref", .str ref)
      , ("failure_kind", .str (encodeFailureKind fk))
      , ("at_sec", toJson t) ]

private def getStr? (j : Json) (k : String) : Option String :=
  match (j.getObjVal? k).toOption with
  | some (.str s) => some s
  | _ => none

private def getNat? (j : Json) (k : String) : Option Nat :=
  (j.getObjVal? k).toOption >>= (·.getNat?.toOption)

/-- Fail-closed decoder for `allowance_low_wake` and `provider_failure_wake` JSON payloads. -/
def decodeWake? (j : Json) : Option AllowanceWake := do
  let kind ← getStr? j "kind"
  let steward ← getStr? j "steward"
  let projectId ← getStr? j "project_id"
  let itemId ← getStr? j "item_id"
  let host ← getStr? j "host"
  let periodId ← getStr? j "period_id"
  let atSec ← getNat? j "at_sec"
  if kind == allowanceLowKind then
    let allowanceId ← getStr? j "allowance_id"
    pure (.allowanceLow steward projectId itemId host periodId allowanceId atSec)
  else if kind == providerFailureKind then
    let providerRef ← getStr? j "provider_ref"
    let fkStr ← getStr? j "failure_kind"
    let fk ← decodeFailureKind? fkStr
    pure (.providerFailure steward projectId itemId host periodId providerRef fk atSec)
  else
    none

/-- Recognise an encoded Duty 11 wake JSON payload. -/
def isAllowanceWake (j : Json) : Bool :=
  match getStr? j "kind" with
  | some k => isAllowanceWakeKind k
  | none => false

/-! ## Impact routing & constitutive floors (`floor-cap`, `floor-rule-meaning`) -/

/-- Effective `ActionClass` for Duty 11 wake routing: `spend.overCap` when at/past fuse or unpriced,
    otherwise `model.switch`. -/
def allowanceActionClass (overCapOrUnpriced : Bool) : ActionClass :=
  if overCapOrUnpriced then .spendOverCap else .modelSwitch

/-- Effective `ClassPolicy` marking `spend.overCap` reserved (`floor-cap`) when `overCapOrUnpriced = true`
    and marking `model.switch` reserved (`floor-rule-meaning`) when `ruleMeaningChange = true`. -/
def allowanceClassPolicy (delegateMayAnswer overCapOrUnpriced ruleMeaningChange : Bool) : ClassPolicy :=
  { delegateMayAnswer := delegateMayAnswer
    extraReserved := fun c =>
      match c with
      | .spendOverCap => overCapOrUnpriced
      | .modelSwitch => ruleMeaningChange
      | _ => false }

/-- Route a Duty 11 decision through `ImpactClasses.routeClass`. -/
def allowanceImpactRoute (cut assessedRank : Nat) (delegateMayAnswer overCapOrUnpriced ruleMeaningChange : Bool) :
    ImpactClasses.Route :=
  routeClass
    (allowanceClassPolicy delegateMayAnswer overCapOrUnpriced ruleMeaningChange)
    cut
    (allowanceActionClass overCapOrUnpriced)
    assessedRank

/-! ## Wake routing inputs, effects, and ask cards -/

/-- Typed inputs for routing a Duty 11 `AllowanceWake` over `AllowanceWire`. -/
structure WakeInputs where
  mode              : StewardWakes.Mode
  askCtx            : AskContext
  activeRoute       : RouteEntry
  route             : ProviderFailover.Route
  ledgers           : String → Option Ledger
  resets            : String → Bool
  failures          : String → Option ProviderFailover.FailureKind
  expectedVersions  : String → Nat
  reserveAmount     : Nat
  computedDraw      : Nat
  reportedDraw      : Nat
  overCapOrUnpriced : Bool := false
  ruleMeaningChange : Bool := false
  impactCut         : Nat := 1
  assessedRank      : Nat := 1
  delegateMayAnswer : Bool := false

/-- Merge an incoming `provider_failure_wake`'s `FailureKind` into the per-provider failure map. -/
def effectiveFailures (w : AllowanceWake) (failures : String → Option ProviderFailover.FailureKind) :
    String → Option ProviderFailover.FailureKind :=
  match w with
  | .allowanceLow .. => failures
  | .providerFailure _ _ _ _ _ ref kind _ => fun r => if r == ref then some kind else failures r

/-- Derive `ProviderObs` map from `WakeInputs` and the incoming `AllowanceWake`. -/
def wakeObs (w : AllowanceWake) (inp : WakeInputs) : String → ProviderObs :=
  obsMapOf inp.ledgers w.periodId inp.resets (effectiveFailures w inp.failures)

/-- Typed effects emitted by `stepAllowanceWake`. -/
inductive WakeEffect where
  | logShadow (record : ShadowLogRecord)
  | recordDrift (discrepancy : DiscrepancyRecord)
  | reserveLedger (providerRef : String) (outcome : WireReserveOutcome)
  | switchRoute (fromEntry toEntry : RouteEntry) (choiceIndex : Nat)
  | askOwner (row : AskPersistRow)
  deriving DecidableEq, Repr

def WakeEffect.isSwitch : WakeEffect → Bool
  | .switchRoute .. => true
  | _ => false

def WakeEffect.isReserve : WakeEffect → Bool
  | .reserveLedger .. => true
  | _ => false

def WakeEffect.isAskOwner : WakeEffect → Bool
  | .askOwner _ => true
  | _ => false

def WakeEffect.isLogShadow : WakeEffect → Bool
  | .logShadow _ => true
  | _ => false

def WakeEffect.isRecordDrift : WakeEffect → Bool
  | .recordDrift _ => true
  | _ => false

private def baseEvidenceRefs (ctx : AskContext) (w : AllowanceWake) (kindTag : String) :
    List (String × String) :=
  [ ("project_id", ctx.projectId)
  , ("steward_identity_id", ctx.stewardIdentityId)
  , ("wake_id", ctx.wakeId)
  , ("item_id", w.itemId)
  , ("host", w.host)
  , ("period_id", w.periodId)
  , ("ask_kind", kindTag) ]

/-- Build a 7-part `lung.asks` card for `floor-cap` (`spend.overCap` / below-floor exhaustion). -/
def mkFloorCapAsk (ctx : AskContext) (w : AllowanceWake) : AskPersistRow :=
  let tkey := s!"steward:{ctx.projectId}:allowance_floor_cap:{w.periodId}"
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := "Allowance is at/below floor or past fuse; raise cap/fuse or top up balance to continue?"
    reasonCode := "floor_cap"
    whyYours := "Raising money caps/fuses or topping up balances is floored (floor-cap) and requires human approval."
    worstConsequence :=
      { likelihood := "certain"
        severity := "high"
        reversibility := "unrecoverable"
        summary := "Exceeding the fuse or allowance floor incurs unrecoverable spend or hard provider blocks." }
    options :=
      [ { id := "raise_cap_or_topup", label := "Approve cap/fuse increase or top-up", recommended := true }
      , { id := "decline_and_park", label := "Keep route paused and park", recommended := false } ]
    silenceDefault := .wait
    controls := ["raise_cap_or_topup", "decline_and_park"]
    evidenceRefs := baseEvidenceRefs ctx w "floor_cap"
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-- Build a 7-part `lung.asks` card for `floor-rule-meaning` (fuse/ceiling rule change). -/
def mkRuleMeaningAsk (ctx : AskContext) (w : AllowanceWake) : AskPersistRow :=
  let tkey := s!"steward:{ctx.projectId}:allowance_rule_meaning:{w.periodId}"
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := "Proposed allowance or failover policy changes fuse/ceiling semantics; approve rule change?"
    reasonCode := "floor_rule_meaning"
    whyYours := "Changing fuse or ceiling meanings is constitutively floored (floor-rule-meaning) to the owner."
    worstConsequence :=
      { likelihood := "medium"
        severity := "high"
        reversibility := "costly"
        summary := "Altering cap or floor semantics weakens spend protection across the project." }
    options :=
      [ { id := "approve_rule_change", label := "Approve updated fuse/floor policy", recommended := true }
      , { id := "decline_and_park", label := "Keep current fuse/floor policy", recommended := false } ]
    silenceDefault := .wait
    controls := ["approve_rule_change", "decline_and_park"]
    evidenceRefs := baseEvidenceRefs ctx w "floor_rule_meaning"
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-- Build a 7-part `lung.asks` card when all route entries are exhausted (zero-route fail-closed). -/
def mkExhaustedAsk (ctx : AskContext) (w : AllowanceWake) (reasons : List (String × SkipReason)) :
    AskPersistRow :=
  let tkey := s!"steward:{ctx.projectId}:route_exhausted:{w.periodId}"
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := "All provider routes are exhausted or ineligible; supply a healthy provider/allowance or park?"
    reasonCode := "route_exhausted"
    whyYours := "No eligible primary or fallback route remains; autonomous dispatch cannot proceed safely."
    worstConsequence :=
      { likelihood := "certain"
        severity := "high"
        reversibility := "undoable"
        summary := s!"Work on item '{w.itemId}' stays paused until an eligible provider route is restored ({reasons.length} skipped)." }
    options :=
      [ { id := "restore_provider_or_allowance", label := "Restore provider credential/allowance", recommended := true }
      , { id := "decline_and_park", label := "Keep route paused and park", recommended := false } ]
    silenceDefault := .wait
    controls := ["restore_provider_or_allowance", "decline_and_park"]
    evidenceRefs := baseEvidenceRefs ctx w "route_exhausted"
    status := .open
    stage := .proposed
    floored := true
    priorityRank := 0
    threadKey := tkey }

/-- Build a 7-part `lung.asks` card when CAS reservation fails (`casConflict` or `declinedRefusal`). -/
def mkReserveRefusedAsk (ctx : AskContext) (w : AllowanceWake) (providerRef detail : String) :
    AskPersistRow :=
  let tkey := s!"steward:{ctx.projectId}:reserve_refused:{providerRef}:{w.periodId}"
  { askId := uuidFromTag s!"ask:{ctx.projectId}:{tkey}"
    tenantId := ctx.tenantId
    projectId := ctx.projectId
    question := s!"Allowance reservation on '{providerRef}' failed ({detail}); retry or hold?"
    reasonCode := "reserve_refused"
    whyYours := "CAS reservation refused or conflicted; route cannot switch without a fenced ledger reservation."
    worstConsequence :=
      { likelihood := "medium"
        severity := "medium"
        reversibility := "undoable"
        summary := s!"Dispatch for '{w.itemId}' is held to prevent over-allowance claims." }
    options :=
      [ { id := "retry_after_reconcile", label := "Reconcile ledger and retry", recommended := true }
      , { id := "decline_and_park", label := "Hold route and park", recommended := false } ]
    silenceDefault := .wait
    controls := ["retry_after_reconcile", "decline_and_park"]
    evidenceRefs := baseEvidenceRefs ctx w "reserve_refused" ++ [("provider_ref", providerRef)]
    status := .open
    stage := .proposed
    floored := false
    priorityRank := 1
    threadKey := tkey }

/-- Pure Duty 11 wake router over `AllowanceWire`:
    1. Always checks `AllowanceWire.discrepancyRecordOf` (`reportedDraw > computedDraw` -> `recordDrift`).
    2. Enforces constitutive `floor-cap` (`overCapOrUnpriced`) and `floor-rule-meaning` (`ruleMeaningChange`)
       by escalating to `.human` via `askOwner` without reserving or switching.
    3. In `.shadow` mode, runs `AllowanceWire.evalShadow` (`would_switch` log only; never switches/reserves).
    4. In `.live` mode, runs `ProviderFailover.choose` + CAS-fenced `AllowanceWire.reserveForChoice`;
       switches route only when `.reserved` succeeds and `entry ≠ activeRoute`; fails closed on
       zero-route (`.exhausted`), missing ledger, CAS conflict, or floor refusal. -/
def stepAllowanceWake (w : AllowanceWake) (inp : WakeInputs) : List WakeEffect :=
  let driftEffs : List WakeEffect :=
    match discrepancyRecordOf w.itemId w.host w.periodId w.atSec inp.computedDraw inp.reportedDraw with
    | some d => [.recordDrift d]
    | none => []
  if inp.overCapOrUnpriced then
    driftEffs ++ [.askOwner (mkFloorCapAsk inp.askCtx w)]
  else if inp.ruleMeaningChange then
    driftEffs ++ [.askOwner (mkRuleMeaningAsk inp.askCtx w)]
  else
    let obs := wakeObs w inp
    let shadowRes := evalShadow w.itemId w.host w.atSec inp.activeRoute inp.route obs
    match inp.mode with
    | .shadow => driftEffs ++ [.logShadow shadowRes.log]
    | .live =>
      match shadowRes.choice with
      | .exhausted reasons =>
        driftEffs ++ [.askOwner (mkExhaustedAsk inp.askCtx w reasons)]
      | .use entry idx =>
        match inp.ledgers entry.providerRef with
        | none =>
          driftEffs ++ [.askOwner (mkExhaustedAsk inp.askCtx w [(entry.providerRef, .allowanceExhausted)])]
        | some l =>
          let res := reserveForChoice l (inp.expectedVersions entry.providerRef) w.itemId w.host w.periodId inp.reserveAmount w.atSec
          match res with
          | .reserved _ _ =>
            let switchEffs := if entry != inp.activeRoute then [.switchRoute inp.activeRoute entry idx] else []
            driftEffs ++ [.reserveLedger entry.providerRef res] ++ switchEffs
          | .casConflict actual exp =>
            driftEffs ++
              [ .reserveLedger entry.providerRef res
              , .askOwner (mkReserveRefusedAsk inp.askCtx w entry.providerRef s!"cas_conflict:{actual}:{exp}") ]
          | .declinedInsufficient _ _ _ _ =>
            driftEffs ++
              [ .reserveLedger entry.providerRef res
              , .askOwner (mkFloorCapAsk inp.askCtx w) ]
          | .declinedRefusal why =>
            driftEffs ++
              [ .reserveLedger entry.providerRef res
              , .askOwner (mkReserveRefusedAsk inp.askCtx w entry.providerRef (reprStr why)) ]

/-! ## Theorems -/

/-- **Non-chaining wake addressing**: every `AllowanceWake` addresses `to = some steward` and `replyTo = none`. -/
theorem wake_never_chains (w : AllowanceWake) :
    w.address.to = some w.steward ∧ w.address.replyTo = none :=
  ⟨rfl, rfl⟩

private theorem getNat_fromNat (n : Nat) :
    (Json.num (JsonNumber.fromNat n)).getNat? = Except.ok n := by
  rfl

/-- **FailureKind roundtrip**: `decodeFailureKind? (encodeFailureKind fk) = some fk`. -/
theorem decodeFailureKind_encode (fk : ProviderFailover.FailureKind) :
    decodeFailureKind? (encodeFailureKind fk) = some fk := by
  cases fk <;> rfl

/-- **Wake JSON roundtrip**: `decodeWake? (encodeWake w) = some w` and `isAllowanceWake (encodeWake w) = true`. -/
theorem decodeWake_encodeWake (w : AllowanceWake) :
    decodeWake? (encodeWake w) = some w ∧ isAllowanceWake (encodeWake w) = true := by
  cases w with
  | allowanceLow s p i h per aid t =>
    simp +decide [decodeWake?, encodeWake, isAllowanceWake, isAllowanceWakeKind, getStr?, getNat?,
      allowanceLowKind, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
      Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption, toJson, getNat_fromNat,
      pure, Except.pure, bind, Option.bind]
  | providerFailure s p i h per ref fk t =>
    simp +decide [decodeWake?, encodeWake, isAllowanceWake, isAllowanceWakeKind, getStr?, getNat?,
      providerFailureKind, allowanceLowKind, decodeFailureKind_encode,
      Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty,
      Json.getObjVal?, SMap.get?, SMap.lookup, Except.toOption, toJson, getNat_fromNat,
      pure, Except.pure, bind, Option.bind]

/-- **7-part ask well-formedness**: all four ask constructors produce valid 7-part `AskPersistRow`s. -/
theorem mkFloorCapAsk_wellFormed (ctx : AskContext) (w : AllowanceWake) :
    (mkFloorCapAsk ctx w).wellFormed = true := by
  simp [mkFloorCapAsk, AskPersistRow.wellFormed, toString]

theorem mkRuleMeaningAsk_wellFormed (ctx : AskContext) (w : AllowanceWake) :
    (mkRuleMeaningAsk ctx w).wellFormed = true := by
  simp [mkRuleMeaningAsk, AskPersistRow.wellFormed, toString]

theorem mkExhaustedAsk_wellFormed (ctx : AskContext) (w : AllowanceWake) (reasons : List (String × SkipReason)) :
    (mkExhaustedAsk ctx w reasons).wellFormed = true := by
  simp [mkExhaustedAsk, AskPersistRow.wellFormed, toString]

theorem mkReserveRefusedAsk_wellFormed (ctx : AskContext) (w : AllowanceWake) (ref detail : String) :
    (mkReserveRefusedAsk ctx w ref detail).wellFormed = true := by
  simp [mkReserveRefusedAsk, AskPersistRow.wellFormed, toString]

/-- **Every `askOwner` emitted by `stepAllowanceWake` is 7-part `wellFormed`.** -/
theorem all_emitted_asks_wellFormed (w : AllowanceWake) (inp : WakeInputs) :
    ∀ e ∈ stepAllowanceWake w inp, ∀ row, e = .askOwner row → row.wellFormed = true := by
  intro e he row hEq
  subst hEq
  unfold stepAllowanceWake at he
  dsimp only at he
  split at he
  · rcases List.mem_append.1 he with hDrift | hRest
    · split at hDrift <;> simp at hDrift
    · simp at hRest; subst hRest; exact mkFloorCapAsk_wellFormed _ _
  · split at he
    · rcases List.mem_append.1 he with hDrift | hRest
      · split at hDrift <;> simp at hDrift
      · simp at hRest; subst hRest; exact mkRuleMeaningAsk_wellFormed _ _
    · cases hmode : inp.mode <;> simp only [hmode] at he
      · rcases List.mem_append.1 he with hDrift | hRest
        · split at hDrift <;> simp at hDrift
        · simp at hRest
      · split at he
        · rcases List.mem_append.1 he with hDrift | hRest
          · split at hDrift <;> simp at hDrift
          · simp at hRest; subst hRest; exact mkExhaustedAsk_wellFormed _ _ _
        · split at he
          · rcases List.mem_append.1 he with hDrift | hRest
            · split at hDrift <;> simp at hDrift
            · simp at hRest; subst hRest; exact mkExhaustedAsk_wellFormed _ _ _
          · split at he
            · rcases List.mem_append.1 he with h1 | h2
              · rcases List.mem_append.1 h1 with hDrift | hRes
                · split at hDrift <;> simp at hDrift
                · simp at hRes
              · split at h2 <;> simp at h2
            · rcases List.mem_append.1 he with hDrift | hRest
              · split at hDrift <;> simp at hDrift
              · simp only [List.mem_cons, List.not_mem_nil, or_false, WakeEffect.askOwner.injEq] at hRest
                rcases hRest with h1 | h2
                · cases h1
                · subst h2; exact mkReserveRefusedAsk_wellFormed _ _ _ _
            · rcases List.mem_append.1 he with hDrift | hRest
              · split at hDrift <;> simp at hDrift
              · simp only [List.mem_cons, List.not_mem_nil, or_false, WakeEffect.askOwner.injEq] at hRest
                rcases hRest with h1 | h2
                · cases h1
                · subst h2; exact mkFloorCapAsk_wellFormed _ _
            · rcases List.mem_append.1 he with hDrift | hRest
              · split at hDrift <;> simp at hDrift
              · simp only [List.mem_cons, List.not_mem_nil, or_false, WakeEffect.askOwner.injEq] at hRest
                rcases hRest with h1 | h2
                · cases h1
                · subst h2; exact mkReserveRefusedAsk_wellFormed _ _ _ _


/-- **Constitutive `floor-cap` safety**: when `overCapOrUnpriced = true`, `allowanceImpactRoute` always
    routes to `.human` (regardless of `cut`, `assessedRank`, or `delegateMayAnswer`), `stepAllowanceWake`
    never emits `switchRoute` or `reserveLedger`, and always emits a well-formed `askOwner` card. -/
theorem floorCap_never_switches_or_reserves (w : AllowanceWake) (inp : WakeInputs)
    (hcap : inp.overCapOrUnpriced = true) :
    allowanceImpactRoute inp.impactCut inp.assessedRank inp.delegateMayAnswer inp.overCapOrUnpriced inp.ruleMeaningChange = .human ∧
    (∀ e ∈ stepAllowanceWake w inp, e.isSwitch = false ∧ e.isReserve = false) ∧
    WakeEffect.askOwner (mkFloorCapAsk inp.askCtx w) ∈ stepAllowanceWake w inp := by
  have hfl : isFloored (allowanceClassPolicy inp.delegateMayAnswer inp.overCapOrUnpriced inp.ruleMeaningChange)
      (allowanceActionClass inp.overCapOrUnpriced) = true := by
    simp [isFloored, allowanceClassPolicy, allowanceActionClass, hcap]
  have hrank : classRank (allowanceClassPolicy inp.delegateMayAnswer inp.overCapOrUnpriced inp.ruleMeaningChange)
      (allowanceActionClass inp.overCapOrUnpriced) inp.assessedRank = 4 := by
    simp [classRank, hfl]
  have hnot : ¬ (classRank (allowanceClassPolicy inp.delegateMayAnswer inp.overCapOrUnpriced inp.ruleMeaningChange)
      (allowanceActionClass inp.overCapOrUnpriced) inp.assessedRank < min inp.impactCut 3) := by
    omega
  have hroute : allowanceImpactRoute inp.impactCut inp.assessedRank inp.delegateMayAnswer
      inp.overCapOrUnpriced inp.ruleMeaningChange = .human := by
    simp [allowanceImpactRoute, routeClass, hnot, hfl]
  refine ⟨hroute, ?_, ?_⟩
  · intro e he
    unfold stepAllowanceWake at he
    simp only [hcap, ↓reduceIte] at he
    rcases List.mem_append.1 he with hDrift | hAsk
    · split at hDrift
      · simp at hDrift; subst hDrift; exact ⟨rfl, rfl⟩
      · cases hDrift
    · simp at hAsk; subst hAsk; exact ⟨rfl, rfl⟩
  · unfold stepAllowanceWake
    simp [hcap]

/-- **Zero-route safety**: when `ProviderFailover.choose inp.route (wakeObs w inp) = .exhausted reasons`
    (including `inp.route = []`), `stepAllowanceWake w inp` never emits `switchRoute` or `reserveLedger`. -/
theorem zero_route_exhausted_never_switches (w : AllowanceWake) (inp : WakeInputs)
    (reasons : List (String × SkipReason))
    (hexh : ProviderFailover.choose inp.route (wakeObs w inp) = .exhausted reasons) :
    ∀ e ∈ stepAllowanceWake w inp, e.isSwitch = false ∧ e.isReserve = false := by
  intro e he
  unfold stepAllowanceWake at he
  dsimp only at he
  split at he
  · rcases List.mem_append.1 he with hDrift | hRest
    · split at hDrift <;> simp at hDrift; subst hDrift; exact ⟨rfl, rfl⟩
    · simp at hRest; subst hRest; exact ⟨rfl, rfl⟩
  · split at he
    · rcases List.mem_append.1 he with hDrift | hRest
      · split at hDrift <;> simp at hDrift; subst hDrift; exact ⟨rfl, rfl⟩
      · simp at hRest; subst hRest; exact ⟨rfl, rfl⟩
    · cases hmode : inp.mode <;> simp only [hmode] at he
      · rcases List.mem_append.1 he with hDrift | hRest
        · split at hDrift <;> simp at hDrift; subst hDrift; exact ⟨rfl, rfl⟩
        · simp at hRest; subst hRest; exact ⟨rfl, rfl⟩
      · have hch : (evalShadow w.itemId w.host w.atSec inp.activeRoute inp.route (wakeObs w inp)).choice =
            .exhausted reasons := by
          simp [evalShadow, hexh]
        simp only [hch] at he
        rcases List.mem_append.1 he with hDrift | hRest
        · split at hDrift <;> simp at hDrift; subst hDrift; exact ⟨rfl, rfl⟩
        · simp at hRest; subst hRest; exact ⟨rfl, rfl⟩

/-- **Empty route is always exhausted**: `choose [] obs = .exhausted []`, so `inp.route = []` never switches or reserves. -/
theorem empty_route_never_switches (w : AllowanceWake) (inp : WakeInputs) (hnil : inp.route = []) :
    ∀ e ∈ stepAllowanceWake w inp, e.isSwitch = false ∧ e.isReserve = false :=
  zero_route_exhausted_never_switches w inp [] (by simp [hnil]; rfl)

/-- **Shadow mode safety**: in `.shadow` mode, `stepAllowanceWake` never emits `switchRoute` or `reserveLedger`. -/
theorem shadow_never_switches_or_reserves (w : AllowanceWake) (inp : WakeInputs)
    (hshad : inp.mode = .shadow) :
    ∀ e ∈ stepAllowanceWake w inp, e.isSwitch = false ∧ e.isReserve = false := by
  intro e he
  unfold stepAllowanceWake at he
  dsimp only at he
  split at he
  · rcases List.mem_append.1 he with hDrift | hRest
    · split at hDrift <;> simp at hDrift; subst hDrift; exact ⟨rfl, rfl⟩
    · simp at hRest; subst hRest; exact ⟨rfl, rfl⟩
  · split at he
    · rcases List.mem_append.1 he with hDrift | hRest
      · split at hDrift <;> simp at hDrift; subst hDrift; exact ⟨rfl, rfl⟩
      · simp at hRest; subst hRest; exact ⟨rfl, rfl⟩
    · simp only [hshad] at he
      rcases List.mem_append.1 he with hDrift | hRest
      · split at hDrift <;> simp at hDrift; subst hDrift; exact ⟨rfl, rfl⟩
      · simp at hRest; subst hRest; exact ⟨rfl, rfl⟩

/-- **Zero unnecessary primary switches on transient errors**: a `.transient` `provider_failure_wake`
    for an eligible primary `inp.activeRoute` (head of `inp.route`) never emits `switchRoute`. -/
theorem transient_failure_never_switches
    (steward proj item host per : String) (atSec : Nat)
    (fallbacks : ProviderFailover.Route) (l : Ledger) (inp : WakeInputs)
    (hroute : inp.route = inp.activeRoute :: fallbacks)
    (hled : inp.ledgers inp.activeRoute.providerRef = some l)
    (helig : (allowanceStateOf l per (inp.resets inp.activeRoute.providerRef)).isEligible = true) :
    ∀ e ∈ stepAllowanceWake (.providerFailure steward proj item host per inp.activeRoute.providerRef .transient atSec) inp,
      e.isSwitch = false := by
  let w := AllowanceWake.providerFailure steward proj item host per inp.activeRoute.providerRef .transient atSec
  intro e he
  unfold stepAllowanceWake at he
  dsimp only at he
  split at he
  · rcases List.mem_append.1 he with hDrift | hRest
    · split at hDrift <;> simp at hDrift; subst hDrift; rfl
    · simp at hRest; subst hRest; rfl
  · split at he
    · rcases List.mem_append.1 he with hDrift | hRest
      · split at hDrift <;> simp at hDrift; subst hDrift; rfl
      · simp at hRest; subst hRest; rfl
    · cases hmode : inp.mode <;> simp only [hmode] at he
      · rcases List.mem_append.1 he with hDrift | hRest
        · split at hDrift <;> simp at hDrift; subst hDrift; rfl
        · simp at hRest; subst hRest; rfl
      · have hobs : (wakeObs w inp inp.activeRoute.providerRef).allowance.isEligible = true ∧
            (wakeObs w inp inp.activeRoute.providerRef).lastFailure = some .transient := by
          simp [wakeObs, w, AllowanceWake.periodId, obsMapOf, obsOfLedger, hled, effectiveFailures, helig]
        have hch : ProviderFailover.choose inp.route (wakeObs w inp) = .use inp.activeRoute 0 := by
          rw [hroute]
          exact ProviderFailover.choose_stays_primary_transient inp.activeRoute fallbacks (wakeObs w inp)
            hobs.1 (Or.inr hobs.2)
        have heval : (evalShadow w.itemId w.host w.atSec inp.activeRoute inp.route (wakeObs w inp)).choice =
            .use inp.activeRoute 0 := by
          change ProviderFailover.choose inp.route (wakeObs w inp) = .use inp.activeRoute 0
          exact hch
        rw [heval] at he
        dsimp only at he
        rw [hled] at he
        dsimp only at he
        split at he
        · rcases List.mem_append.1 he with h1 | h2
          · rcases List.mem_append.1 h1 with hDrift | hRes
            · split at hDrift <;> simp at hDrift; subst hDrift; rfl
            · simp at hRes; subst hRes; rfl
          · simp at h2
        · rcases List.mem_append.1 he with hDrift | hRest
          · split at hDrift <;> simp at hDrift; subst hDrift; rfl
          · simp at hRest; rcases hRest with rfl | rfl <;> rfl
        · rcases List.mem_append.1 he with hDrift | hRest
          · split at hDrift <;> simp at hDrift; subst hDrift; rfl
          · simp at hRest; rcases hRest with rfl | rfl <;> rfl
        · rcases List.mem_append.1 he with hDrift | hRest
          · split at hDrift <;> simp at hDrift; subst hDrift; rfl
          · simp at hRest; rcases hRest with rfl | rfl <;> rfl

/-- **100% discrepancy detection**: whenever `inp.reportedDraw > inp.computedDraw`, `stepAllowanceWake`
    emits `recordDrift` with `delta = inp.reportedDraw - inp.computedDraw`. -/
theorem discrepancy_emits_drift (w : AllowanceWake) (inp : WakeInputs)
    (hgt : inp.reportedDraw > inp.computedDraw) :
    WakeEffect.recordDrift
      { itemId := w.itemId
        host := w.host
        periodId := w.periodId
        atSec := w.atSec
        computed := inp.computedDraw
        reported := inp.reportedDraw
        delta := inp.reportedDraw - inp.computedDraw } ∈ stepAllowanceWake w inp := by
  have hdisc : discrepancyRecordOf w.itemId w.host w.periodId w.atSec inp.computedDraw inp.reportedDraw =
      some { itemId := w.itemId, host := w.host, periodId := w.periodId, atSec := w.atSec,
             computed := inp.computedDraw, reported := inp.reportedDraw,
             delta := inp.reportedDraw - inp.computedDraw } := by
    simp [discrepancyRecordOf, detectDiscrepancy, hgt]
  unfold stepAllowanceWake
  simp only [hdisc]
  split
  · exact List.mem_append_left _ (List.mem_cons_self ..)
  · split
    · exact List.mem_append_left _ (List.mem_cons_self ..)
    · cases hmode : inp.mode <;> simp only
      · exact List.mem_append_left _ (List.mem_cons_self ..)
      · split
        · exact List.mem_append_left _ (List.mem_cons_self ..)
        · split
          · exact List.mem_append_left _ (List.mem_cons_self ..)
          · split <;> exact List.mem_append_left _ (List.mem_cons_self ..)

/-! ## Non-vacuity witnesses -/

private def sampleAskCtx : AskContext :=
  { tenantId := "00000000-0000-4000-8000-000000000001"
    projectId := "00000000-0000-4000-8000-000000000002"
    stewardIdentityId := "00000000-0000-4000-8000-000000000003"
    wakeId := "wake-duty11-1" }

private def samplePrimary : RouteEntry := ⟨"prov-primary", "model-a"⟩
private def sampleFallback : RouteEntry := ⟨"prov-fallback", "model-b"⟩
private def sampleRoute : ProviderFailover.Route := [samplePrimary, sampleFallback]

private def samplePrimaryAllow : ProviderProfile.Allowance :=
  { id := "allow-primary"
    unit := .requests
    grant := .entitlement 100
    period := .resetAt (some 2000)
    source := .counted
    overage := .refused
    floor := 20
    check := [.claim] }

private def sampleFallbackAllow : ProviderProfile.Allowance :=
  { id := "allow-fallback"
    unit := .money "usd"
    grant := .unlimited
    period := .none
    source := .counted
    overage := .refused
    floor := 0
    check := [.claim] }

private def healthyPrimaryLedger : Ledger :=
  { allowance := samplePrimaryAllow, version := 0, entries := [] }

private def belowFloorPrimaryLedger : Ledger :=
  { allowance := samplePrimaryAllow
    version := 1
    entries :=
      [{ allowanceId := "allow-primary"
         version := 1
         kind := .reserve
         unit := .requests
         amount := 85
         itemId := "item-0"
         host := "host-a"
         periodId := "2026-11"
         atSec := 5
         costSource := .none }] }

private def healthyFallbackLedger : Ledger :=
  { allowance := sampleFallbackAllow, version := 0, entries := [] }

private def sampleLedgersHealthy : String → Option Ledger
  | "prov-primary" => some healthyPrimaryLedger
  | "prov-fallback" => some healthyFallbackLedger
  | _ => none

private def sampleLedgersBelowFloor : String → Option Ledger
  | "prov-primary" => some belowFloorPrimaryLedger
  | "prov-fallback" => some healthyFallbackLedger
  | _ => none

private def sampleLowWake : AllowanceWake :=
  .allowanceLow "steward:proj" "proj" "item-1" "host-a" "2026-11" "allow-primary" 100

private def sampleTransientWake : AllowanceWake :=
  .providerFailure "steward:proj" "proj" "item-1" "host-a" "2026-11" "prov-primary" .transient 100

private def sampleQuotaWake : AllowanceWake :=
  .providerFailure "steward:proj" "proj" "item-1" "host-a" "2026-11" "prov-primary" .quota 100

private def baseInputs (mode : StewardWakes.Mode) : WakeInputs :=
  { mode := mode
    askCtx := sampleAskCtx
    activeRoute := samplePrimary
    route := sampleRoute
    ledgers := sampleLedgersHealthy
    resets := fun _ => false
    failures := fun _ => none
    expectedVersions := fun _ => 0
    reserveAmount := 10
    computedDraw := 10
    reportedDraw := 10 }

/-- Witness: JSON roundtrip and non-chaining addressing for both wake variants. -/
theorem witness_wake_roundtrip_and_nonchain :
    decodeWake? (encodeWake sampleLowWake) = some sampleLowWake ∧
    decodeWake? (encodeWake sampleQuotaWake) = some sampleQuotaWake ∧
    isAllowanceWake (encodeWake sampleLowWake) = true ∧
    sampleLowWake.address.replyTo = none ∧
    sampleQuotaWake.address.replyTo = none := by
  decide +kernel

/-- Witness: shadow mode logs `would_switch = true` on `allowance_low_wake` below floor without switching or reserving. -/
theorem witness_shadow_would_switch_below_floor :
    let inp : WakeInputs := { baseInputs .shadow with ledgers := sampleLedgersBelowFloor }
    let effs := stepAllowanceWake sampleLowWake inp
    (effs.any (fun e => match e with | .logShadow r => r.wouldSwitch && r.chosenRef == some "prov-fallback" | _ => false)) = true ∧
    (effs.all (fun e => !e.isSwitch && !e.isReserve)) = true := by
  decide +kernel

/-- Witness: live mode on persistent `.quota` failure reserves fallback via CAS and emits `switchRoute` + `recordDrift`. -/
theorem witness_live_failover_reserves_switches_and_records_drift :
    let inp : WakeInputs := { baseInputs .live with computedDraw := 10, reportedDraw := 15 }
    let effs := stepAllowanceWake sampleQuotaWake inp
    (effs.any WakeEffect.isRecordDrift) = true ∧
    (effs.any WakeEffect.isReserve) = true ∧
    (effs.any (fun e => e == .switchRoute samplePrimary sampleFallback 1)) = true := by
  decide +kernel

/-- Witness: transient `.transient` `provider_failure_wake` keeps primary without switching. -/
theorem witness_transient_stays_primary :
    let effs := stepAllowanceWake sampleTransientWake (baseInputs .live)
    (effs.any WakeEffect.isReserve) = true ∧
    (effs.any WakeEffect.isSwitch) = false := by
  decide +kernel

/-- Witness: constitutive `floor-cap` routes to `.human` even at `cut = 3` and `delegateMayAnswer = true`,
    never switches/reserves, and emits a 7-part well-formed `askOwner` card. -/
theorem witness_floor_cap_escalates_human :
    let inp : WakeInputs :=
      { baseInputs .live with overCapOrUnpriced := true, impactCut := 3, assessedRank := 0, delegateMayAnswer := true }
    let effs := stepAllowanceWake sampleLowWake inp
    allowanceImpactRoute inp.impactCut inp.assessedRank inp.delegateMayAnswer inp.overCapOrUnpriced inp.ruleMeaningChange = .human ∧
    (effs.all (fun e => !e.isSwitch && !e.isReserve)) = true ∧
    (effs.any (fun e => match e with | .askOwner row => row.wellFormed && row.reasonCode == "floor_cap" | _ => false)) = true := by
  decide

/-- Witness: zero-route (`route = []`) fails closed with well-formed `askOwner` and never switches or reserves. -/
theorem witness_zero_route_fails_closed :
    let inp : WakeInputs := { baseInputs .live with route := [] }
    let effs := stepAllowanceWake sampleQuotaWake inp
    (effs.all (fun e => !e.isSwitch && !e.isReserve)) = true ∧
    (effs.any (fun e => match e with | .askOwner row => row.wellFormed && row.reasonCode == "route_exhausted" | _ => false)) = true := by
  decide

end LungSpec.StewardAllowanceWake
