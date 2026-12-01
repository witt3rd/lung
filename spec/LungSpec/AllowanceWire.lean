import LungSpec.AllowanceLedger
import LungSpec.ProviderFailover

/-! # LungSpec.AllowanceWire: bridge between AllowanceLedger CAS and ProviderFailover.choose (I-07, Duty 11, **unwired**)

`incubating: candidate vbm-allowance` (generic failover-to-CAS-ledger bridge with shadow `would_switch` logging).
Unwired specification module: imported by nothing in `impl/` (branch by abstraction, decision 0081).

Bridges `LungSpec.AllowanceLedger` (CAS version-fenced `reserve`/`settle`/`release` over `ProviderProfile.Allowance`)
and `LungSpec.ProviderFailover.choose` (total, deterministic failover over an ordered `Route`), with:
- Pure derivation of `ProviderFailover.AllowanceState` from an `AllowanceLedger.Ledger` (`allowanceStateOf`).
- Pure shadow failover evaluation (`evalShadow`) producing a typed `ShadowLogRecord` with `wouldSwitch`
  while **never** switching the active route (`shadow_preserves_active_route`).
- CAS-fenced reservation (`reserveForChoice`) enforcing `AllowanceLedger.reserve_respects_floor` and
  `race_at_most_one` at the claim/run boundary.
- Pure discrepancy detection (`detectDiscrepancy`) between computed and provider-reported draws.

Proved, each beside a non-vacuity witness (`decide` / `simp`):
* `allowanceStateOf_unlimited_ok`
* `allowanceStateOf_exhausted_when_zero`
* `allowanceStateOf_belowFloor`
* `allowanceStateOf_eligible_implies_reserve_unit`
* `shadow_preserves_active_route`
* `shadow_no_switch_on_transient`
* `shadow_would_switch_on_persistent`
* `shadow_would_switch_on_below_floor`
* `wire_reserve_admit_bound`
* `wire_reserve_stale_fails_closed`
* `wire_reserve_race_at_most_one`
* `discrepancy_detected_iff`

Generic: no machine, network address, project, vendor, or person is named. -/

namespace LungSpec.AllowanceWire

open LungSpec.AllowanceLedger
open LungSpec.ProviderFailover

/-! ## Bridging AllowanceLedger to ProviderFailover.AllowanceState -/

/-- Derive `ProviderFailover.AllowanceState` from a `Ledger` for `periodId`.
If `periodReset` is `true` and the period has zero spend and positive headroom above `floor`,
returns `.periodReset`; if no grant remains after live reservations, returns `.exhausted`;
if remaining headroom is at or below `floor`, returns `.belowFloor`; otherwise `.ok`. -/
def allowanceStateOf (l : Ledger) (periodId : String) (periodReset : Bool := false) :
    AllowanceState :=
  match grantAvailable l.allowance.grant l.entries periodId with
  | none => if periodReset then .periodReset else .ok
  | some rem =>
    let res := totalReserved l.entries
    if rem ≤ res then
      .exhausted
    else if rem - res ≤ l.allowance.floor then
      .belowFloor
    else if periodReset && spentInPeriod l.entries periodId == 0 then
      .periodReset
    else
      .ok

/-- Build a `ProviderObs` from an optional `Ledger` (fail-closed: missing ledger is `.exhausted`)
and the latest classified `FailureKind`. -/
def obsOfLedger (ml : Option Ledger) (periodId : String) (periodReset : Bool)
    (lastFailure : Option FailureKind) : ProviderObs :=
  match ml with
  | none => { lastFailure := lastFailure, allowance := .exhausted }
  | some l => { lastFailure := lastFailure, allowance := allowanceStateOf l periodId periodReset }

/-- Lookup function `String → ProviderObs` from per-provider ledger, reset, and failure maps. -/
def obsMapOf (ledgers : String → Option Ledger) (periodId : String)
    (resets : String → Bool) (failures : String → Option FailureKind) :
    String → ProviderObs :=
  fun ref => obsOfLedger (ledgers ref) periodId (resets ref) (failures ref)

/-! ## Shadow failover evaluation & would_switch logging -/

/-- Typed shadow failover log record (`would_switch` evidence, never acted on in shadow mode). -/
structure ShadowLogRecord where
  itemId      : String
  host        : String
  atSec       : Nat
  activeRef   : String
  activeModel : String
  chosenRef   : Option String
  chosenModel : Option String
  chosenIndex : Option Nat
  wouldSwitch : Bool
  skipReasons : List (String × SkipReason)
  deriving DecidableEq, Repr

/-- Result of evaluating failover in shadow mode: `activeRoute` is unchanged,
`choice` records what `ProviderFailover.choose` selected, and `log` records `wouldSwitch`. -/
structure ShadowResult where
  activeRoute : RouteEntry
  choice      : FailoverChoice
  log         : ShadowLogRecord
  deriving DecidableEq, Repr

/-- Evaluate `ProviderFailover.choose route obs` in shadow mode against `active`:
never switches `activeRoute`, and sets `wouldSwitch = true` iff `choose` selects a route entry
different from `active` (or at index > 0). -/
def evalShadow (itemId host : String) (atSec : Nat) (active : RouteEntry)
    (route : Route) (obs : String → ProviderObs) : ShadowResult :=
  let ch := ProviderFailover.choose route obs
  let log : ShadowLogRecord :=
    match ch with
    | .use entry idx =>
      { itemId      := itemId
        host        := host
        atSec       := atSec
        activeRef   := active.providerRef
        activeModel := active.model
        chosenRef   := some entry.providerRef
        chosenModel := some entry.model
        chosenIndex := some idx
        wouldSwitch := entry != active
        skipReasons := [] }
    | .exhausted reasons =>
      { itemId      := itemId
        host        := host
        atSec       := atSec
        activeRef   := active.providerRef
        activeModel := active.model
        chosenRef   := none
        chosenModel := none
        chosenIndex := none
        wouldSwitch := false
        skipReasons := reasons }
  { activeRoute := active, choice := ch, log := log }

/-! ## CAS-fenced reservation for a chosen route -/

/-- Typed outcome of attempting a CAS-fenced reservation on the selected provider's ledger. -/
inductive WireReserveOutcome where
  | reserved (ledger : Ledger) (newVersion : Nat)
  | casConflict (actualVersion expectedVersion : Nat)
  | declinedInsufficient (remaining reserved requested floor : Nat)
  | declinedRefusal (why : Refusal)
  deriving DecidableEq, Repr

/-- Attempt a CAS-fenced `AllowanceLedger.reserve` at `expectedVersion`. -/
def reserveForChoice (l : Ledger) (expectedVersion : Nat) (itemId host periodId : String)
    (amount atSec : Nat) : WireReserveOutcome :=
  match AllowanceLedger.reserve l expectedVersion itemId host periodId amount atSec with
  | .ok (l', v) => .reserved l' v
  | .error (.stale actual exp) => .casConflict actual exp
  | .error (.insufficientRemaining rem res req flr) => .declinedInsufficient rem res req flr
  | .error e => .declinedRefusal e

/-! ## Discrepancy detection (reported vs computed) -/

/-- Typed discrepancy record between computed draw and provider-reported draw. -/
structure DiscrepancyRecord where
  itemId   : String
  host     : String
  periodId : String
  atSec    : Nat
  computed : Nat
  reported : Nat
  delta    : Nat
  deriving DecidableEq, Repr

/-- Detect whether a provider-reported draw exceeds our computed draw (`100% discrepancy detection`). -/
def detectDiscrepancy (computed reported : Nat) : Option Nat :=
  if reported > computed then some (reported - computed) else none

/-- Build a `DiscrepancyRecord` when `reported > computed`. -/
def discrepancyRecordOf (itemId host periodId : String) (atSec computed reported : Nat) :
    Option DiscrepancyRecord :=
  match detectDiscrepancy computed reported with
  | none => none
  | some d => some
    { itemId   := itemId
      host     := host
      periodId := periodId
      atSec    := atSec
      computed := computed
      reported := reported
      delta    := d }

/-! ## Theorems -/

/-- An `.unlimited` grant always yields an eligible `AllowanceState` (`.ok` or `.periodReset`). -/
theorem allowanceStateOf_unlimited_ok (l : Ledger) (periodId : String) (reset : Bool)
    (hunlim : l.allowance.grant = .unlimited) :
    (allowanceStateOf l periodId reset).isEligible = true := by
  unfold allowanceStateOf
  simp [grantAvailable, hunlim]
  cases reset <;> simp [AllowanceState.isEligible]

/-- When `grantAvailable` is `some rem` and `rem ≤ totalReserved l.entries`,
`allowanceStateOf` returns `.exhausted` (ineligible). -/
theorem allowanceStateOf_exhausted_when_zero (l : Ledger) (periodId : String) (reset : Bool)
    (rem : Nat) (hga : grantAvailable l.allowance.grant l.entries periodId = some rem)
    (hle : rem ≤ totalReserved l.entries) :
    allowanceStateOf l periodId reset = .exhausted ∧
    (allowanceStateOf l periodId reset).isEligible = false := by
  simp [allowanceStateOf, hga, hle, AllowanceState.isEligible]

/-- When `grantAvailable` is `some rem`, `totalReserved l.entries < rem`, and
`rem - totalReserved l.entries ≤ l.allowance.floor`, `allowanceStateOf` returns `.belowFloor` (ineligible). -/
theorem allowanceStateOf_belowFloor (l : Ledger) (periodId : String) (reset : Bool)
    (rem : Nat) (hga : grantAvailable l.allowance.grant l.entries periodId = some rem)
    (hlt : totalReserved l.entries < rem)
    (hfl : rem - totalReserved l.entries ≤ l.allowance.floor) :
    allowanceStateOf l periodId reset = .belowFloor ∧
    (allowanceStateOf l periodId reset).isEligible = false := by
  have hnle : ¬ (rem ≤ totalReserved l.entries) := by omega
  simp [allowanceStateOf, hga, hnle, hfl, AllowanceState.isEligible]

/-- If `allowanceStateOf` is eligible on a bounded grant (`some rem`), then at least 1 unit
fits above `floor`: `totalReserved l.entries + l.allowance.floor < rem`. -/
theorem allowanceStateOf_eligible_implies_reserve_unit (l : Ledger) (periodId : String) (reset : Bool)
    (rem : Nat) (hga : grantAvailable l.allowance.grant l.entries periodId = some rem)
    (helig : (allowanceStateOf l periodId reset).isEligible = true) :
    totalReserved l.entries + l.allowance.floor < rem := by
  unfold allowanceStateOf at helig
  rw [hga] at helig
  dsimp only at helig
  by_cases h1 : rem ≤ totalReserved l.entries
  · simp [h1, AllowanceState.isEligible] at helig
  · by_cases h2 : rem - totalReserved l.entries ≤ l.allowance.floor
    · simp [h1, h2, AllowanceState.isEligible] at helig
    · omega

/-- **Shadow safety**: `evalShadow` always preserves `active` as `activeRoute` (never switches). -/
theorem shadow_preserves_active_route (itemId host : String) (atSec : Nat)
    (active : RouteEntry) (route : Route) (obs : String → ProviderObs) :
    (evalShadow itemId host atSec active route obs).activeRoute = active := rfl

/-- **Zero unnecessary primary switches on transient errors**: if `primary` has `none` or
`some .transient` failure and its ledger is eligible, `evalShadow` keeps `primary` with
`wouldSwitch = false`. -/
theorem shadow_no_switch_on_transient (itemId host : String) (atSec : Nat)
    (primary : RouteEntry) (fallbacks : Route) (l : Ledger) (periodId : String) (reset : Bool)
    (obs : String → ProviderObs)
    (hobs : obs primary.providerRef = obsOfLedger (some l) periodId reset (obs primary.providerRef).lastFailure)
    (helig : (allowanceStateOf l periodId reset).isEligible = true)
    (hf : (obs primary.providerRef).lastFailure = none ∨
          (obs primary.providerRef).lastFailure = some .transient) :
    let res := evalShadow itemId host atSec primary (primary :: fallbacks) obs
    res.choice = .use primary 0 ∧ res.log.wouldSwitch = false ∧ res.activeRoute = primary := by
  have ha : (obs primary.providerRef).allowance.isEligible = true := by
    rw [hobs]
    exact helig
  have hch : ProviderFailover.choose (primary :: fallbacks) obs = .use primary 0 :=
    ProviderFailover.choose_stays_primary_transient primary fallbacks obs ha hf
  simp [evalShadow, hch]

/-- **Shadow `would_switch` on persistent primary failure**: if `choose` selects a fallback
`entry ≠ primary` at index `idx`, `evalShadow` logs `wouldSwitch = true` while keeping
`activeRoute = primary`. -/
theorem shadow_would_switch_on_persistent (itemId host : String) (atSec : Nat)
    (primary entry : RouteEntry) (idx : Nat) (route : Route) (obs : String → ProviderObs)
    (hch : ProviderFailover.choose route obs = .use entry idx)
    (hne : entry ≠ primary) :
    let res := evalShadow itemId host atSec primary route obs
    res.activeRoute = primary ∧
    res.log.wouldSwitch = true ∧
    res.log.chosenRef = some entry.providerRef ∧
    res.log.chosenIndex = some idx := by
  simp [evalShadow, hch, hne]

/-- **Shadow `would_switch` when primary ledger is at or below floor**: if the primary's
bounded ledger has `rem - totalReserved ≤ floor` and the fallback `fb` is eligible,
`evalShadow` logs `wouldSwitch = true` to `fb` at index `1` while keeping `activeRoute = primary`. -/
theorem shadow_would_switch_on_below_floor (itemId host : String) (atSec : Nat)
    (primary fb : RouteEntry) (lPrimary : Ledger) (periodId : String) (reset : Bool)
    (rem : Nat) (obs : String → ProviderObs)
    (hne : fb ≠ primary)
    (hpri : obs primary.providerRef = obsOfLedger (some lPrimary) periodId reset (obs primary.providerRef).lastFailure)
    (hga : grantAvailable lPrimary.allowance.grant lPrimary.entries periodId = some rem)
    (hlt : totalReserved lPrimary.entries < rem)
    (hfl : rem - totalReserved lPrimary.entries ≤ lPrimary.allowance.floor)
    (hfbElig : isEligible (obs fb.providerRef) = true) :
    let res := evalShadow itemId host atSec primary [primary, fb] obs
    res.activeRoute = primary ∧
    res.choice = .use fb 1 ∧
    res.log.wouldSwitch = true := by
  have hbf : allowanceStateOf lPrimary periodId reset = .belowFloor :=
    (allowanceStateOf_belowFloor lPrimary periodId reset rem hga hlt hfl).1
  have hpriInelig : isEligible (obs primary.providerRef) = false := by
    rw [hpri]
    simp [obsOfLedger, hbf, isEligible, AllowanceState.isEligible]
  have hch : ProviderFailover.choose [primary, fb] obs = .use fb 1 := by
    change (if isEligible (obs primary.providerRef) then FailoverChoice.use primary 0
            else if isEligible (obs fb.providerRef) then FailoverChoice.use fb 1
            else FailoverChoice.exhausted _) = FailoverChoice.use fb 1
    simp [hpriInelig, hfbElig]
  simp [evalShadow, hch, hne]

/-- **0 over-allowance claims (`admit_bound`)**: an accepted `reserveForChoice` on a bounded grant
satisfies `totalReserved l.entries + amount + l.allowance.floor ≤ rem`. -/
theorem wire_reserve_admit_bound (l l' : Ledger) (v expVer : Nat) (itemId host periodId : String)
    (amount atSec rem : Nat)
    (hga : grantAvailable l.allowance.grant l.entries periodId = some rem)
    (h : reserveForChoice l expVer itemId host periodId amount atSec = .reserved l' v) :
    totalReserved l.entries + amount + l.allowance.floor ≤ rem := by
  unfold reserveForChoice at h
  cases hres : AllowanceLedger.reserve l expVer itemId host periodId amount atSec with
  | error e =>
    rw [hres] at h
    cases e <;> simp at h
  | ok p =>
    rw [hres] at h
    rcases p with ⟨l_res, v_res⟩
    simp only [WireReserveOutcome.reserved.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact AllowanceLedger.reserve_respects_floor l l_res v_res expVer itemId host periodId amount atSec rem hga hres

/-- Stale `expectedVersion` fails closed with `.casConflict`. -/
theorem wire_reserve_stale_fails_closed (l : Ledger) (expVer : Nat) (itemId host periodId : String)
    (amount atSec : Nat) (hne : expVer ≠ l.version) :
    reserveForChoice l expVer itemId host periodId amount atSec = .casConflict l.version expVer := by
  simp [reserveForChoice, AllowanceLedger.cas_stale_reserve l expVer itemId host periodId amount atSec hne]

/-- **CAS race safety**: two concurrent `reserveForChoice` calls at `l.version` yield at most one
`.reserved` winner; the second against `l'` fails closed with `.casConflict (l.version + 1) l.version`. -/
theorem wire_reserve_race_at_most_one (l l' : Ledger) (v : Nat)
    (item1 host1 p1 : String) (amt1 at1 : Nat)
    (item2 host2 p2 : String) (amt2 at2 : Nat)
    (hw : reserveForChoice l l.version item1 host1 p1 amt1 at1 = .reserved l' v) :
    v = l.version + 1 ∧
    reserveForChoice l' l.version item2 host2 p2 amt2 at2 = .casConflict (l.version + 1) l.version := by
  unfold reserveForChoice at hw
  cases hres : AllowanceLedger.reserve l l.version item1 host1 p1 amt1 at1 with
  | error e =>
    rw [hres] at hw
    cases e <;> simp at hw
  | ok p =>
    rw [hres] at hw
    rcases p with ⟨l_res, v_res⟩
    simp only [WireReserveOutcome.reserved.injEq] at hw
    rcases hw with ⟨rfl, rfl⟩
    have ⟨hv, hstale⟩ :=
      AllowanceLedger.race_at_most_one l l_res v_res item1 host1 p1 amt1 at1 item2 host2 p2 amt2 at2 hres
    refine ⟨hv, ?_⟩
    simp [reserveForChoice, hstale]

/-- **100% discrepancy detection**: `detectDiscrepancy computed reported = some delta` iff
`reported > computed ∧ delta = reported - computed`. -/
theorem discrepancy_detected_iff (computed reported delta : Nat) :
    detectDiscrepancy computed reported = some delta ↔
    (reported > computed ∧ delta = reported - computed) := by
  unfold detectDiscrepancy
  by_cases h : reported > computed
  · simp [h, eq_comm]
  · simp [h]

/-! ## Non-vacuity witnesses -/

private def samplePrimary : RouteEntry := ⟨"prov-primary", "model-a"⟩
private def sampleFallback : RouteEntry := ⟨"prov-fallback", "model-b"⟩
private def sampleRoute : Route := [samplePrimary, sampleFallback]

private def sampleAllow : ProviderProfile.Allowance :=
  { id := "allow-primary"
    unit := .requests
    grant := .entitlement 1000
    period := .resetAt (some 2000)
    source := .counted
    overage := .refused
    floor := 100
    check := [.claim] }

private def sampleAllowUnlim : ProviderProfile.Allowance :=
  { id := "allow-fallback"
    unit := .money "usd"
    grant := .unlimited
    period := .none
    source := .counted
    overage := .refused
    floor := 0
    check := [.claim] }

private def healthyLedger : Ledger :=
  { allowance := sampleAllow, version := 0, entries := [] }

private def belowFloorLedger : Ledger :=
  { allowance := sampleAllow
    version := 1
    entries :=
      [{ allowanceId := "allow-primary"
         version := 1
         kind := .reserve
         unit := .requests
         amount := 920
         itemId := "item-0"
         host := "host-a"
         periodId := "p-1"
         atSec := 5
         costSource := .none }] }

private def fallbackLedger : Ledger :=
  { allowance := sampleAllowUnlim, version := 0, entries := [] }

private def obsHealthyWire : String → ProviderObs :=
  obsMapOf
    (fun ref => if ref == "prov-primary" then some healthyLedger
                else if ref == "prov-fallback" then some fallbackLedger
                else none)
    "p-1" (fun _ => false) (fun _ => none)

private def obsTransientWire : String → ProviderObs :=
  obsMapOf
    (fun ref => if ref == "prov-primary" then some healthyLedger
                else if ref == "prov-fallback" then some fallbackLedger
                else none)
    "p-1" (fun _ => false)
    (fun ref => if ref == "prov-primary" then some .transient else none)

private def obsPersistentWire : String → ProviderObs :=
  obsMapOf
    (fun ref => if ref == "prov-primary" then some healthyLedger
                else if ref == "prov-fallback" then some fallbackLedger
                else none)
    "p-1" (fun _ => false)
    (fun ref => if ref == "prov-primary" then some .refused else none)

private def obsBelowFloorWire : String → ProviderObs :=
  obsMapOf
    (fun ref => if ref == "prov-primary" then some belowFloorLedger
                else if ref == "prov-fallback" then some fallbackLedger
                else none)
    "p-1" (fun _ => false) (fun _ => none)

example : (allowanceStateOf fallbackLedger "p-1" false).isEligible = true := by decide
example : allowanceStateOf belowFloorLedger "p-1" false = .belowFloor := by decide

-- Transient failure on primary keeps primary and logs `wouldSwitch = false`.
example :
    let res := evalShadow "item-1" "host-a" 10 samplePrimary sampleRoute obsTransientWire
    res.activeRoute == samplePrimary &&
    res.choice == .use samplePrimary 0 &&
    res.log.wouldSwitch == false := by decide

-- Persistent failure on primary logs `wouldSwitch = true` to fallback while preserving `activeRoute`.
example :
    let res := evalShadow "item-1" "host-a" 10 samplePrimary sampleRoute obsPersistentWire
    res.activeRoute == samplePrimary &&
    res.choice == .use sampleFallback 1 &&
    res.log.wouldSwitch == true := by decide

-- Below-floor primary ledger logs `wouldSwitch = true` to fallback while preserving `activeRoute`.
example :
    let res := evalShadow "item-1" "host-a" 10 samplePrimary sampleRoute obsBelowFloorWire
    res.activeRoute == samplePrimary &&
    res.choice == .use sampleFallback 1 &&
    res.log.wouldSwitch == true := by decide

-- CAS reserve succeeds once and conflicts on stale version; over-floor reserve is declined.
example :
    (match reserveForChoice healthyLedger 0 "item-1" "host-a" "p-1" 400 10 with
     | .reserved l1 v1 =>
       v1 == 1 &&
       (reserveForChoice l1 0 "item-2" "host-b" "p-1" 400 11 == .casConflict 1 0) &&
       (reserveForChoice l1 1 "item-2" "host-b" "p-1" 600 12 ==
         .declinedInsufficient 1000 400 600 100)
     | _ => false) = true := by decide

-- Discrepancy detection catches reported > computed and ignores reported <= computed.
example : detectDiscrepancy 100 125 = some 25 := by decide
example : detectDiscrepancy 100 100 = none := by decide

end LungSpec.AllowanceWire
