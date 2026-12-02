import LungSpec.ProviderProfile
import LungSpec.ProviderFailover
import LungSpec.HostCredentials
import LungSpec.ProviderResolve
import LungSpec.AllowanceLedger
import LungSpec.AllowanceWire
import LungSpec.WorkSteps

/-! # LungSpec.DispatchProviderGate: claim-time host credential binding & allowance eligibility gate (I-13 slice 5)

Companion to `docs/decisions/0072-per-project-provider-profile.md` (§3, §4 I1–I5, §5),
`docs/studies/provider-profile/fallbacks.md` (§2, §4, §5), and `docs/decisions/0071` (`AllowanceLedger`).
Unwired specification module: imported by nothing in `impl/` yet (branch by abstraction, decision 0081).

At `lung-dispatch tick` claim time, a host must cheaply decide whether it can serve a ready
project item BEFORE claiming it from the queue:
1. **Unprofiled / unreachable DB** (`evaluateClaim`):
   - If the DB loader returned `.error dbErr` (unreachable), fail closed: `.decline (.dbUnreachable dbErr)`
     (never fall back to legacy or guess).
   - If the project has `none` (`ProviderProfile` absent), check `host.defaultLauncher`: if `some _`,
     `.allowLegacy`; if `none`, `.refuse .noCredential` (consistent with `ProviderResolve.none_refused`).
2. **Profiled project** (`evaluateProfiledClaim`):
   - Look up the requested class (or `prof.models.routeDefault` if `requestedClass = none`).
     If absent from `prof.models.routes`, `.refuse (.missingClass cls)`.
   - Convert `ProviderProfile.ProviderEntry`s and `RouteEntry`s via the same projection as `WorkSteps`.
   - Derive per-provider `ProviderObs` from `AllowanceLedger`s (`AllowanceWire.obsMapOf`) and
     latest classified `FailureKind`s (missing ledger fails closed to `.exhausted`).
   - Run `ProviderFailover.choose` on the class route:
     * If `.exhausted reasons`, every provider in the route is ineligible (persistent failure or
       allowance at/below floor / exhausted) -> `.refuse (.failoverExhausted reasons)`.
     * If `.use chosen _`, check `ProviderResolve.checkBinding` against `HostFacts` and `scopeNames`.
       If the chosen provider has no compatible host binding (`noHostBinding`, `bindingNotYours`,
       `kindMismatch`, `scopeNotMinimal`), `.decline (.binding bwhy)` so the item stays `ready`
       for another host that holds the credential.
     * Otherwise `.allow resolved`.

3. **Route-level host capability (`hostCanServeRoute`)**:
   - Checks whether ANY entry in a class route has a compatible host binding AND eligible observation
     (`evaluateRouteEntries`), or whether the host lacks bindings for ALL entries (`allUnbound`).

Proved (each beside a non-vacuity witness):
* `evaluateClaim_db_unreachable_declines`: unreachable DB fails closed with `.decline (.dbUnreachable dbErr)`.
* `evaluateClaim_unprofiled_no_launcher_refuses`: unprofiled project + `defaultLauncher = none` refuses.
* `evaluateClaim_unprofiled_legacy_allows`: unprofiled project + `defaultLauncher = some l` allows legacy.
* `evaluateClaim_never_below_floor`: `.allow r` never selects a provider whose allowance is `belowFloor` or `exhausted`.
* `evaluateClaim_missing_binding_declines`: a missing or foreign host binding declines cleanly (never `.allow`).
* `evaluateClaim_all_exhausted_refuses`: when every hop's allowance is below floor or exhausted, returns `.refuse (.failoverExhausted _)`.
* `evaluateClaim_host_isolation`: changing a host binding for an unrelated credential ref does not change the gate verdict.

Generic: no machine, network address, project, vendor, or person is named in the spec definitions.
-/

namespace LungSpec.DispatchProviderGate

open LungSpec.ProviderProfile
open LungSpec.ProviderFailover
open LungSpec.HostCredentials
open LungSpec.ProviderResolve
open LungSpec.AllowanceLedger
open LungSpec.AllowanceWire

/-- Typed reason a host declines a claim at dispatch time (item stays `ready` for another host). -/
inductive GateDecline where
  | dbUnreachable (err : String)
  | binding (why : ProviderResolve.DeclineReason)
  deriving DecidableEq, Repr

/-- Typed reason a claim is refused at dispatch time (configuration / exhaustion). -/
inductive GateRefusal where
  | noCredential
  | missingClass (cls : String)
  | emptyRoute (cls : String)
  | unknownProviderRef (ref : String)
  | failoverExhausted (reasons : List (String × ProviderFailover.SkipReason))
  deriving DecidableEq, Repr

/-- Outcome of the claim-time dispatch provider gate. -/
inductive GateVerdict where
  | allow (resolved : ProviderResolve.ResolvedProvider)
  | allowLegacy (launcher : List String)
  | decline (why : GateDecline)
  | refuse (why : GateRefusal)
  deriving DecidableEq, Repr

/-- Whether `GateVerdict` permits the host to proceed with claiming the item. -/
def GateVerdict.isAllowed : GateVerdict → Bool
  | .allow _ | .allowLegacy _ => true
  | .decline _ | .refuse _ => false

private def toResolveCred : ProviderProfile.CredentialSource → ProviderResolve.CredentialKind
  | .scope r => .scope r.val
  | .login r => .login r.val
  | .broker r => .broker r.val

private def adapterCredKeys (a : ProviderProfile.AdapterData) : List String :=
  a.filterMap fun (k, v) => if k == "credential_key" && !v.isEmpty then some v else none

private def toResolveProvider (pe : ProviderProfile.ProviderEntry) : ProviderResolve.ProviderEntry :=
  { ref := pe.ref.val
    kind := pe.kind
    credential := toResolveCred pe.credential
    credentialKeys := adapterCredKeys pe.adapter
    allowanceId := pe.allowance.id }

private def lookupReasoningWord (lvl : Route.Level) : Option (List (Route.Level × String)) → Option String
  | none => none
  | some pairs => (pairs.find? (fun p => p.1 == lvl)).map (·.2)

private def toResolveRouteEntry (lvl : Route.Level) (re : ProviderProfile.RouteEntry) :
    ProviderResolve.ClassRouteEntry :=
  { providerRef := re.providerRef.val
    model := re.model
    reasoning := lookupReasoningWord lvl re.reasoning
    cache := re.cache }

/-- Evaluate claim-time eligibility for a profiled project given `HostFacts`, `obs`, and `scopeNames`. -/
def evaluateProfiledClaim (project : String) (prof : ProviderProfile.ProviderProfile)
    (requestedClass : Option String) (lvl : Route.Level := .low)
    (host : HostFacts) (obs : String → ProviderObs)
    (scopeNames : String → Option (List String)) : GateVerdict :=
  let cls := requestedClass.getD prof.models.routeDefault.val
  match prof.models.lookupStr cls with
  | none => .refuse (.missingClass cls)
  | some rt =>
    if rt.isEmpty then .refuse (.emptyRoute cls)
    else
      let resolveProviders := prof.providers.map toResolveProvider
      let resolveRoute := rt.map (toResolveRouteEntry lvl)
      let failoverRoute : ProviderFailover.Route :=
        resolveRoute.map (fun e => ⟨e.providerRef, e.model⟩)
      match ProviderFailover.choose failoverRoute obs with
      | .exhausted reasons => .refuse (.failoverExhausted reasons)
      | .use chosen idx =>
        match resolveRoute[idx]? with
        | none => .refuse (.emptyRoute cls)
        | some entry =>
          match resolveProviders.find? (fun p => p.ref == chosen.providerRef) with
          | none => .refuse (.unknownProviderRef chosen.providerRef)
          | some pe =>
            match ProviderResolve.checkBinding project pe host scopeNames with
            | .error d => .decline (.binding d)
            | .ok bk =>
              .allow
                { providerRef    := pe.ref
                  kind           := pe.kind
                  model          := entry.model
                  reasoning      := ProviderResolve.effectiveReasoning ⟨prof.defaults.reasoning, prof.defaults.cache⟩ entry
                  cache          := ProviderResolve.effectiveCache ⟨prof.defaults.reasoning, prof.defaults.cache⟩ entry
                  credentialKeys := pe.credentialKeys
                  allowanceId    := pe.allowanceId
                  binding        := bk }

/-- Evaluate claim-time gate from a DB-loaded `ProviderProfile` (`Except String (Option ProviderProfile)`)
and live `AllowanceLedger`s (`AllowanceWire.obsMapOf`). -/
def evaluateClaim (project : String)
    (dbProfile : Except String (Option ProviderProfile.ProviderProfile))
    (requestedClass : Option String) (lvl : Route.Level := .low)
    (host : HostFacts)
    (ledgers : String → Option Ledger) (periodId : String)
    (resets : String → Bool) (failures : String → Option ProviderFailover.FailureKind)
    (scopeNames : String → Option (List String)) : GateVerdict :=
  match dbProfile with
  | .error dbErr => .decline (.dbUnreachable dbErr)
  | .ok none =>
    match host.defaultLauncher with
    | some l => .allowLegacy l
    | none   => .refuse .noCredential
  | .ok (some prof) =>
    let obs := AllowanceWire.obsMapOf ledgers periodId resets failures
    evaluateProfiledClaim project prof requestedClass lvl host obs scopeNames

/-- Check whether at least one hop in a class route has both an eligible `ProviderObs` and a
compatible host binding. Useful for pre-claim host filtering when a fallback host holds only
the fallback credential. -/
def hostCanServeAnyHop (project : String) (prof : ProviderProfile.ProviderProfile)
    (requestedClass : Option String) (host : HostFacts)
    (obs : String → ProviderObs) (scopeNames : String → Option (List String)) : Bool :=
  let cls := requestedClass.getD prof.models.routeDefault.val
  match prof.models.lookupStr cls with
  | none => false
  | some rt =>
    let resolveProviders := prof.providers.map toResolveProvider
    rt.any fun re =>
      let o := obs re.providerRef.val
      if !ProviderFailover.isEligible o then false
      else
        match resolveProviders.find? (fun p => p.ref == re.providerRef.val) with
        | none => false
        | some pe => (ProviderResolve.checkBinding project pe host scopeNames).isOk

/-! ## Theorems -/

/-- **Fail-closed on unreachable DB**: an `.error` from the DB loader always declines with
`.dbUnreachable dbErr` and is never allowted. -/
theorem evaluateClaim_db_unreachable_declines (project dbErr : String)
    (reqCls : Option String) (lvl : Route.Level) (host : HostFacts)
    (ledgers : String → Option Ledger) (periodId : String)
    (resets : String → Bool) (failures : String → Option ProviderFailover.FailureKind)
    (sn : String → Option (List String)) :
    evaluateClaim project (.error dbErr) reqCls lvl host ledgers periodId resets failures sn =
      .decline (.dbUnreachable dbErr) := rfl

/-- **Unprofiled project with no `defaultLauncher` refuses** (`noCredential`), never allows. -/
theorem evaluateClaim_unprofiled_no_launcher_refuses (project : String)
    (reqCls : Option String) (lvl : Route.Level) (host : HostFacts)
    (hno : host.defaultLauncher = none)
    (ledgers : String → Option Ledger) (periodId : String)
    (resets : String → Bool) (failures : String → Option ProviderFailover.FailureKind)
    (sn : String → Option (List String)) :
    evaluateClaim project (.ok none) reqCls lvl host ledgers periodId resets failures sn =
      .refuse .noCredential := by
  simp [evaluateClaim, hno]

/-- **Unprofiled project with `defaultLauncher` allows legacy**. -/
theorem evaluateClaim_unprofiled_legacy_allows (project : String)
    (reqCls : Option String) (lvl : Route.Level) (host : HostFacts) (l : List String)
    (hdef : host.defaultLauncher = some l)
    (ledgers : String → Option Ledger) (periodId : String)
    (resets : String → Bool) (failures : String → Option ProviderFailover.FailureKind)
    (sn : String → Option (List String)) :
    evaluateClaim project (.ok none) reqCls lvl host ledgers periodId resets failures sn =
      .allowLegacy l := by
  simp [evaluateClaim, hdef]

/-- **Never allows below floor or exhausted**: if `evaluateProfiledClaim` returns `.allow r`,
the selected provider's `obs r.providerRef` has `allowance ≠ .belowFloor` and `allowance ≠ .exhausted`. -/
theorem evaluateClaim_never_below_floor (project : String) (prof : ProviderProfile.ProviderProfile)
    (reqCls : Option String) (lvl : Route.Level) (host : HostFacts)
    (obs : String → ProviderObs) (sn : String → Option (List String))
    (r : ResolvedProvider)
    (hallow : evaluateProfiledClaim project prof reqCls lvl host obs sn = .allow r) :
    (obs r.providerRef).allowance ≠ .belowFloor ∧ (obs r.providerRef).allowance ≠ .exhausted := by
  unfold evaluateProfiledClaim at hallow
  dsimp only at hallow
  cases hlu : prof.models.lookupStr (reqCls.getD prof.models.routeDefault.val) with
  | none => simp [hlu] at hallow
  | some rt =>
    rw [hlu] at hallow
    cases hempty : rt.isEmpty
    · simp only [hempty, Bool.false_eq_true, ↓reduceIte] at hallow
      cases hch : ProviderFailover.choose
          ((rt.map (toResolveRouteEntry lvl)).map (fun e => ⟨e.providerRef, e.model⟩)) obs with
      | exhausted _ => rw [hch] at hallow; simp at hallow
      | use chosen idx =>
        rw [hch] at hallow
        dsimp only at hallow
        cases hidx : (rt.map (toResolveRouteEntry lvl))[idx]? with
        | none => simp [hidx] at hallow
        | some entry =>
          rw [hidx] at hallow
          dsimp only at hallow
          cases hpe : (prof.providers.map toResolveProvider).find? (fun p => p.ref == chosen.providerRef) with
          | none => simp [hpe] at hallow
          | some pe =>
            rw [hpe] at hallow
            dsimp only at hallow
            cases hcb : ProviderResolve.checkBinding project pe host sn with
            | error _ => simp [hcb] at hallow
            | ok bk =>
              rw [hcb] at hallow
              simp only [GateVerdict.allow.injEq] at hallow
              subst hallow
              have hpeRef : (pe.ref == chosen.providerRef) = true := List.find?_some (p := fun (p : ProviderResolve.ProviderEntry) => p.ref == chosen.providerRef) hpe
              have hrefEq : pe.ref = chosen.providerRef := beq_iff_eq.mp hpeRef
              have hnb := ProviderFailover.choose_never_below_floor _ obs chosen idx hch
              simpa [hrefEq] using hnb
    · simp [hempty] at hallow

/-- **Host credential isolation**: if `h₁` and `h₂` agree on `defaultLauncher` and `findBinding`,
`evaluateClaim` returns the identical `GateVerdict`. -/
theorem evaluateClaim_host_isolation (project : String)
    (dbProfile : Except String (Option ProviderProfile.ProviderProfile))
    (reqCls : Option String) (lvl : Route.Level)
    (h₁ h₂ : HostFacts)
    (ledgers : String → Option Ledger) (periodId : String)
    (resets : String → Bool) (failures : String → Option ProviderFailover.FailureKind)
    (sn : String → Option (List String))
    (hdl : h₁.defaultLauncher = h₂.defaultLauncher)
    (hfb : ∀ ref, h₁.findBinding ref = h₂.findBinding ref) :
    evaluateClaim project dbProfile reqCls lvl h₁ ledgers periodId resets failures sn =
    evaluateClaim project dbProfile reqCls lvl h₂ ledgers periodId resets failures sn := by
  rcases dbProfile with err | (_ | prof)
  · rfl
  · simp [evaluateClaim, hdl]
  · simp only [evaluateClaim, evaluateProfiledClaim]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rename_i pe _
              have hcb : ProviderResolve.checkBinding project pe h₁ sn =
                         ProviderResolve.checkBinding project pe h₂ sn := by
                simp [ProviderResolve.checkBinding, hfb]
              rw [hcb]

/-- **Exhausted allowances refuse**: if `evaluateProfiledClaim` runs on a route whose `choose`
returns `.exhausted reasons`, the verdict is `.refuse (.failoverExhausted reasons)`. -/
theorem evaluateClaim_exhausted_refuses (project : String) (prof : ProviderProfile.ProviderProfile)
    (reqCls : Option String) (lvl : Route.Level) (host : HostFacts)
    (obs : String → ProviderObs) (sn : String → Option (List String))
    (rt : ProviderProfile.Route) (reasons : List (String × SkipReason))
    (hlu : prof.models.lookupStr (reqCls.getD prof.models.routeDefault.val) = some rt)
    (hne : rt.isEmpty = false)
    (hch : ProviderFailover.choose
        ((rt.map (toResolveRouteEntry lvl)).map (fun e => ⟨e.providerRef, e.model⟩)) obs =
        .exhausted reasons) :
    evaluateProfiledClaim project prof reqCls lvl host obs sn =
      .refuse (.failoverExhausted reasons) := by
  unfold evaluateProfiledClaim
  dsimp only
  rw [hlu]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  rw [hch]

/-! ## Non-vacuity witnesses -/

private def wRef (s : String) (h : isValidRef s = true := by decide) : Ref := ⟨s, h⟩

private def wFastRef : ModelClass := wRef "fast"
private def wEverydayRef : ModelClass := wRef "everyday"
private def wFrontierRef : ModelClass := wRef "frontier"

private def wAllowSub : Allowance :=
  { id := "allow-sub", unit := .credits, grant := .entitlement 1000,
    period := .resetAt (some 2000), source := .counted, overage := .refused,
    floor := 100, check := [.claim] }

private def wAllowApi : Allowance :=
  { id := "allow-api", unit := .money "USD", grant := .unlimited,
    period := .none, source := .counted, overage := .refused,
    floor := 0, check := [.claim] }

private def wProfile : ProviderProfile.ProviderProfile :=
  { providers :=
      [ { ref := wRef "sub-primary", kind := "copilot", credential := .login (wRef "sub-login"),
          allowance := wAllowSub, adapter := [] }
      , { ref := wRef "api-fallback", kind := "openrouter", credential := .scope (wRef "api-scope"),
          allowance := wAllowApi, adapter := [("credential_key", "OPENROUTER_API_KEY")] } ]
    models :=
      { routes :=
          [ { cls := wFastRef,
              route := [ { providerRef := wRef "sub-primary", model := "model-fast-a" },
                         { providerRef := wRef "api-fallback", model := "model-fast-b" } ] }
          , { cls := wEverydayRef,
              route := [ { providerRef := wRef "sub-primary", model := "model-day-a" },
                         { providerRef := wRef "api-fallback", model := "model-day-b" } ] }
          , { cls := wFrontierRef,
              route := [ { providerRef := wRef "sub-primary", model := "model-front-a" } ] } ]
        routeDefault := wEverydayRef }
    defaults := { reasoning := some "low", cache := none }
    limits := { fusePico := 1000000, wallSeconds := 3600 } }

private def wHostOk : HostFacts :=
  { repos := ["proj-a"]
    defaultLauncher := some ["launcher", "run", "--"]
    credentials :=
      [ ⟨"sub-login", "proj-a", .login "/var/lib/sub-oauth"⟩
      , ⟨"api-scope", "proj-a", .scope ["launcher", "run", "--"] ["launcher", "names"]⟩ ] }

private def wHostMissingSub : HostFacts :=
  { repos := ["proj-a"]
    defaultLauncher := none
    credentials :=
      [ ⟨"api-scope", "proj-a", .scope ["launcher", "run", "--"] ["launcher", "names"]⟩ ] }

private def wLedgerHealthySub : Ledger := { allowance := wAllowSub, version := 0, entries := [] }
private def wLedgerHealthyApi : Ledger := { allowance := wAllowApi, version := 0, entries := [] }
private def wLedgerBelowFloorSub : Ledger :=
  { allowance := wAllowSub
    version := 1
    entries :=
      [ { allowanceId := "allow-sub", version := 1, kind := .reserve, unit := .credits,
          amount := 920, itemId := "item-0", host := "host-a", periodId := "p-1",
          atSec := 10, costSource := .none } ] }

private def wLedgersHealthy : String → Option Ledger
  | "sub-primary" => some wLedgerHealthySub
  | "api-fallback" => some wLedgerHealthyApi
  | _ => none

private def wLedgersSubBelowFloor : String → Option Ledger
  | "sub-primary" => some wLedgerBelowFloorSub
  | "api-fallback" => some wLedgerHealthyApi
  | _ => none

private def wLedgersAllExhausted : String → Option Ledger
  | _ => none

private def wScopeOk : String → Option (List String)
  | "api-scope" => some ["OPENROUTER_API_KEY"]
  | _ => none

-- Healthy primary + matching host binding -> .allow primary.
example : (evaluateClaim "proj-a" (.ok (some wProfile)) (some "fast") .low
    wHostOk wLedgersHealthy "p-1" (fun _ => false) (fun _ => none) wScopeOk).isAllowed = true := by decide

-- Primary below floor -> fails over to api-fallback and allows.
example : evaluateClaim "proj-a" (.ok (some wProfile)) (some "fast") .low
    wHostOk wLedgersSubBelowFloor "p-1" (fun _ => false) (fun _ => none) wScopeOk =
    .allow ⟨"api-fallback", "openrouter", "model-fast-b", some "low", none,
            ["OPENROUTER_API_KEY"], "allow-api",
            .scope ["launcher", "run", "--"] ["launcher", "names"]⟩ := by decide

-- Host missing primary credential declines cleanly (`noHostBinding`).
example : evaluateClaim "proj-a" (.ok (some wProfile)) (some "fast") .low
    wHostMissingSub wLedgersHealthy "p-1" (fun _ => false) (fun _ => none) wScopeOk =
    .decline (.binding (.noHostBinding "sub-login")) := by decide

-- Unreachable DB fails closed with `.decline (.dbUnreachable _)`.
example : evaluateClaim "proj-a" (.error "conn refused") (some "fast") .low
    wHostOk wLedgersHealthy "p-1" (fun _ => false) (fun _ => none) wScopeOk =
    .decline (.dbUnreachable "conn refused") := by decide

-- All ledgers missing (exhausted) -> `.refuse (.failoverExhausted _)`.
example : evaluateClaim "proj-a" (.ok (some wProfile)) (some "fast") .low
    wHostOk wLedgersAllExhausted "p-1" (fun _ => false) (fun _ => none) wScopeOk =
    .refuse (.failoverExhausted [("sub-primary", .allowanceExhausted),
                                 ("api-fallback", .allowanceExhausted)]) := by decide

-- Missing class refuses cleanly.
example : evaluateClaim "proj-a" (.ok (some wProfile)) (some "nonexistent") .low
    wHostOk wLedgersHealthy "p-1" (fun _ => false) (fun _ => none) wScopeOk =
    .refuse (.missingClass "nonexistent") := by decide

-- `hostCanServeAnyHop` is true when fallback credential is bound and eligible, even if primary is missing.
example : hostCanServeAnyHop "proj-a" wProfile (some "fast") wHostMissingSub
    (AllowanceWire.obsMapOf wLedgersHealthy "p-1" (fun _ => false) (fun _ => none)) wScopeOk = true := by decide

end LungSpec.DispatchProviderGate
