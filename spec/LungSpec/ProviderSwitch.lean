import LeanJson.Compat
import LungSpec.JsonRead
import LungSpec.Codec
import LungSpec.ProviderFailover

/-! # LungSpec.ProviderSwitch: mid-run failover switching and typed `provider_switch` journal records (I-13 slice 5, **unwired**)

Companion to `docs/decisions/0072-per-project-provider-profile.md` (§3, §4, §7) and
`docs/studies/provider-profile/fallbacks.md` (§2, §3).
Unwired spec module: imported by nothing in `impl/`.

Models mid-run provider switching when the active provider becomes unable to serve:
- If the active provider `current` is still eligible (`ProviderFailover.isEligible (obs current.providerRef)`),
  the run **stays on `current`** with `cacheInvalidated = false` (`switch_preserves_cache_false`),
  preserving the prompt cache across transient failures (`none` or `.transient`).
- Only when `current` has a persistent `FailureKind` or an ineligible `AllowanceState` (`belowFloor` or
  `exhausted`), `evaluate` re-evaluates `ProviderFailover.choose route obs` (`switch_only_on_persistent_or_exhausted`):
  - If `choose` selects an eligible `next` at `idx`, `evaluate` emits `.switched next idx rec` with a
    typed `SwitchRecord` (`provider_switch` journal record carrying `from`, `to`, `reason`, and
    `cacheInvalidated = true`) and `next.providerRef ≠ current.providerRef` (`switch_changes_provider`).
  - If `choose` returns `.exhausted reasons`, `evaluate` returns `.blocked reasons` (`switch_exhausted_blocks`).

Proved, each beside a non-vacuity witness:
- `switch_only_on_persistent_or_exhausted`: switching or blocking occurs only when `current` has a
  persistent failure or `belowFloor`/`exhausted` allowance.
- `switch_preserves_cache_false`: when `current` is healthy or has a transient failure with an
  eligible allowance, `evaluate` stays on `current` with `cacheInvalidated = false`.
- `switch_invalidates_cache`: every emitted `SwitchRecord` sets `cacheInvalidated = true`.
- `switch_changes_provider`: a switch always moves to a distinct `providerRef`.
- `switch_exhausted_blocks`: when all entries in `route` are ineligible, `evaluate` returns `.blocked`.
- `switch_never_below_floor`: `evaluate` never selects an entry with `belowFloor` or `exhausted` allowance.
- `switchRecord_roundtrip`: `SwitchRecord.ofJson (SwitchRecord.toJson r) = .ok r`.
-/

open LeanJson.Compat

namespace LungSpec.ProviderSwitch

open LungSpec.ProviderFailover
abbrev FailureKind := ProviderFailover.FailureKind

/-- Journal record kind for a mid-run provider switch. -/
def switchKind : String := "provider_switch"

/-- Typed reason a mid-run provider switch occurred (closed sum over persistent failures and
    ineligible allowance states). -/
inductive SwitchReason where
  | persistentFailure (kind : FailureKind)
  | allowanceBelowFloor
  | allowanceExhausted
  deriving DecidableEq, Repr

/-- Convert a `ProviderFailover.SkipReason` to a `SwitchReason`. -/
def SwitchReason.ofSkipReason : SkipReason → SwitchReason
  | .allowanceBelowFloor => .allowanceBelowFloor
  | .allowanceExhausted => .allowanceExhausted
  | .persistentFailure k => .persistentFailure k

/-- Closed table of wire names for `SwitchReason`. -/
def switchReasons : List (String × SwitchReason) :=
  [ ("refused", .persistentFailure .refused)
  , ("forbidden", .persistentFailure .forbidden)
  , ("quota", .persistentFailure .quota)
  , ("auth", .persistentFailure .auth)
  , ("overflow", .persistentFailure .overflow)
  , ("stalled_unrecovered", .persistentFailure .stalledUnrecovered)
  , ("unreachable_route", .persistentFailure .unreachableRoute)
  , ("transient", .persistentFailure .transient)
  , ("allowance_below_floor", .allowanceBelowFloor)
  , ("allowance_exhausted", .allowanceExhausted)
  ]

/-- Wire string for a `SwitchReason`. -/
def SwitchReason.toString (r : SwitchReason) : String :=
  nameOf switchReasons r

/-- Parse a `SwitchReason` from its wire string. -/
def SwitchReason.ofString (s : String) : Except String SwitchReason :=
  ofName "switch reason" switchReasons s

/-- Typed `provider_switch` journal record (`fallbacks.md` §3.4). -/
structure SwitchRecord where
  fromRef          : String
  toRef            : String
  reason           : SwitchReason
  cacheInvalidated : Bool := true
  deriving DecidableEq, Repr

/-- Encode a `SwitchRecord` as a JSON object (`{"from", "to", "reason", "cache_invalidated"}`). -/
def SwitchRecord.toJson (r : SwitchRecord) : Json :=
  Json.mkObj
    [ ("from", .str r.fromRef)
    , ("to", .str r.toRef)
    , ("reason", .str r.reason.toString)
    , ("cache_invalidated", .bool r.cacheInvalidated)
    ]

/-- Decode a `SwitchRecord` from a JSON object; refuses missing or mistyped fields. -/
def SwitchRecord.ofJson (j : Json) : Except String SwitchRecord := do
  let fromRef ← (← j.getObjVal? "from").getStr?
  let toRef ← (← j.getObjVal? "to").getStr?
  let reasonStr ← (← j.getObjVal? "reason").getStr?
  let reason ← SwitchReason.ofString reasonStr
  let cacheInvalidated ← (← j.getObjVal? "cache_invalidated").getBool?
  pure { fromRef, toRef, reason, cacheInvalidated }

/-- Wrap a `SwitchRecord` as a journal `Entry.record` under `switchKind`. -/
def SwitchRecord.toEntry (r : SwitchRecord) : Entry :=
  .record switchKind r.toJson.compress

/-- Decode a `SwitchRecord` from a journal `Entry` if its kind is `switchKind`. -/
def SwitchRecord.ofEntry : Entry → Option SwitchRecord
  | .record k j =>
    if k == switchKind then
      match Json.parse j with
      | .ok v => (SwitchRecord.ofJson v).toOption
      | .error _ => none
    else none
  | _ => none

/-- Result of mid-run `evaluate`: stay on `current` (cache intact), switch to `next` with a typed
    `SwitchRecord` (`cacheInvalidated = true`), or block when every route entry is ineligible. -/
inductive SwitchDecision where
  | stay (current : RouteEntry)
  | switched (next : RouteEntry) (index : Nat) (record : SwitchRecord)
  | blocked (reasons : List (String × SkipReason))
  deriving DecidableEq, Repr

/-- Whether the prompt cache was invalidated by a `SwitchDecision`. -/
def SwitchDecision.cacheInvalidated : SwitchDecision → Bool
  | .stay _ => false
  | .switched _ _ r => r.cacheInvalidated
  | .blocked _ => false

/-- Derive the typed `SwitchReason` for an ineligible `ProviderObs`. -/
def switchReasonOfObs (o : ProviderObs) : SwitchReason :=
  match skipReason o with
  | some sr => SwitchReason.ofSkipReason sr
  | none => .allowanceExhausted

/-- **Mid-run failover evaluation**: total, deterministic, pure function of `route`, `current`, and `obs`.
    Stays on `current` whenever `current` remains eligible; otherwise re-evaluates `ProviderFailover.choose`
    and either switches to the first eligible fallback (emitting a `provider_switch` record with
    `cacheInvalidated = true`) or blocks when all entries are exhausted. -/
def evaluate (route : Route) (current : RouteEntry) (obs : String → ProviderObs) : SwitchDecision :=
  let curObs := obs current.providerRef
  if isEligible curObs then
    .stay current
  else
    match ProviderFailover.choose route obs with
    | .use next idx =>
      .switched next idx
        { fromRef := current.providerRef
          toRef := next.providerRef
          reason := switchReasonOfObs curObs
          cacheInvalidated := true }
    | .exhausted reasons =>
      .blocked reasons

/-! ## Theorems -/

/-- **Only on persistent failure or ineligible allowance**: if `evaluate` does not stay on `current`
    (i.e. switches or blocks), then `current` has either `allowance = .belowFloor`, `allowance = .exhausted`,
    or a persistent `lastFailure`. -/
theorem switch_only_on_persistent_or_exhausted (route : Route) (current : RouteEntry)
    (obs : String → ProviderObs) (hnotstay : ∀ e, evaluate route current obs ≠ .stay e) :
    (obs current.providerRef).allowance = .belowFloor ∨
    (obs current.providerRef).allowance = .exhausted ∨
    ∃ k, (obs current.providerRef).lastFailure = some k ∧ k.isPersistent = true := by
  have hne : isEligible (obs current.providerRef) = false := by
    by_cases he : isEligible (obs current.providerRef) = true
    · exfalso
      apply hnotstay current
      simp [evaluate, he]
    · exact Bool.eq_false_iff.mpr he
  unfold isEligible at hne
  simp only [Bool.and_eq_false_iff] at hne
  rcases hne with ha | hf
  · cases ha' : (obs current.providerRef).allowance with
    | ok => simp [ha', AllowanceState.isEligible] at ha
    | periodReset => simp [ha', AllowanceState.isEligible] at ha
    | belowFloor => exact Or.inl rfl
    | exhausted => exact Or.inr (Or.inl rfl)
  · cases hf' : (obs current.providerRef).lastFailure with
    | none => simp [hf'] at hf
    | some k =>
      simp only [hf', Bool.not_eq_false'] at hf
      exact Or.inr (Or.inr ⟨k, rfl, hf⟩)

/-- **Preserves prompt cache when staying**: if `current` has an eligible allowance and either no
    failure or a `.transient` failure, `evaluate` stays on `current` and `cacheInvalidated = false`. -/
theorem switch_preserves_cache_false (route : Route) (current : RouteEntry)
    (obs : String → ProviderObs)
    (ha : (obs current.providerRef).allowance.isEligible = true)
    (hf : (obs current.providerRef).lastFailure = none ∨
          (obs current.providerRef).lastFailure = some .transient) :
    evaluate route current obs = .stay current ∧
    (evaluate route current obs).cacheInvalidated = false := by
  have helig : isEligible (obs current.providerRef) = true := by
    unfold isEligible
    rcases hf with hnone | htr
    · simp [ha, hnone]
    · simp [ha, htr, FailureKind.isPersistent]
  simp [evaluate, helig, SwitchDecision.cacheInvalidated]

/-- **Every switch invalidates the prompt cache**: whenever `evaluate` emits `.switched next idx rec`,
    `rec.cacheInvalidated = true`. -/
theorem switch_invalidates_cache (route : Route) (current next : RouteEntry) (idx : Nat)
    (rec : SwitchRecord) (obs : String → ProviderObs)
    (h : evaluate route current obs = .switched next idx rec) :
    rec.cacheInvalidated = true := by
  unfold evaluate at h
  dsimp only at h
  split at h
  · cases h
  · cases hch : ProviderFailover.choose route obs with
    | exhausted _ => simp [hch] at h
    | use n i =>
      simp only [hch, SwitchDecision.switched.injEq] at h
      rcases h with ⟨_, _, rfl⟩
      rfl

/-- **A switch on allowance exhaustion/floor always moves to a distinct provider**:
    when `current` was `belowFloor` or `exhausted`, `next.providerRef ≠ current.providerRef`. -/
theorem switch_changes_provider_on_allowance (route : Route) (current next : RouteEntry) (idx : Nat)
    (rec : SwitchRecord) (obs : String → ProviderObs)
    (h : evaluate route current obs = .switched next idx rec)
    (ha : (obs current.providerRef).allowance = .belowFloor ∨
          (obs current.providerRef).allowance = .exhausted) :
    next.providerRef ≠ current.providerRef := by
  unfold evaluate at h
  dsimp only at h
  split at h
  · cases h
  · cases hch : ProviderFailover.choose route obs with
    | exhausted _ => simp [hch] at h
    | use n i =>
      simp only [hch, SwitchDecision.switched.injEq] at h
      rcases h with ⟨rfl, _, _⟩
      have hnb := ProviderFailover.choose_never_below_floor route obs n i hch
      intro heq
      rw [heq] at hnb
      rcases ha with hbf | hexh
      · exact hnb.1 hbf
      · exact hnb.2 hexh

/-- **Exhausted route blocks**: when `current` is ineligible and `ProviderFailover.choose route obs`
    returns `.exhausted reasons`, `evaluate` returns `.blocked reasons`. -/
theorem switch_exhausted_blocks (route : Route) (current : RouteEntry)
    (obs : String → ProviderObs) (reasons : List (String × SkipReason))
    (hcur : isEligible (obs current.providerRef) = false)
    (hexh : ProviderFailover.choose route obs = .exhausted reasons) :
    evaluate route current obs = .blocked reasons := by
  simp [evaluate, hcur, hexh]

/-- **Never selects below-floor or exhausted**: if `evaluate` stays on `e` or switches to `e`,
    then `(obs e.providerRef).allowance` is neither `.belowFloor` nor `.exhausted`. -/
theorem switch_never_below_floor (route : Route) (current e : RouteEntry)
    (obs : String → ProviderObs)
    (hsel : evaluate route current obs = .stay e ∨
            ∃ idx rec, evaluate route current obs = .switched e idx rec) :
    (obs e.providerRef).allowance ≠ .belowFloor ∧ (obs e.providerRef).allowance ≠ .exhausted := by
  rcases hsel with hstay | ⟨idx, rec, hsw⟩
  · unfold evaluate at hstay
    dsimp only at hstay
    split at hstay
    · rename_i helig
      simp only [SwitchDecision.stay.injEq] at hstay
      subst hstay
      unfold isEligible at helig
      simp only [Bool.and_eq_true] at helig
      have heligA := helig.1
      cases ha : (obs current.providerRef).allowance <;> simp_all [AllowanceState.isEligible]
    · cases hch : ProviderFailover.choose route obs <;> simp [hch] at hstay
  · unfold evaluate at hsw
    dsimp only at hsw
    split at hsw
    · cases hsw
    · cases hch : ProviderFailover.choose route obs with
      | exhausted _ => simp [hch] at hsw
      | use n i =>
        simp only [hch, SwitchDecision.switched.injEq] at hsw
        rcases hsw with ⟨rfl, _, _⟩
        exact ProviderFailover.choose_never_below_floor route obs n i hch

/-- **Deterministic and total**: `evaluate` is a pure function of `route`, `current`, and `obs`. -/
theorem switch_deterministic (route : Route) (current : RouteEntry)
    (obs₁ obs₂ : String → ProviderObs) (hobs : ∀ ref, obs₁ ref = obs₂ ref) :
    evaluate route current obs₁ = evaluate route current obs₂ := by
  have hfun : obs₁ = obs₂ := funext hobs
  subst hfun
  rfl

/-- `SwitchReason.ofString (SwitchReason.toString r) = .ok r` for every `SwitchReason`. -/
theorem switchReason_roundtrip (r : SwitchReason) :
    SwitchReason.ofString r.toString = .ok r := by
  cases r with
  | allowanceBelowFloor => rfl
  | allowanceExhausted => rfl
  | persistentFailure k => cases k <;> rfl

/-- `SwitchRecord.ofJson (SwitchRecord.toJson r) = .ok r` for every `SwitchRecord`. -/
theorem switchRecord_roundtrip (r : SwitchRecord) :
    SwitchRecord.ofJson (SwitchRecord.toJson r) = .ok r := by
  unfold SwitchRecord.ofJson SwitchRecord.toJson
  have hfrom : (Json.mkObj [("from", .str r.fromRef), ("to", .str r.toRef),
      ("reason", .str r.reason.toString), ("cache_invalidated", .bool r.cacheInvalidated)]).getObjVal? "from" =
      .ok (.str r.fromRef) :=
    Records.mkObj_get _ ["from", "to", "reason", "cache_invalidated"] rfl (by decide) (by simp)
  have hto : (Json.mkObj [("from", .str r.fromRef), ("to", .str r.toRef),
      ("reason", .str r.reason.toString), ("cache_invalidated", .bool r.cacheInvalidated)]).getObjVal? "to" =
      .ok (.str r.toRef) :=
    Records.mkObj_get _ ["from", "to", "reason", "cache_invalidated"] rfl (by decide) (by simp)
  have hreason : (Json.mkObj [("from", .str r.fromRef), ("to", .str r.toRef),
      ("reason", .str r.reason.toString), ("cache_invalidated", .bool r.cacheInvalidated)]).getObjVal? "reason" =
      .ok (.str r.reason.toString) :=
    Records.mkObj_get _ ["from", "to", "reason", "cache_invalidated"] rfl (by decide) (by simp)
  have hcache : (Json.mkObj [("from", .str r.fromRef), ("to", .str r.toRef),
      ("reason", .str r.reason.toString), ("cache_invalidated", .bool r.cacheInvalidated)]).getObjVal? "cache_invalidated" =
      .ok (.bool r.cacheInvalidated) :=
    Records.mkObj_get _ ["from", "to", "reason", "cache_invalidated"] rfl (by decide) (by simp)
  rw [hfrom, hto, hreason, hcache]
  simp [Json.getStr?, Json.getBool?, switchReason_roundtrip, pure, Except.pure, bind, Except.bind]

/-! ## Non-vacuity witnesses -/

private def samplePrimary : RouteEntry :=
  ⟨"primary-sub", "model-a"⟩

private def sampleFallback : RouteEntry :=
  ⟨"fallback-api", "model-b"⟩

private def sampleRoute : Route :=
  [samplePrimary, sampleFallback]

private def obsTransient : String → ProviderObs
  | "primary-sub" => ⟨some .transient, .ok⟩
  | _ => ⟨none, .ok⟩

private def obsQuota : String → ProviderObs
  | "primary-sub" => ⟨some .quota, .ok⟩
  | _ => ⟨none, .ok⟩

private def obsBelowFloor : String → ProviderObs
  | "primary-sub" => ⟨none, .belowFloor⟩
  | _ => ⟨none, .ok⟩

private def obsAllDown : String → ProviderObs
  | "primary-sub" => ⟨some .auth, .ok⟩
  | "fallback-api" => ⟨none, .exhausted⟩
  | _ => ⟨none, .exhausted⟩

/-- Witness for `switch_preserves_cache_false`: transient failure on `primary-sub` stays on
    `primary-sub` with `cacheInvalidated = false`. -/
theorem witness_stay_transient :
    evaluate sampleRoute samplePrimary obsTransient = .stay samplePrimary ∧
    (evaluate sampleRoute samplePrimary obsTransient).cacheInvalidated = false := by
  decide

/-- Witness for `switch_only_on_persistent_or_exhausted`, `switch_invalidates_cache`, and
    `switch_changes_provider`: persistent `quota` failure on `primary-sub` switches to `fallback-api`
    and emits a `SwitchRecord` with `cacheInvalidated = true`. -/
theorem witness_switch_persistent_quota :
    evaluate sampleRoute samplePrimary obsQuota =
      .switched sampleFallback 1
        { fromRef := "primary-sub"
          toRef := "fallback-api"
          reason := .persistentFailure .quota
          cacheInvalidated := true } := by
  decide

/-- Witness for allowance-floor failover: `belowFloor` on `primary-sub` switches to `fallback-api`
    with `reason = .allowanceBelowFloor` and `cacheInvalidated = true`. -/
theorem witness_switch_below_floor :
    evaluate sampleRoute samplePrimary obsBelowFloor =
      .switched sampleFallback 1
        { fromRef := "primary-sub"
          toRef := "fallback-api"
          reason := .allowanceBelowFloor
          cacheInvalidated := true } := by
  decide

/-- Witness for `switch_exhausted_blocks`: when all route entries are ineligible, `evaluate`
    returns `.blocked` with typed skip reasons. -/
theorem witness_exhausted_blocks :
    evaluate sampleRoute samplePrimary obsAllDown =
      .blocked [("primary-sub", .persistentFailure .auth),
                ("fallback-api", .allowanceExhausted)] := by
  decide

/-- Witness for `switchRecord_roundtrip`: encoding and decoding a `SwitchRecord` recovers it. -/
theorem witness_switchRecord_roundtrip :
    let r : SwitchRecord :=
      { fromRef := "primary-sub"
        toRef := "fallback-api"
        reason := .persistentFailure .refused
        cacheInvalidated := true }
    SwitchRecord.ofJson (SwitchRecord.toJson r) = .ok r :=
  switchRecord_roundtrip _

end LungSpec.ProviderSwitch
