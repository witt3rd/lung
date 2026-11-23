/-! # ProviderFailover: pure, deterministic failover over an ordered class route

Companion to `docs/decisions/0072-per-project-provider-profile.md` (Addendum 2026-11-22)
and `docs/studies/provider-profile/fallbacks.md` (§2, §8 slice 2).
Unwired spec module: imported by nothing in `impl/`.

Failover is a total, deterministic, pure function of typed per-provider observations
(`FailureKind`, `AllowanceState`) and an ordered `Route` (`List RouteEntry`, head is primary,
tail is fallbacks in order). Never a counter, never a timer, never a heuristic on prose.
Transient observations fail toward **staying on the primary** (`choose_stays_primary_transient`);
persistent failures or an allowance at/below its floor move to the first eligible fallback
(`choose_never_below_floor`); recovery back to the primary is the same pure function over fresh
observations such as a period reset (`choose_recovery_on_reset`).
-/
namespace LungSpec
namespace ProviderFailover

/-- Typed failure kinds already classified by the harness (`fallbacks.md` §2). -/
inductive FailureKind where
  /-- Connection refused / transport unreachable. -/
  | refused
  /-- 403 / policy refusal. -/
  | forbidden
  /-- 429 / quota exhausted at provider. -/
  | quota
  /-- 401 / expired or invalid credential. -/
  | auth
  /-- Context / request limit exceeded. -/
  | overflow
  /-- `CallProgress` judged `stuck` and the resumed session did not recover. -/
  | stalledUnrecovered
  /-- Route / model not served by this provider. -/
  | unreachableRoute
  /-- Transient fault (e.g. 5xx, socket reset, or `CallProgress` `progressing`/`unavailable`). -/
  | transient
  deriving DecidableEq, Repr

/-- Whether a failure kind is persistent (triggers failover) vs transient (stays on primary). -/
def FailureKind.isPersistent : FailureKind → Bool
  | .transient => false
  | _ => true

/-- Allowance state from the shared ledger (0071). -/
inductive AllowanceState where
  | ok
  | belowFloor
  | exhausted
  | periodReset
  deriving DecidableEq, Repr

/-- Whether an allowance state permits routing to this provider. -/
def AllowanceState.isEligible : AllowanceState → Bool
  | .ok | .periodReset => true
  | .belowFloor | .exhausted => false

/-- Per-provider observation state (pure data, no clock). -/
structure ProviderObs where
  lastFailure : Option FailureKind
  allowance   : AllowanceState
  deriving DecidableEq, Repr

/-- One hop in a class's ordered route (self-contained until slice 1 `ProviderProfile` lands). -/
structure RouteEntry where
  providerRef : String
  model       : String
  deriving DecidableEq, Repr

/-- Ordered route per class: head is primary, tail is fallbacks in order. -/
abbrev Route := List RouteEntry

/-- Typed reason an entry was skipped when all entries are exhausted. -/
inductive SkipReason where
  | allowanceBelowFloor
  | allowanceExhausted
  | persistentFailure (kind : FailureKind)
  deriving DecidableEq, Repr

/-- Result of `choose`: either a selected route entry and its 0-based index, or all entries exhausted. -/
inductive FailoverChoice where
  | use (entry : RouteEntry) (index : Nat)
  | exhausted (reasons : List (String × SkipReason))
  deriving DecidableEq, Repr

/-- Whether a single provider observation is eligible to serve. -/
def isEligible (o : ProviderObs) : Bool :=
  o.allowance.isEligible &&
  match o.lastFailure with
  | none => true
  | some k => !k.isPersistent

/-- Typed skip reason for an ineligible observation. -/
def skipReason (o : ProviderObs) : Option SkipReason :=
  match o.allowance with
  | .belowFloor => some .allowanceBelowFloor
  | .exhausted  => some .allowanceExhausted
  | .ok | .periodReset =>
    match o.lastFailure with
    | some k => if k.isPersistent then some (.persistentFailure k) else none
    | none   => none

private def chooseAux (obs : String → ProviderObs) :
    Nat → Route → List (String × SkipReason) → FailoverChoice
  | _, [], reasons => .exhausted reasons.reverse
  | idx, e :: rest, reasons =>
    let o := obs e.providerRef
    if isEligible o then .use e idx
    else
      let r := match skipReason o with
        | some sr => sr
        | none    => .allowanceExhausted
      chooseAux obs (idx + 1) rest ((e.providerRef, r) :: reasons)

/-- **The failover decision**: total, deterministic, pure function of `route` and `obs`.
Selects the first eligible entry in `route` order (primary at index 0 first, failing toward
staying on the primary for transient observations), or `exhausted` with typed reasons. -/
def choose (route : Route) (obs : String → ProviderObs) : FailoverChoice :=
  chooseAux obs 0 route []

private theorem chooseAux_use_eligible (obs : String → ProviderObs) :
    ∀ (idx : Nat) (r : Route) (acc : List (String × SkipReason)) (e : RouteEntry) (i : Nat),
      chooseAux obs idx r acc = .use e i →
      isEligible (obs e.providerRef) = true ∧ (obs e.providerRef).allowance.isEligible = true := by
  intro idx r
  induction r generalizing idx with
  | nil =>
    intro acc e i h
    simp [chooseAux] at h
  | cons hd tl ih =>
    intro acc e i h
    unfold chooseAux at h
    dsimp only at h
    split at h
    · rename_i helig
      simp only [FailoverChoice.use.injEq] at h
      rcases h with ⟨rfl, _⟩
      refine ⟨helig, ?_⟩
      simp only [isEligible, Bool.and_eq_true] at helig
      exact helig.1
    · exact ih (idx + 1) _ e i h

/-- **Never below floor or exhausted**: `choose` never selects an entry whose allowance is
`belowFloor` or `exhausted`. -/
theorem choose_never_below_floor (route : Route) (obs : String → ProviderObs)
    (e : RouteEntry) (i : Nat) (h : choose route obs = .use e i) :
    (obs e.providerRef).allowance ≠ .belowFloor ∧ (obs e.providerRef).allowance ≠ .exhausted := by
  have helig := (chooseAux_use_eligible obs 0 route [] e i h).2
  cases ha : (obs e.providerRef).allowance <;> simp_all [AllowanceState.isEligible]

/-- **Fail toward staying on primary**: for a `transient` (or `none`) observation on the primary
with an eligible allowance, `choose` selects the primary (`index = 0`). -/
theorem choose_stays_primary_transient (primary : RouteEntry) (fallbacks : Route)
    (obs : String → ProviderObs)
    (ha : (obs primary.providerRef).allowance.isEligible = true)
    (hf : (obs primary.providerRef).lastFailure = none ∨
          (obs primary.providerRef).lastFailure = some .transient) :
    choose (primary :: fallbacks) obs = .use primary 0 := by
  have helig : isEligible (obs primary.providerRef) = true := by
    unfold isEligible
    rcases hf with hnone | htr
    · simp [ha, hnone]
    · simp [ha, htr, FailureKind.isPersistent]
  simp [choose, chooseAux, helig]

/-- **Total and deterministic**: `choose` is a pure function of `route` and `obs` (no clock,
no counter): equal inputs always produce equal choices. -/
theorem choose_deterministic_total (route : Route) (obs₁ obs₂ : String → ProviderObs)
    (hobs : ∀ ref, obs₁ ref = obs₂ ref) :
    choose route obs₁ = choose route obs₂ := by
  have hfun : obs₁ = obs₂ := funext hobs
  subst hfun
  rfl

/-- **Single-provider equivalence**: for a singleton route `[e]`, `choose` either selects `e`
at index `0` or returns `exhausted` (behaves as today's single-provider path). -/
theorem choose_single_provider_eq (e : RouteEntry) (obs : String → ProviderObs) :
    choose [e] obs = .use e 0 ∨ ∃ reasons, choose [e] obs = .exhausted reasons := by
  unfold choose chooseAux
  dsimp only
  split
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩

/-- **Recovery on period reset**: a `periodReset` observation with no persistent failure
restores eligibility of the primary, so `choose` immediately selects it at index `0`. -/
theorem choose_recovery_on_reset (primary : RouteEntry) (fallbacks : Route)
    (obs : String → ProviderObs)
    (hreset : (obs primary.providerRef).allowance = .periodReset)
    (hclear : (obs primary.providerRef).lastFailure = none ∨
              (obs primary.providerRef).lastFailure = some .transient) :
    choose (primary :: fallbacks) obs = .use primary 0 :=
  choose_stays_primary_transient primary fallbacks obs (by simp [hreset, AllowanceState.isEligible]) hclear

/-! ## Non-vacuity witnesses (with the owner's concrete data for `lung` and `vbm`)

Primary route: Copilot subscription (`copilot:gemini-4-hydrogen` for every class).
Fallback route: OpenRouter (`dev_work` scope `OPENROUTER_API_KEY`):
- `fast` and `everyday`: `deepseek/deepseek-v4.1-flash-1017`
- `frontier`: `google/gemini-4-hydrogen`
-/

def ownerFastRoute : Route :=
  [⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩,
   ⟨"openrouter-dev-work", "deepseek/deepseek-v4.1-flash-1017"⟩]

def ownerEverydayRoute : Route :=
  [⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩,
   ⟨"openrouter-dev-work", "deepseek/deepseek-v4.1-flash-1017"⟩]

def ownerFrontierRoute : Route :=
  [⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩,
   ⟨"openrouter-dev-work", "google/gemini-4-hydrogen"⟩]

private def obsHealthy : String → ProviderObs
  | _ => ⟨none, .ok⟩

private def obsPrimaryTransient : String → ProviderObs
  | "copilot-sub" => ⟨some .transient, .ok⟩
  | _ => ⟨none, .ok⟩

private def obsPrimaryBelowFloor : String → ProviderObs
  | "copilot-sub" => ⟨none, .belowFloor⟩
  | _ => ⟨none, .ok⟩

private def obsPrimaryRefused : String → ProviderObs
  | "copilot-sub" => ⟨some .refused, .ok⟩
  | _ => ⟨none, .ok⟩

private def obsPrimaryReset : String → ProviderObs
  | "copilot-sub" => ⟨none, .periodReset⟩
  | _ => ⟨none, .ok⟩

private def obsAllExhausted : String → ProviderObs
  | "copilot-sub" => ⟨some .quota, .exhausted⟩
  | "openrouter-dev-work" => ⟨some .refused, .ok⟩
  | _ => ⟨none, .belowFloor⟩

-- Healthy primary stays on primary (`copilot:gemini-4-hydrogen`) for all three classes.
example : choose ownerFastRoute obsHealthy =
    .use ⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩ 0 := by decide
example : choose ownerEverydayRoute obsHealthy =
    .use ⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩ 0 := by decide
example : choose ownerFrontierRoute obsHealthy =
    .use ⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩ 0 := by decide

-- `choose_stays_primary_transient`: transient failure on primary keeps primary at index 0.
example : choose ownerEverydayRoute obsPrimaryTransient =
    .use ⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩ 0 := by decide

-- `choose_never_below_floor`: primary below floor fails over to OpenRouter fallback (index 1).
example : choose ownerFastRoute obsPrimaryBelowFloor =
    .use ⟨"openrouter-dev-work", "deepseek/deepseek-v4.1-flash-1017"⟩ 1 := by decide
example : choose ownerFrontierRoute obsPrimaryBelowFloor =
    .use ⟨"openrouter-dev-work", "google/gemini-4-hydrogen"⟩ 1 := by decide

-- Persistent refusal on primary fails over to OpenRouter fallback (index 1).
example : choose ownerEverydayRoute obsPrimaryRefused =
    .use ⟨"openrouter-dev-work", "deepseek/deepseek-v4.1-flash-1017"⟩ 1 := by decide

-- `choose_recovery_on_reset`: period reset on primary restores primary (index 0).
example : choose ownerFrontierRoute obsPrimaryReset =
    .use ⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩ 0 := by decide

-- `choose_single_provider_eq`: singleton route either selects primary or returns exhausted.
example : choose [⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩] obsHealthy =
    .use ⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩ 0 := by decide
example : choose [⟨"copilot-sub", "copilot:gemini-4-hydrogen"⟩] obsAllExhausted =
    .exhausted [("copilot-sub", .allowanceExhausted)] := by decide

-- All entries ineligible returns typed `exhausted` with reasons per entry.
example : choose ownerFrontierRoute obsAllExhausted =
    .exhausted [("copilot-sub", .allowanceExhausted),
                ("openrouter-dev-work", .persistentFailure .refused)] := by decide

end ProviderFailover
end LungSpec
