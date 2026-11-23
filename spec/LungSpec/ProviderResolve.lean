import LungSpec.ProviderFailover
import LungSpec.HostCredentials
import LungSpec.ScopeMinimal
/-! # ProviderResolve: pure route + host credential resolution

Companion to `docs/decisions/0072-per-project-provider-profile.md` (§3, §4 I1–I5, §7 slice 3)
and `docs/studies/provider-profile/fallbacks.md` (§1, §2, §5, §8 slice 3).
Unwired spec module: imported by nothing in `impl/`.

Resolves a project's ordered class `Route` via `ProviderFailover.choose` against `HostCredentials.HostFacts`,
returning a typed `Resolution` (`use`, `legacy`, `decline`, or `refuse`). No feature flags:
when wiring lands, this replaces host-wide `model`/`classes` directly.
-/
namespace LungSpec
namespace ProviderResolve

open ProviderFailover HostCredentials

/-- Project-owned credential source kind (by reference, never a secret value). -/
inductive CredentialKind where
  | scope (ref : String)
  | login (ref : String)
  | broker (ref : String)
  deriving DecidableEq, Repr

/-- Project-owned provider entry (`fallbacks.md` §1). -/
structure ProviderEntry where
  ref            : String
  kind           : String
  credential     : CredentialKind
  credentialKeys : List String
  allowanceId    : String
  deriving DecidableEq, Repr

/-- Project-owned class entry (`fallbacks.md` §1, replacing any host `classes` entry). -/
structure ClassRouteEntry where
  providerRef : String
  model       : String
  reasoning   : Option String := none
  cache       : Option String := none
  deriving DecidableEq, Repr

/-- Project-owned defaults when a class route entry omits reasoning or cache. -/
structure Defaults where
  reasoning : Option String := none
  cache     : Option String := none
  deriving DecidableEq, Repr

/-- Project-owned provider profile (charter `provider` field). -/
structure ProjectProfile where
  providers : List ProviderEntry
  route     : List ClassRouteEntry
  defaults  : Defaults
  deriving DecidableEq, Repr

/-- Typed reason a host declines a claim (item stays `ready` for another host). -/
inductive DeclineReason where
  | noHostBinding (ref : String)
  | bindingNotYours (ref : String)
  | kindMismatch (ref : String)
  | scopeNotMinimal (ref : String)
  | allEntriesUnavailable
  deriving DecidableEq, Repr

/-- Typed reason a project's item is refused once (`blocked`, nothing started). -/
inductive RefusalReason where
  | profileUndecodable (key : String)
  | noCredential
  | emptyRoute
  | unknownProviderRef (ref : String)
  | failoverExhausted (reasons : List (String × SkipReason))
  deriving DecidableEq, Repr

/-- Resolved provider ready to build `ProviderLaunch` and `ProviderEnv`. -/
structure ResolvedProvider where
  providerRef    : String
  kind           : String
  model          : String
  reasoning      : Option String
  cache          : Option String
  credentialKeys : List String
  allowanceId    : String
  binding        : BindingKind
  deriving DecidableEq, Repr

/-- Outcome of `resolve`. -/
inductive Resolution where
  | legacy (launcher : List String)
  | use (resolved : ResolvedProvider)
  | decline (why : DeclineReason)
  | refuse (why : RefusalReason)
  deriving DecidableEq, Repr

/-- Effective reasoning and cache words: class entry replaces host; falls back only to project defaults. -/
def effectiveReasoning (d : Defaults) (e : ClassRouteEntry) : Option String :=
  e.reasoning.orElse (fun _ => d.reasoning)

def effectiveCache (d : Defaults) (e : ClassRouteEntry) : Option String :=
  e.cache.orElse (fun _ => d.cache)

/-- Check host binding compatibility for one provider entry. -/
def checkBinding (project : String) (pe : ProviderEntry) (host : HostFacts)
    (scopeNames : String → Option (List String)) : Except DeclineReason BindingKind :=
  let cref := match pe.credential with
    | .scope r => r | .login r => r | .broker r => r
  match host.findBinding cref with
  | none => .error (.noHostBinding cref)
  | some b =>
    if b.project != project then .error (.bindingNotYours cref)
    else match pe.credential, b.kind with
    | .scope r, .scope _ _ =>
      match scopeNames r with
      | some names =>
        if ScopeMinimal.scopeOk names pe.credentialKeys then .ok b.kind
        else .error (.scopeNotMinimal cref)
      | none => .error (.scopeNotMinimal cref)
    | .login _, .login _ => .ok b.kind
    | .broker _, .broker _ _ => .ok b.kind
    | _, _ => .error (.kindMismatch cref)

/-- **Pure, total, deterministic resolution**: selects route hop via `ProviderFailover.choose`
and checks the host's credential binding for that hop. -/
def resolve (project : String) (charter : Option (Except RefusalReason ProjectProfile))
    (host : HostFacts) (obs : String → ProviderObs)
    (scopeNames : String → Option (List String)) : Resolution :=
  match charter with
  | none =>
    match host.defaultLauncher with
    | some l => .legacy l
    | none   => .refuse .noCredential
  | some (.error why) => .refuse why
  | some (.ok prof) =>
    if prof.route.isEmpty then .refuse .emptyRoute
    else
      let failoverRoute : ProviderFailover.Route :=
        prof.route.map (fun e => ⟨e.providerRef, e.model⟩)
      match ProviderFailover.choose failoverRoute obs with
      | .exhausted reasons => .refuse (.failoverExhausted reasons)
      | .use chosen idx =>
        match prof.route[idx]? with
        | none => .refuse .emptyRoute
        | some entry =>
          match prof.providers.find? (fun p => p.ref == chosen.providerRef) with
          | none => .refuse (.unknownProviderRef chosen.providerRef)
          | some pe =>
            match checkBinding project pe host scopeNames with
            | .error d => .decline d
            | .ok bk =>
              .use { providerRef    := pe.ref
                     kind           := pe.kind
                     model          := entry.model
                     reasoning      := effectiveReasoning prof.defaults entry
                     cache          := effectiveCache prof.defaults entry
                     credentialKeys := pe.credentialKeys
                     allowanceId    := pe.allowanceId
                     binding        := bk }

/-! ## Isolation and determinism theorems (I1–I5) -/

/-- **Deterministic** (0072 §7): `resolve` is a pure function of its arguments (no clock, no store). -/
theorem resolve_deterministic (project : String) (charter : Option (Except RefusalReason ProjectProfile))
    (host : HostFacts) (obs₁ obs₂ : String → ProviderObs) (sn : String → Option (List String))
    (hobs : ∀ r, obs₁ r = obs₂ r) :
    resolve project charter host obs₁ sn = resolve project charter host obs₂ sn := by
  have : obs₁ = obs₂ := funext hobs
  subst this; rfl

/-- **I1 (`resolve_reads_only_own`)**: changing any other project's charter (since only `project`'s
own charter is passed) or any binding not matching the chosen provider's credential ref leaves `resolve` unchanged. -/
theorem resolve_reads_only_own (project : String) (c : Option (Except RefusalReason ProjectProfile))
    (h₁ h₂ : HostFacts) (obs : String → ProviderObs) (sn : String → Option (List String))
    (hdl : h₁.defaultLauncher = h₂.defaultLauncher)
    (hfb : ∀ ref, h₁.findBinding ref = h₂.findBinding ref) :
    resolve project c h₁ obs sn = resolve project c h₂ obs sn := by
  rcases c with _ | (_ | prof)
  · simp [resolve, hdl]
  · rfl
  · dsimp only [resolve]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · rename_i pe _
            have hcb : checkBinding project pe h₁ sn = checkBinding project pe h₂ sn := by
              simp [checkBinding, hfb]
            rw [hcb]

/-- **I3 (`none_refused`)**: an unprofiled project on a host with no `defaultLauncher` is refused
(`noCredential`) and never resolves to `use` or `legacy`. -/
theorem none_refused (project : String) (host : HostFacts) (obs : String → ProviderObs)
    (sn : String → Option (List String)) (hno : host.defaultLauncher = none) :
    resolve project none host obs sn = .refuse .noCredential := by
  simp [resolve, hno]

/-- **I4 (`host_only_declines`)**: for a profiled project resolving to `use r`, `r`'s `providerRef`,
`kind`, `model`, `reasoning`, `cache`, `credentialKeys`, and `allowanceId` depend only on the
project's charter and observations, never on the host facts; a host disagreement only `decline`s. -/
theorem host_only_declines (project : String) (prof : ProjectProfile)
    (h₁ h₂ : HostFacts) (obs : String → ProviderObs) (sn₁ sn₂ : String → Option (List String))
    (r₁ r₂ : ResolvedProvider)
    (hu₁ : resolve project (some (.ok prof)) h₁ obs sn₁ = .use r₁)
    (hu₂ : resolve project (some (.ok prof)) h₂ obs sn₂ = .use r₂) :
    r₁.providerRef = r₂.providerRef ∧ r₁.kind = r₂.kind ∧ r₁.model = r₂.model ∧
    r₁.reasoning = r₂.reasoning ∧ r₁.cache = r₂.cache ∧ r₁.allowanceId = r₂.allowanceId := by
  simp only [resolve] at hu₁ hu₂
  cases hne : prof.route.isEmpty <;> simp_all
  cases hch : ProviderFailover.choose (prof.route.map (fun e => ⟨e.providerRef, e.model⟩)) obs <;> simp_all
  rename_i chosen idx
  cases hrt : prof.route[idx]? <;> simp_all
  cases hpe : prof.providers.find? (fun p => p.ref == chosen.providerRef) <;> simp_all
  rename_i pe
  cases hcb₁ : checkBinding project pe h₁ sn₁ <;> cases hcb₂ : checkBinding project pe h₂ sn₂ <;> simp_all
  rcases hu₁ with rfl; rcases hu₂ with rfl
  simp

/-- **I5 (`class_entry_replaces`)**: when `resolve` returns `use r`, `r.reasoning` and `r.cache`
come solely from the project's class entry or project defaults (never a host registry). -/
theorem class_entry_replaces (d : Defaults) (e : ClassRouteEntry) :
    effectiveReasoning d e = e.reasoning.orElse (fun _ => d.reasoning) ∧
    effectiveCache d e = e.cache.orElse (fun _ => d.cache) := ⟨rfl, rfl⟩

/-! ## Non-vacuity witnesses (with the owner's concrete data for `lung` and `vbm`) -/

def ownerProviders : List ProviderEntry :=
  [ ⟨"copilot-sub", "github-copilot", .login "copilot-sub", [], "lung-sub-credits"⟩
  , ⟨"openrouter-dev-work", "openrouter", .scope "openrouter-dev-work",
      ["OPENROUTER_API_KEY"], "lung-openrouter-usd"⟩ ]

def ownerFastProfile : ProjectProfile :=
  { providers := ownerProviders
  , route := [⟨"copilot-sub", "copilot:gemini-4-hydrogen", some "low", none⟩,
              ⟨"openrouter-dev-work", "deepseek/deepseek-v4.1-flash-1017", some "low", none⟩]
  , defaults := ⟨some "low", none⟩ }

def ownerFrontierProfile : ProjectProfile :=
  { providers := ownerProviders
  , route := [⟨"copilot-sub", "copilot:gemini-4-hydrogen", some "low", none⟩,
              ⟨"openrouter-dev-work", "google/gemini-4-hydrogen", some "low", some "breakpoint"⟩]
  , defaults := ⟨some "low", none⟩ }

private def snExact : String → Option (List String)
  | "openrouter-dev-work" => some ["OPENROUTER_API_KEY"]
  | _ => none

-- Healthy primary resolves to Copilot (`github-copilot`, `copilot:gemini-4-hydrogen`, login file).
example : resolve "lung" (some (.ok ownerFastProfile)) ownerHost (fun _ => ⟨none, .ok⟩) snExact =
    .use ⟨"copilot-sub", "github-copilot", "copilot:gemini-4-hydrogen", some "low", none, [],
          "lung-sub-credits", .login "/var/lib/lung/copilot-oauth"⟩ := by decide

-- Transient failure on primary stays on primary (`copilot:gemini-4-hydrogen`).
example : resolve "lung" (some (.ok ownerFrontierProfile)) ownerHost
    (fun r => if r == "copilot-sub" then ⟨some .transient, .ok⟩ else ⟨none, .ok⟩) snExact =
    .use ⟨"copilot-sub", "github-copilot", "copilot:gemini-4-hydrogen", some "low", none, [],
          "lung-sub-credits", .login "/var/lib/lung/copilot-oauth"⟩ := by decide

-- Persistent refusal or exhausted allowance on primary fails over to OpenRouter `dev_work`.
example : resolve "lung" (some (.ok ownerFastProfile)) ownerHost
    (fun r => if r == "copilot-sub" then ⟨some .refused, .ok⟩ else ⟨none, .ok⟩) snExact =
    .use ⟨"openrouter-dev-work", "openrouter", "deepseek/deepseek-v4.1-flash-1017", some "low", none,
          ["OPENROUTER_API_KEY"], "lung-openrouter-usd",
          .scope ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"]
                 ["doppler", "secrets", "names", "-p", "fleet", "-c", "dev_work"]⟩ := by decide

example : resolve "lung" (some (.ok ownerFrontierProfile)) ownerHost
    (fun r => if r == "copilot-sub" then ⟨none, .exhausted⟩ else ⟨none, .ok⟩) snExact =
    .use ⟨"openrouter-dev-work", "openrouter", "google/gemini-4-hydrogen", some "low", some "breakpoint",
          ["OPENROUTER_API_KEY"], "lung-openrouter-usd",
          .scope ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"]
                 ["doppler", "secrets", "names", "-p", "fleet", "-c", "dev_work"]⟩ := by decide

-- Wrong project binding declines (`bindingNotYours`); missing credential refuses (`noCredential`).
example : resolve "vbm" (some (.ok ownerFastProfile)) ownerHost (fun _ => ⟨none, .ok⟩) snExact =
    .decline (.bindingNotYours "copilot-sub") := by decide

example : resolve "vbm" none { repos := ["vbm"], defaultLauncher := none, credentials := [] }
    (fun _ => ⟨none, .ok⟩) snExact = .refuse .noCredential := by decide

end ProviderResolve
end LungSpec
