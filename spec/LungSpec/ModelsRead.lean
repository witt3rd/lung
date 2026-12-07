import LungSpec.Policy

/-! # LungSpec.ModelsRead: monadic orchestration for `Lung.Models` (Scores I-03)

Moves `thisKind` and `resolve` orchestration (and their `IO` wrappers) out of `Lung.Models`
(`impl/Lung/Models.lean`) into `LungSpec.ModelsRead` as polymorphic monadic functions over typed
environment-lookup ports and `IO` wrappers over `IO.getEnv`:

* `thisKindM`: reads `Policy.roleVar` and `Policy.agentKindVar` via `getEnv` and delegates to
  `Policy.kindOf`.
* `resolveM`: reads `Policy.profileVar` and `Policy.providerVar` via `getEnv`, and
  `Policy.modelVarOf kind` and `Policy.modelVar` via `getVar`, delegates to `Policy.routeOf`,
  and attaches `cache` as route data.
* `ioThisKind`, `ioResolve`: concrete `IO` wrappers over `IO.getEnv` so `Lung.Models` is pure
  `abbrev`s.

Proved, each beside a non-vacuity witness:
* `thisKindM_eq`, `thisKindM_chief`, `thisKindM_steward`, `thisKindM_solo`: `thisKindM` equals
  `Policy.kindOf` on the two looked-up variables; `chief`/`steward` resolve to themselves and
  other roles resolve to `.solo`.
* `resolveM_eq`: `resolveM` equals `{ Policy.routeOf ... with cache }`.
* `resolveM_cache`: `resolveM` preserves `cache` without altering model/copilot/source.
* `resolveM_role_wins`: per-role `LUNG_MODEL_<KIND>` wins over fleet `LUNG_MODEL` and house default.
* `resolveM_fleet`: fleet `LUNG_MODEL` wins when per-role is unset.
* `resolveM_house`: house default is used when both per-role and fleet are unset.
* `resolveM_model_nonempty`: resolved route always has a nonempty model name.
* `resolveM_copilot_prefix`: `copilot:` prefix selects the Copilot route with `profile.getD "default"`.
* `resolveM_openrouter_prefix`: `openrouter:` prefix selects the OpenRouter route (`copilot = none`).
* `ioThisKind_eq`, `ioResolve_eq`: the `IO` wrappers delegate directly to `thisKindM` / `resolveM`
  over `IO.getEnv`.

Not proved: that `IO.getEnv` returns the OS process environment (`scripts/test_models.sh` tests
the `lung-agent` binary). -/

namespace LungSpec.ModelsRead

open LungSpec.Policy

/-- Read the process `Kind` from `Policy.roleVar` and `Policy.agentKindVar` via `getEnv`. -/
@[inline] def thisKindM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) : m Kind := do
  let role ← getEnv roleVar
  let agentKind ← getEnv agentKindVar
  pure (kindOf role agentKind)

/-- Resolve the `Route` for `kind` from `getEnv` (profile/provider) and `getVar`
(per-role/fleet model), attaching `cache` as route data. -/
@[inline] def resolveM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (getVar : String → m (Option String))
    (kind : Kind)
    (cache : Option String := none) : m Route := do
  let profile ← getEnv profileVar
  let provider ← getEnv providerVar
  let per ← getVar (modelVarOf kind)
  let fleet ← getVar modelVar
  let r := routeOf kind profile provider per fleet
  pure { r with cache }

/-- Read the process `Kind` from `IO.getEnv`. -/
@[inline] def ioThisKind : IO Kind :=
  thisKindM (fun k => (IO.getEnv k : IO (Option String)))

/-- Resolve the `Route` for `kind` in `IO`, reading profile/provider from `IO.getEnv`
and per-role/fleet model from `get` (defaulting to `IO.getEnv`), with `cache` attached. -/
@[inline] def ioResolve (kind : Kind)
    (get : String → IO (Option String) := fun k => (IO.getEnv k : IO (Option String)))
    (cache : Option String := none) : IO Route :=
  resolveM (fun k => (IO.getEnv k : IO (Option String))) get kind cache

/-! ## Theorems and non-vacuity witnesses -/

theorem thisKindM_eq (getEnv : String → Id (Option String)) :
    thisKindM getEnv = kindOf (getEnv roleVar) (getEnv agentKindVar) := rfl

theorem thisKindM_chief (getEnv : String → Id (Option String))
    (h : getEnv roleVar = some "chief") :
    thisKindM getEnv = .chief := by
  simp [thisKindM_eq, h, kindOf_chief]

theorem thisKindM_steward (getEnv : String → Id (Option String))
    (h : getEnv roleVar = some "steward") :
    thisKindM getEnv = .steward := by
  simp [thisKindM_eq, h, kindOf_steward]

theorem thisKindM_solo (getEnv : String → Id (Option String))
    (r : String) (hr : getEnv roleVar = some r)
    (h1 : r ≠ "chief") (h2 : r ≠ "steward") :
    thisKindM getEnv = .solo := by
  simp [thisKindM_eq, hr, kindOf_role r _ h1 h2]

example : thisKindM (m := Id) (fun k => if k == roleVar then some "steward" else none) = .steward := rfl

example : thisKindM (m := Id) (fun k => if k == agentKindVar then some "crew" else none) = .crew := rfl

theorem resolveM_eq (getEnv getVar : String → Id (Option String))
    (kind : Kind) (cache : Option String) :
    resolveM getEnv getVar kind cache =
      { routeOf kind (getEnv profileVar) (getEnv providerVar) (getVar (modelVarOf kind)) (getVar modelVar) with cache } := rfl

theorem resolveM_cache (getEnv getVar : String → Id (Option String))
    (kind : Kind) (cache : Option String) :
    (resolveM getEnv getVar kind cache).cache = cache := rfl

theorem resolveM_role_wins (getEnv getVar : String → Id (Option String))
    (kind : Kind) (cache : Option String) (s : String)
    (h : getVar (modelVarOf kind) = some s) :
    (resolveM getEnv getVar kind cache).source = modelVarOf kind := by
  simp [resolveM_eq, h, routeOf_role_wins]

theorem resolveM_fleet (getEnv getVar : String → Id (Option String))
    (kind : Kind) (cache : Option String) (s : String)
    (hper : getVar (modelVarOf kind) = none)
    (hfleet : getVar modelVar = some s) :
    (resolveM getEnv getVar kind cache).source = modelVar := by
  simp [resolveM_eq, hper, hfleet, routeOf_fleet]

theorem resolveM_house (getEnv getVar : String → Id (Option String))
    (kind : Kind) (cache : Option String)
    (hper : getVar (modelVarOf kind) = none)
    (hfleet : getVar modelVar = none) :
    (resolveM getEnv getVar kind cache).source = "the house default" := by
  simp [resolveM_eq, hper, hfleet, routeOf_house]

theorem resolveM_model_nonempty (getEnv getVar : String → Id (Option String))
    (kind : Kind) (cache : Option String) :
    (resolveM getEnv getVar kind cache).model.isEmpty = false := by
  simpa [resolveM_eq] using
    routeOf_model_nonempty kind (getEnv profileVar) (getEnv providerVar) (getVar (modelVarOf kind)) (getVar modelVar)

theorem resolveM_copilot_prefix (getEnv getVar : String → Id (Option String))
    (kind : Kind) (cache : Option String) (s : String)
    (hper : getVar (modelVarOf kind) = some s)
    (hpre : s.startsWith "copilot:" = true) :
    (resolveM getEnv getVar kind cache).copilot = some ((getEnv profileVar).getD "default") := by
  simp [resolveM_eq, hper, routeOf_copilot_prefix, hpre]

theorem resolveM_openrouter_prefix (getEnv getVar : String → Id (Option String))
    (kind : Kind) (cache : Option String) (s : String)
    (hper : getVar (modelVarOf kind) = some s)
    (hpre : s.startsWith "openrouter:" = true)
    (hno : s.startsWith "copilot:" = false) :
    (resolveM getEnv getVar kind cache).copilot = none := by
  simp [resolveM_eq, hper, routeOf_openrouter_prefix, hpre, hno]

theorem ioThisKind_eq :
    ioThisKind = thisKindM (fun k => (IO.getEnv k : IO (Option String))) := rfl

theorem ioResolve_eq (kind : Kind)
    (get : String → IO (Option String)) (cache : Option String) :
    ioResolve kind get cache =
      resolveM (fun k => (IO.getEnv k : IO (Option String))) get kind cache := rfl

example :
    let getEnv := fun _ => none
    let getVar := fun k => if k == modelVarOf .validator then some "openrouter:deepseek/y" else if k == modelVar then some "claude-z" else none
    let r := resolveM (m := Id) getEnv getVar .validator (some "breakpoint")
    r.model = "deepseek/y" ∧ r.copilot = none ∧ r.source = "LUNG_MODEL_VALIDATOR" ∧ r.cache = some "breakpoint" := by
  have h1 : (resolveM (m := Id) (fun _ => none)
      (fun k => if k == modelVarOf .validator then some "openrouter:deepseek/y" else if k == modelVar then some "claude-z" else none)
      .validator (some "breakpoint")).copilot = none := by
    apply resolveM_openrouter_prefix _ _ .validator (some "breakpoint") "openrouter:deepseek/y" rfl <;> native_decide
  have h2 : (resolveM (m := Id) (fun _ => none)
      (fun k => if k == modelVarOf .validator then some "openrouter:deepseek/y" else if k == modelVar then some "claude-z" else none)
      .validator (some "breakpoint")).model = "deepseek/y" := by
    native_decide
  exact ⟨h2, h1, rfl, rfl⟩

example :
    let getEnv := fun k => if k == providerVar then some "github-copilot" else none
    let getVar := fun _ => none
    let r := resolveM (m := Id) getEnv getVar .crew none
    r.model = "claude-sonnet-5.5" ∧ r.copilot = some "default" ∧ r.source = "the house default" :=
  ⟨rfl, rfl, rfl⟩

example : ioThisKind = thisKindM (fun k => (IO.getEnv k : IO (Option String))) ∧
    ioResolve .solo = resolveM (fun k => (IO.getEnv k : IO (Option String))) (fun k => (IO.getEnv k : IO (Option String))) .solo none :=
  ⟨ioThisKind_eq, ioResolve_eq _ _ _⟩

end LungSpec.ModelsRead
