import Lean.Data.Json
import LungSpec.Route
/-! # LungSpec.ProviderProfile: per-project provider profiles, ordered routes and fallbacks (decision 0072, slice 1)

`incubating: candidate vbm-allowance` (for the general `Allowance` types; the project-profile types are specific to this product).
Unwired specification (no `impl/` imports this yet; no feature flag). A project's `provider` charter block is
typed data: an ordered list of `ProviderEntry` backends (each with a safe `Ref`, `ProviderKind`,
`CredentialSource`, `Allowance`, and `AdapterData`), ordered per-class routes (`fast`, `everyday`, `frontier`,
with `routeDefault`), per-project `Defaults`, and project-owned `ProjectLimits` (`fusePico`, `wallSeconds`,
no defaults or constants of ours).

Decode invariants (refused with a typed `Refusal` naming the key, never guessed at runtime):
* `providers` is non-empty and `ref` values are unique (`duplicateProviderRef`).
* Every class `Route` is non-empty (`emptyRoute`).
* Every `RouteEntry.providerRef` resolves to an entry in `providers` (`unknownProviderRef`).
* Every `CredentialSource` is required (`missing` / `wrongType` / `invalidRef`), and `Ref` accepts only
  `[A-Za-z0-9._-]`, non-empty (`invalidRef`).
* `ProjectLimits` values are positive (`invalidLimit`), and each `Allowance` is well-formed (`Allowance.WellFormed`).
* Fleet-level `Fleet.wellFormed`: a credential reference appears in at most one charter, and an allowance id
  appears with at most one credential reference (`allowance_one_per_credential`).

Proved, each beside a non-vacuity witness (`decide` / `simp`), including concrete witnesses with the owner's
route data for the `lung` and `vbm` projects:
* `ref_charset`: an accepted `Ref` holds only safe characters `[A-Za-z0-9._-]` and is non-empty.
* `empty_route_refused`: an empty class route is refused naming the class (`emptyRoute`).
* `unknown_provider_ref_refused`: a route hop naming an unknown `providerRef` is refused (`unknownProviderRef`).
* `duplicate_provider_ref_refused`: two provider entries with the same `ref` are refused (`duplicateProviderRef`).
* `decode_requires_credential`: a provider entry missing `credential` is refused naming it.
* `class_entry_total`: every `Route.Class` resolves to a non-empty `Route` in any well-formed `ProviderProfile`.
* `allowance_one_per_credential`: `Fleet.wellFormed` guarantees unique credential refs and unique allowance ids. -/
namespace LungSpec.ProviderProfile
open Lean

/-! ## Safe reference identifier -/

/-- Allowed characters for a reference identifier: alphanumeric, `-`, `_`, `.`. -/
def isRefChar (c : Char) : Bool :=
  c.isAlphanum || c == '-' || c == '_' || c == '.'

/-- Non-empty string of `isRefChar` characters (no whitespace, quotes, or shell metacharacters). -/
def isValidRef (s : String) : Bool :=
  s != "" && s.toList.all isRefChar

/-- A safe identifier (letters, digits, `-`, `_`, `.`; non-empty, no whitespace or shell metacharacters). -/
structure Ref where
  val : String
  valid : isValidRef val = true
  deriving DecidableEq, Repr

/-- An accepted `Ref` is non-empty and every character satisfies `isRefChar`. -/
theorem ref_charset (r : Ref) : r.val ≠ "" ∧ ∀ c ∈ r.val.toList, isRefChar c = true := by
  have hv := r.valid
  unfold isValidRef at hv
  rw [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at hv
  exact hv

/-! ## Provider profile types (0071 + 0072 addendum) -/

/-- Wire adapter identifier (data, e.g. `"copilot"`, `"openrouter"`). -/
abbrev ProviderKind := String

/-- Per-provider adapter metadata (endpoint, credential key names, headers) as key-value data. -/
abbrev AdapterData := List (String × String)

/-- Credential source by reference (never a secret value). -/
inductive CredentialSource where
  | scope (ref : Ref)
  | login (ref : Ref)
  | broker (ref : Ref)
  deriving DecidableEq, Repr

def CredentialSource.ref : CredentialSource → Ref
  | .scope r | .login r | .broker r => r

/-- Allowance unit (0071): units never mix. -/
inductive AllowanceUnit where
  | money (currency : String)
  | credits
  | requests
  | tokens
  deriving DecidableEq, Repr

/-- Allowance grant (0071). -/
inductive Grant where
  | entitlement (n : Nat)
  | balance (n : Option Nat)
  | unlimited
  deriving DecidableEq, Repr

/-- Allowance period (0071). -/
inductive Period where
  | resetAt (instant : Option Nat)
  | rolling (seconds : Nat)
  | none
  deriving DecidableEq, Repr

/-- Allowance remaining source (0071). -/
inductive RemainingSource where
  | reported
  | counted
  | bothLower
  | bothFresh
  deriving DecidableEq, Repr

/-- Allowance overage policy (0071). -/
inductive Overage where
  | refused
  | billed (moneyAllowance : String) (rate : Nat)
  deriving DecidableEq, Repr

/-- Where an allowance is checked (0071). -/
inductive CheckPoint where
  | claim
  | call
  deriving DecidableEq, Repr

/-- Typed allowance (0071, section 1). -/
structure Allowance where
  id      : String
  unit    : AllowanceUnit
  grant   : Grant
  period  : Period
  source  : RemainingSource
  overage : Overage
  floor   : Nat := 0
  check   : List CheckPoint
  deriving DecidableEq, Repr

def Allowance.periodOk : Grant → Period → Bool
  | .entitlement _, .none => false
  | .balance _, .none => true
  | .balance _, _ => false
  | _, _ => true

/-- Well-formedness of an allowance (0071): non-empty id, entitlement has a period, balance has none,
check list is non-empty. -/
def Allowance.WellFormed (a : Allowance) : Prop :=
  a.id ≠ "" ∧ Allowance.periodOk a.grant a.period = true ∧ a.check ≠ []

instance (a : Allowance) : Decidable a.WellFormed := by
  unfold Allowance.WellFormed
  infer_instance

/-- One configured provider backend for a project. -/
structure ProviderEntry where
  ref        : Ref
  kind       : ProviderKind
  credential : CredentialSource
  allowance  : Allowance
  adapter    : AdapterData := []
  deriving DecidableEq, Repr

/-- One hop in a class's ordered route. -/
structure RouteEntry where
  providerRef : Ref
  model       : String
  reasoning   : Option (List (Route.Level × String)) := none
  cache       : Option String := none
  deriving DecidableEq, Repr

/-- Ordered route per class: head is primary, tail is fallbacks in order. -/
abbrev Route := List RouteEntry

/-- Validated model class identifier: covers LLM classes (`fast`, `everyday`, `frontier`),
non-LLM classes (`decision`, `embedding`, `tts`, `stt`), and any future class without schema change. -/
abbrev ModelClass := Ref

/-- Typed class-to-route entry: `(className, orderedRoute)`. -/
structure ClassRoute where
  cls   : ModelClass
  route : Route
  deriving DecidableEq, Repr

/-- Per-class ordered routes as an extensible typed map (`List ClassRoute`) and default class. -/
structure ProjectModels where
  routes       : List ClassRoute
  routeDefault : ModelClass
  deriving DecidableEq, Repr

/-- Core LLM classes required on every project profile. -/
def coreLlmClasses : List String := ["fast", "everyday", "frontier"]

/-- Known non-LLM classes (extensible: any valid `Ref` is accepted as a `ModelClass`). -/
def knownNonLlmClasses : List String := ["decision", "embedding", "tts", "stt"]

/-- Look up the ordered route for a `ModelClass`; returns `none` if not configured (fail closed). -/
def ProjectModels.lookup (m : ProjectModels) (c : ModelClass) : Option Route :=
  (m.routes.find? (fun cr => cr.cls == c)).map (·.route)

/-- Look up the ordered route by raw class name string; returns `none` if not configured. -/
def ProjectModels.lookupStr (m : ProjectModels) (name : String) : Option Route :=
  (m.routes.find? (fun cr => cr.cls.val == name)).map (·.route)

/-- Convenience lookup for a `Route.Class` (returns `[]` if absent, non-empty in any `WellFormed` profile). -/
def ProjectModels.forClass (m : ProjectModels) (c : Route.Class) : Route :=
  let name := match c with
    | .fast => "fast"
    | .everyday => "everyday"
    | .frontier => "frontier"
  (m.lookupStr name).getD []

/-- Project-wide fallback for reasoning/cache words when a `RouteEntry` omits them. -/
structure Defaults where
  reasoning : Option String := none
  cache     : Option String := none
  deriving DecidableEq, Repr

/-- Project-owned runaway ceilings (data, never constants of ours). -/
structure ProjectLimits where
  fusePico    : Nat
  wallSeconds : Nat
  deriving DecidableEq, Repr

/-- Complete per-project provider profile. -/
structure ProviderProfile where
  providers : List ProviderEntry
  models    : ProjectModels
  defaults  : Defaults
  limits    : ProjectLimits
  deriving DecidableEq, Repr

/-! ## Well-formedness (single profile and fleet) -/

/-- Check whether `ref` is defined in `providers`. -/
def hasProviderRef (providers : List ProviderEntry) (r : Ref) : Bool :=
  providers.any (fun p => p.ref == r)

/-- Profile well-formedness: non-empty unique providers, unique class keys in `models.routes`,
every configured class route is non-empty and resolves to `providers`, the three core LLM classes
and `routeDefault` are present, every allowance is well-formed, and limits are positive. -/
def WellFormed (p : ProviderProfile) : Prop :=
  p.providers ≠ [] ∧
  (p.providers.map (·.ref)).Nodup ∧
  (p.models.routes.map (·.cls)).Nodup ∧
  (∀ cr ∈ p.models.routes, cr.route ≠ [] ∧ ∀ e ∈ cr.route, hasProviderRef p.providers e.providerRef = true) ∧
  (∀ c ∈ coreLlmClasses, (p.models.lookupStr c).isSome = true) ∧
  (p.models.lookup p.models.routeDefault).isSome = true ∧
  (∀ e ∈ p.providers, e.allowance.WellFormed) ∧
  0 < p.limits.fusePico ∧ 0 < p.limits.wallSeconds

instance (p : ProviderProfile) : Decidable (WellFormed p) := by
  unfold WellFormed
  infer_instance

/-- Fleet-level well-formedness (I9): across all project profiles, every credential reference is unique
and every allowance id appears with at most one credential reference. -/
def Fleet.wellFormed (profiles : List ProviderProfile) : Prop :=
  let entries := profiles.flatMap (·.providers)
  (entries.map (fun e => e.credential.ref)).Nodup ∧
  (entries.map (fun e => e.allowance.id)).Nodup

instance (ps : List ProviderProfile) : Decidable (Fleet.wellFormed ps) := by
  unfold Fleet.wellFormed
  infer_instance

/-! ## JSON Decoder -/

/-- Why decoding a `ProviderProfile` was refused, always naming the offending key or reference. -/
inductive Refusal where
  | missing (key : String)
  | wrongType (key : String)
  | empty (key : String)
  | invalidRef (key value : String)
  | duplicateProviderRef (ref : String)
  | emptyRoute (cls : String)
  | unknownProviderRef (cls ref : String)
  | invalidAllowance (id : String)
  | invalidLimit (key : String)
  | invalidClass (value : String)
  | invalidCredential (key : String)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

private def reqStr (pre : String) (j : Json) (k : String) : Except Refusal String :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok (.str s) => if s.isEmpty then .error (.empty (pre ++ k)) else .ok s
  | .ok _ => .error (.wrongType (pre ++ k))

private def optStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match j.getObjVal? k with
  | .error _ => .ok none
  | .ok .null => .ok none
  | .ok (.str s) => .ok (some s)
  | .ok _ => .error (.wrongType k)

private def reqPosNat (pre : String) (j : Json) (k : String) : Except Refusal Nat :=
  match j.getObjVal? k with
  | .error _ => .error (.missing (pre ++ k))
  | .ok v => match v.getNat? with
    | .ok n => if 0 < n then .ok n else .error (.invalidLimit (pre ++ k))
    | .error _ => .error (.wrongType (pre ++ k))

def decodeRef (key : String) (s : String) : Except Refusal Ref :=
  if h : isValidRef s = true then .ok ⟨s, h⟩ else .error (.invalidRef key s)

def decodeClass : String → Except Refusal Route.Class
  | "fast" => .ok .fast
  | "everyday" => .ok .everyday
  | "frontier" => .ok .frontier
  | s => .error (.invalidClass s)

def decodeLevel : String → Option Route.Level
  | "none" => some .none
  | "low" => some .low
  | "normal" => some .normal
  | "high" => some .high
  | _ => none

def decodeCredential (j : Json) : Except Refusal CredentialSource := do
  let cj ← match j.getObjVal? "credential" with
    | .error _ => .error (.missing "credential")
    | .ok v => .ok v
  let src ← reqStr "credential." cj "source"
  let refS ← reqStr "credential." cj "ref"
  let r ← decodeRef "credential.ref" refS
  match src with
  | "scope" => .ok (.scope r)
  | "login" => .ok (.login r)
  | "broker" => .ok (.broker r)
  | _ => .error (.invalidCredential "credential.source")

private def decodeUnit : Json → Except Refusal AllowanceUnit
  | .str "credits" => .ok .credits
  | .str "requests" => .ok .requests
  | .str "tokens" => .ok .tokens
  | .str "money(USD)" => .ok (.money "USD")
  | .str s => if s.startsWith "money(" && s.endsWith ")" then .ok (.money s) else .error (.wrongType "allowance.unit")
  | _ => .error (.wrongType "allowance.unit")

private def decodeGrant (j : Json) : Except Refusal Grant :=
  match j.getObjVal? "entitlement" with
  | .ok v => match v.getNat? with
    | .ok n => .ok (.entitlement n)
    | .error _ => .error (.wrongType "allowance.grant.entitlement")
  | .error _ => match j.getObjVal? "balance" with
    | .ok .null => .ok (.balance none)
    | .ok v => match v.getNat? with
      | .ok n => .ok (.balance (some n))
      | .error _ => .error (.wrongType "allowance.grant.balance")
    | .error _ => match j.getObjVal? "unlimited" with
      | .ok (.bool true) => .ok .unlimited
      | _ => .error (.wrongType "allowance.grant")

private def decodePeriod : Json → Except Refusal Period
  | .str "resetAt" => .ok (.resetAt none)
  | .str "rolling" => .ok (.rolling 0)
  | .str "none" => .ok .none
  | .obj _ => .error (.wrongType "allowance.period")
  | _ => .error (.wrongType "allowance.period")

private def decodeSource : Json → Except Refusal RemainingSource
  | .str "reported" => .ok .reported
  | .str "counted" => .ok .counted
  | .str "both(lower)" => .ok .bothLower
  | .str "both(fresh)" => .ok .bothFresh
  | _ => .error (.wrongType "allowance.source")

private def decodeOverage : Json → Except Refusal Overage
  | .str "refused" => .ok .refused
  | .obj o =>
    match o.get? "billed" with
    | some b => do
      let ma ← reqStr "allowance.overage." b "allowance"
      let rate ← reqPosNat "allowance.overage." b "rate"
      .ok (.billed ma rate)
    | none => .error (.wrongType "allowance.overage")
  | _ => .error (.wrongType "allowance.overage")

private def decodeCheckItem : Json → Except Refusal CheckPoint
  | .str "claim" => .ok .claim
  | .str "call" => .ok .call
  | _ => .error (.wrongType "allowance.check")

def decodeAllowance (j : Json) : Except Refusal Allowance := do
  let aj ← match j.getObjVal? "allowance" with
    | .error _ => .error (.missing "allowance")
    | .ok v => .ok v
  let id ← reqStr "allowance." aj "id"
  let unit ← match aj.getObjVal? "unit" with
    | .error _ => .error (.missing "allowance.unit")
    | .ok v => decodeUnit v
  let grant ← match aj.getObjVal? "grant" with
    | .error _ => .error (.missing "allowance.grant")
    | .ok v => decodeGrant v
  let period ← match aj.getObjVal? "period" with
    | .error _ => .error (.missing "allowance.period")
    | .ok v => decodePeriod v
  let source ← match aj.getObjVal? "source" with
    | .error _ => .error (.missing "allowance.source")
    | .ok v => decodeSource v
  let overage ← match aj.getObjVal? "overage" with
    | .error _ => .error (.missing "allowance.overage")
    | .ok v => decodeOverage v
  let floor ← match aj.getObjVal? "floor" with
    | .error _ => .ok 0
    | .ok v => match v.getNat? with
      | .ok n => .ok n
      | .error _ => .error (.wrongType "allowance.floor")
  let check ← match aj.getObjVal? "check" with
    | .error _ => .error (.missing "allowance.check")
    | .ok (.arr xs) => xs.toList.mapM decodeCheckItem
    | .ok _ => .error (.wrongType "allowance.check")
  let a : Allowance := { id, unit, grant, period, source, overage, floor, check }
  if a.WellFormed then .ok a else .error (.invalidAllowance id)

private def decodeAdapter (j : Json) : Except Refusal AdapterData :=
  match j.getObjVal? "adapter" with
  | .error _ | .ok .null => .ok []
  | .ok (.obj o) => o.toList.mapM fun kv =>
    match kv.2 with
    | .str s => .ok (kv.1, s)
    | _ => .error (.wrongType ("adapter." ++ kv.1))
  | .ok _ => .error (.wrongType "adapter")

def decodeProvider (j : Json) : Except Refusal ProviderEntry := do
  let refS ← reqStr "" j "ref"
  let ref ← decodeRef "ref" refS
  let kind ← reqStr "" j "kind"
  let credential ← decodeCredential j
  let allowance ← decodeAllowance j
  let adapter ← decodeAdapter j
  .ok { ref, kind, credential, allowance, adapter }

private def decodeReasoningMap (j : Json) : Except Refusal (Option (List (Route.Level × String))) :=
  match j.getObjVal? "reasoning" with
  | .error _ | .ok .null => .ok none
  | .ok (.obj o) => do
    let pairs ← o.toList.mapM fun kv =>
      match decodeLevel kv.1, kv.2 with
      | some lvl, .str w => .ok (lvl, w)
      | _, _ => .error (.wrongType "reasoning")
    .ok (some pairs)
  | .ok _ => .error (.wrongType "reasoning")

def decodeRouteEntry (j : Json) : Except Refusal RouteEntry := do
  let refS ← reqStr "" j "providerRef"
  let providerRef ← decodeRef "providerRef" refS
  let model ← reqStr "" j "model"
  let reasoning ← decodeReasoningMap j
  let cache ← optStr j "cache"
  .ok { providerRef, model, reasoning, cache }

def decodeRoute (cls : String) (j : Json) : Except Refusal Route :=
  match j.getObjVal? cls with
  | .error _ => .error (.missing ("models." ++ cls))
  | .ok (.arr xs) => do
    let entries ← xs.toList.mapM decodeRouteEntry
    if entries.isEmpty then .error (.emptyRoute cls) else .ok entries
  | .ok _ => .error (.wrongType ("models." ++ cls))

private def firstDupRef : List Ref → Option Ref
  | [] => none
  | r :: rs => if r ∈ rs then some r else firstDupRef rs

private def checkRouteRefs (cls : String) (providers : List ProviderEntry) : Route → Except Refusal Unit
  | [] => .ok ()
  | e :: es =>
    if hasProviderRef providers e.providerRef then checkRouteRefs cls providers es
    else .error (.unknownProviderRef cls e.providerRef.val)

private def decodeClassRoutes (o : Std.TreeMap.Raw String Json compare) : Except Refusal (List ClassRoute) :=
  o.toList.filterMapM fun kv =>
    if kv.1 == "routeDefault" then .ok none
    else do
      let cls ← decodeRef ("models." ++ kv.1) kv.1
      match kv.2 with
      | .arr xs => do
        let entries ← xs.toList.mapM decodeRouteEntry
        if entries.isEmpty then .error (.emptyRoute kv.1) else .ok (some ⟨cls, entries⟩)
      | _ => .error (.wrongType ("models." ++ kv.1))

def decodeModels (j : Json) : Except Refusal ProjectModels := do
  let mj ← match j.getObjVal? "models" with
    | .error _ => .error (.missing "models")
    | .ok v => .ok v
  let obj ← match mj with
    | .obj o => .ok o
    | _ => .error (.wrongType "models")
  let routes ← decodeClassRoutes obj
  for c in coreLlmClasses do
    if !(routes.any (fun cr => cr.cls.val == c)) then
      .error (.missing ("models." ++ c))
  let defS ← reqStr "models." mj "routeDefault"
  let routeDefault ← decodeRef "models.routeDefault" defS
  if !(routes.any (fun cr => cr.cls == routeDefault)) then
    .error (.invalidClass defS)
  .ok { routes, routeDefault }

def decodeDefaults (j : Json) : Except Refusal Defaults :=
  match j.getObjVal? "defaults" with
  | .error _ | .ok .null => .ok {}
  | .ok dj => do
    let reasoning ← optStr dj "reasoning"
    let cache ← optStr dj "cache"
    .ok { reasoning, cache }

def decodeLimits (j : Json) : Except Refusal ProjectLimits := do
  let lj ← match j.getObjVal? "limits" with
    | .error _ => .error (.missing "limits")
    | .ok v => .ok v
  let fusePico ← reqPosNat "limits." lj "fusePico"
  let wallSeconds ← reqPosNat "limits." lj "wallSeconds"
  .ok { fusePico, wallSeconds }

/-- Decode a project's `provider` charter block, enforcing all structural invariants. -/
def decode (j : Json) : Except Refusal ProviderProfile := do
  let providers ← match j.getObjVal? "providers" with
    | .error _ => .error (.missing "providers")
    | .ok (.arr xs) => xs.toList.mapM decodeProvider
    | .ok _ => .error (.wrongType "providers")
  if providers.isEmpty then .error (.empty "providers") else pure ()
  match firstDupRef (providers.map (·.ref)) with
  | some dup => .error (.duplicateProviderRef dup.val)
  | none => pure ()
  let models ← decodeModels j
  for cr in models.routes do
    checkRouteRefs cr.cls.val providers cr.route
  let defaults ← decodeDefaults j
  let limits ← decodeLimits j
  .ok { providers, models, defaults, limits }

/-! ## Theorems -/

/-- A provider entry missing `credential` is refused naming `credential`. -/
theorem decode_requires_credential (j : Json) (refS kind : String) (r : Ref)
    (href : reqStr "" j "ref" = .ok refS) (hvalid : decodeRef "ref" refS = .ok r)
    (hkind : reqStr "" j "kind" = .ok kind) (hc : ∀ v, j.getObjVal? "credential" ≠ .ok v) :
    decodeProvider j = .error (.missing "credential") := by
  have hget : ∃ e, j.getObjVal? "credential" = .error e := by
    cases hg : j.getObjVal? "credential" with
    | error e => exact ⟨e, rfl⟩
    | ok v => exact absurd hg (hc v)
  obtain ⟨e, he⟩ := hget
  simp [decodeProvider, href, hvalid, hkind, decodeCredential, he, bind, Except.bind]

/-- An empty class route (`[]`) is refused naming that class (`emptyRoute`). -/
theorem empty_route_refused (cls : String) (j : Json) (h : j.getObjVal? cls = .ok (Json.arr #[])) :
    decodeRoute cls j = .error (.emptyRoute cls) := by
  simp [decodeRoute, h, bind, Except.bind, pure, Except.pure]

/-- A route entry whose `providerRef` is not in `providers` is refused naming the class and ref. -/
theorem unknown_provider_ref_refused (cls : String) (providers : List ProviderEntry) (e : RouteEntry) (es : Route)
    (h : hasProviderRef providers e.providerRef = false) :
    checkRouteRefs cls providers (e :: es) = .error (.unknownProviderRef cls e.providerRef.val) := by
  simp [checkRouteRefs, h]

/-- Duplicate `ref` values in `providers` are refused naming the duplicate `ref`. -/
theorem duplicate_provider_ref_refused (j : Json) (ps : List ProviderEntry) (xs : Array Json) (dup : Ref)
    (harr : j.getObjVal? "providers" = .ok (Json.arr xs))
    (hmap : xs.toList.mapM decodeProvider = .ok ps) (hne : ps.isEmpty = false)
    (hdup : firstDupRef (ps.map (·.ref)) = some dup) :
    decode j = .error (.duplicateProviderRef dup.val) := by
  simp [decode, harr, hmap, hne, hdup, bind, Except.bind]

private theorem find?_eq_some_mem_map {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : xs.find? p = some x) : x ∈ xs :=
  List.mem_of_find?_eq_some h

/-- Every `Route.Class` resolves to a non-empty `Route` in any `WellFormed` `ProviderProfile`. -/
theorem class_entry_total (p : ProviderProfile) (hwf : WellFormed p) (c : Route.Class) :
    p.models.forClass c ≠ [] ∧ ∀ e ∈ p.models.forClass c, hasProviderRef p.providers e.providerRef = true := by
  have hcore := hwf.2.2.2.2.1
  have hroutes := hwf.2.2.2.1
  let name := match c with | .fast => "fast" | .everyday => "everyday" | .frontier => "frontier"
  have hmemCore : name ∈ coreLlmClasses := by cases c <;> decide
  have hsome := hcore name hmemCore
  unfold ProjectModels.lookupStr at hsome
  cases hfind : p.models.routes.find? (fun cr => cr.cls.val == name) with
  | none => simp [hfind] at hsome
  | some cr =>
    have hcrMem : cr ∈ p.models.routes := List.mem_of_find?_eq_some hfind
    have hcr := hroutes cr hcrMem
    have heq : p.models.forClass c = cr.route := by
      simp [ProjectModels.forClass, ProjectModels.lookupStr, name, hfind]
    rw [heq]
    exact hcr

/-- Looking up a configured `ModelClass` (e.g. `decision`, `embedding`, `tts`, `stt`, or any future class)
in a `WellFormed` profile returns a non-empty `Route` whose `providerRef`s all resolve. -/
theorem lookup_configured_class (p : ProviderProfile) (hwf : WellFormed p) (c : ModelClass) (rt : Route)
    (hlook : p.models.lookup c = some rt) :
    rt ≠ [] ∧ ∀ e ∈ rt, hasProviderRef p.providers e.providerRef = true := by
  unfold ProjectModels.lookup at hlook
  cases hfind : p.models.routes.find? (fun cr => cr.cls == c) with
  | none => simp [hfind] at hlook
  | some cr =>
    simp [hfind] at hlook
    subst hlook
    exact hwf.2.2.2.1 cr (List.mem_of_find?_eq_some hfind)

/-- Missing-class refusal (fail closed): looking up a `ModelClass` not present in `models.routes`
returns `none`, never falling back to a default or another class. -/
theorem lookup_missing_class_none (m : ProjectModels) (c : ModelClass)
    (habsent : ∀ cr ∈ m.routes, cr.cls ≠ c) :
    m.lookup c = none := by
  unfold ProjectModels.lookup
  cases hfind : m.routes.find? (fun cr => cr.cls == c) with
  | none => rfl
  | some cr =>
    have hmem := List.mem_of_find?_eq_some hfind
    have heq : (cr.cls == c) = true := List.find?_some (p := fun cr : ClassRoute => cr.cls == c) hfind
    rw [beq_iff_eq] at heq
    exact absurd heq (habsent cr hmem)

/-- `Fleet.wellFormed` guarantees that no two distinct entries in the fleet share a credential `ref`
or an `allowance.id`. -/
theorem allowance_one_per_credential (profiles : List ProviderProfile) (hwf : Fleet.wellFormed profiles) :
    let entries := profiles.flatMap (·.providers)
    (entries.map (fun e => e.credential.ref)).Nodup ∧ (entries.map (fun e => e.allowance.id)).Nodup :=
  hwf

/-! ## Non-vacuity witnesses (with the owner's concrete route data for `lung` and `vbm`) -/

private def copilotProviderJson (credRef allowanceId : String) : Json :=
  Json.mkObj
    [ ("ref", "copilot-primary")
    , ("kind", "copilot")
    , ("credential", Json.mkObj [("source", "login"), ("ref", credRef)])
    , ("allowance", Json.mkObj
        [ ("id", allowanceId)
        , ("unit", "credits")
        , ("grant", Json.mkObj [("entitlement", (1000000 : Nat))])
        , ("period", "resetAt")
        , ("source", "both(lower)")
        , ("overage", "refused")
        , ("floor", (100000 : Nat))
        , ("check", Json.arr #["claim"]) ]) ]

private def openrouterFallbackJson (allowanceId : String) : Json :=
  Json.mkObj
    [ ("ref", "openrouter-fallback")
    , ("kind", "openrouter")
    , ("credential", Json.mkObj [("source", "scope"), ("ref", "dev_work")])
    , ("allowance", Json.mkObj
        [ ("id", allowanceId)
        , ("unit", "money(USD)")
        , ("grant", Json.mkObj [("balance", Json.null)])
        , ("period", "none")
        , ("source", "counted")
        , ("overage", "refused")
        , ("floor", (0 : Nat))
        , ("check", Json.arr #["claim"]) ])
    , ("adapter", Json.mkObj [("credential_key", "OPENROUTER_API_KEY")]) ]

private def ownerModelsJson (withFallback : Bool) : Json :=
  let hop (pRef model : String) : Json :=
    Json.mkObj [("providerRef", pRef), ("model", model)]
  let route (fbModel : String) : Json :=
    if withFallback then Json.arr #[hop "copilot-primary" "copilot:gemini-4-hydrogen", hop "openrouter-fallback" fbModel]
    else Json.arr #[hop "copilot-primary" "copilot:gemini-4-hydrogen"]
  Json.mkObj
    [ ("fast", route "deepseek/deepseek-v4.1-flash-1017")
    , ("everyday", route "deepseek/deepseek-v4.1-flash-1017")
    , ("frontier", route "google/gemini-4-hydrogen")
    , ("routeDefault", "everyday") ]

/-- Owner's concrete multi-provider charter block for `lung`: Copilot primary (`copilot:gemini-4-hydrogen`
for every class) + OpenRouter `dev_work` (`OPENROUTER_API_KEY`) fallback (`deepseek/deepseek-v4.1-flash-1017`
for `fast`/`everyday`, `google/gemini-4-hydrogen` for `frontier`). -/
def wLungJson : Json :=
  Json.mkObj
    [ ("providers", Json.arr #[copilotProviderJson "lung-copilot" "lung-copilot-credits", openrouterFallbackJson "lung-openrouter-usd"])
    , ("models", ownerModelsJson true)
    , ("defaults", Json.mkObj [("reasoning", "low"), ("cache", Json.null)])
    , ("limits", Json.mkObj [("fusePico", (5000000000000 : Nat)), ("wallSeconds", (21600 : Nat))]) ]

/-- Owner's concrete multi-provider charter block for `vbm` (distinct credential ref and allowance ids). -/
def wVbmJson : Json :=
  Json.mkObj
    [ ("providers", Json.arr #[copilotProviderJson "vbm-copilot" "vbm-copilot-credits", openrouterFallbackJson "vbm-openrouter-usd"])
    , ("models", ownerModelsJson true)
    , ("defaults", Json.mkObj [("reasoning", "low"), ("cache", Json.null)])
    , ("limits", Json.mkObj [("fusePico", (5000000000000 : Nat)), ("wallSeconds", (21600 : Nat))]) ]

/-- Single-provider charter block (Copilot primary only). -/
def wSingleJson : Json :=
  Json.mkObj
    [ ("providers", Json.arr #[copilotProviderJson "single-copilot" "single-copilot-credits"])
    , ("models", ownerModelsJson false)
    , ("defaults", Json.mkObj [("reasoning", "low"), ("cache", Json.null)])
    , ("limits", Json.mkObj [("fusePico", (5000000000000 : Nat)), ("wallSeconds", (21600 : Nat))]) ]

/-- Witness: `lung` multi-provider profile decodes, is `WellFormed`, and carries the owner's exact routes. -/
theorem witness_lung_decodes :
    ∃ p, decode wLungJson = .ok p ∧ WellFormed p ∧
      (p.models.forClass .fast).map (·.model) = ["copilot:gemini-4-hydrogen", "deepseek/deepseek-v4.1-flash-1017"] ∧
      (p.models.forClass .everyday).map (·.model) = ["copilot:gemini-4-hydrogen", "deepseek/deepseek-v4.1-flash-1017"] ∧
      (p.models.forClass .frontier).map (·.model) = ["copilot:gemini-4-hydrogen", "google/gemini-4-hydrogen"] := by
  refine ⟨_, rfl, by decide, rfl, rfl, rfl⟩

/-- Extensible profile JSON including non-LLM classes (`decision`, `embedding`, `tts`, `stt`) and a custom class. -/
def wExtensibleJson : Json :=
  let hop (pRef model : String) : Json := Json.mkObj [("providerRef", pRef), ("model", model)]
  let models := Json.mkObj
    [ ("fast", Json.arr #[hop "copilot-primary" "m-fast"])
    , ("everyday", Json.arr #[hop "copilot-primary" "m-everyday"])
    , ("frontier", Json.arr #[hop "copilot-primary" "m-frontier"])
    , ("decision", Json.arr #[hop "openrouter-fallback" "m-decision"])
    , ("embedding", Json.arr #[hop "openrouter-fallback" "m-embed"])
    , ("tts", Json.arr #[hop "openrouter-fallback" "m-tts"])
    , ("stt", Json.arr #[hop "openrouter-fallback" "m-stt"])
    , ("routeDefault", "everyday") ]
  Json.mkObj
    [ ("providers", Json.arr #[copilotProviderJson "ext-copilot" "ext-copilot-credits", openrouterFallbackJson "ext-openrouter-usd"])
    , ("models", models)
    , ("defaults", Json.mkObj [("reasoning", "low"), ("cache", Json.null)])
    , ("limits", Json.mkObj [("fusePico", (5000000000000 : Nat)), ("wallSeconds", (21600 : Nat))]) ]

/-- Witness: non-LLM classes (`decision`, `embedding`, `tts`, `stt`) decode, are `WellFormed`, and resolve;
an unconfigured future class (`vision`) returns `none` (fail closed). -/
theorem witness_non_llm_and_missing_class :
    ∃ p, decode wExtensibleJson = .ok p ∧ WellFormed p ∧
      (p.models.lookup ⟨"decision", by decide⟩).map (·.map (·.model)) = some ["m-decision"] ∧
      (p.models.lookup ⟨"embedding", by decide⟩).map (·.map (·.model)) = some ["m-embed"] ∧
      (p.models.lookup ⟨"tts", by decide⟩).map (·.map (·.model)) = some ["m-tts"] ∧
      (p.models.lookup ⟨"stt", by decide⟩).map (·.map (·.model)) = some ["m-stt"] ∧
      p.models.lookup ⟨"vision", by decide⟩ = none := by
  refine ⟨_, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩

/-- Witness: `vbm` multi-provider profile decodes and is `WellFormed`. -/
theorem witness_vbm_decodes : ∃ p, decode wVbmJson = .ok p ∧ WellFormed p :=
  ⟨_, rfl, by decide⟩

/-- Witness: single-provider profile decodes and is `WellFormed`. -/
theorem witness_single_decodes : ∃ p, decode wSingleJson = .ok p ∧ WellFormed p :=
  ⟨_, rfl, by decide⟩

/-- Witness: `empty_route_refused` is non-vacuous (`fast = []` refused). -/
example : decodeRoute "fast" (Json.mkObj [("fast", Json.arr #[])]) = .error (.emptyRoute "fast") := by decide

/-- Witness: `unknown_provider_ref_refused` is non-vacuous. -/
example :
    checkRouteRefs "fast" [] [⟨⟨"missing-ref", by decide⟩, "m", none, none⟩] =
      .error (.unknownProviderRef "fast" "missing-ref") := by decide

/-- Witness: `duplicate_provider_ref_refused` is non-vacuous. -/
example :
    decode (Json.mkObj
      [ ("providers", Json.arr #[copilotProviderJson "c1" "a1", copilotProviderJson "c2" "a2"])
      , ("models", ownerModelsJson false)
      , ("limits", Json.mkObj [("fusePico", (1 : Nat)), ("wallSeconds", (1 : Nat))]) ]) =
      .error (.duplicateProviderRef "copilot-primary") := by decide

/-- Witness: `decode_requires_credential` is non-vacuous. -/
example :
    decodeProvider (Json.mkObj [("ref", "p1"), ("kind", "copilot")]) = .error (.missing "credential") := by decide

/-- Witness: `ref_charset` accepts valid refs and `decodeRef` rejects whitespace/metacharacters. -/
example : (decodeRef "ref" "dev_work").isOk = true ∧ decodeRef "ref" "bad ref;" = .error (.invalidRef "ref" "bad ref;") := by
  decide

/-- Witness: `Fleet.wellFormed` holds for distinct credential/allowance ids and fails on shared ones. -/
example :
    (∃ p1 p2, decode wSingleJson = .ok p1 ∧ decode wVbmJson = .ok p2 ∧ Fleet.wellFormed [p1, p2]) ∧
    (∃ p1, decode wLungJson = .ok p1 ∧ ¬ Fleet.wellFormed [p1, p1]) := by
  refine ⟨⟨_, _, rfl, rfl, by decide⟩, ⟨_, rfl, by decide⟩⟩

end LungSpec.ProviderProfile
