import LeanJson.Compat
import LungSpec.Identity
import LungSpec.JsonRead
import LungSpec.RegisterView
import LungSpec.SortCore

/-! # LungSpec.IdentityDb: typed `lung.agent_profiles`, `lung.identities`, `lung.scope_assignments` DB rows & `mesh.json` importer (decision 0080, **unwired**)

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Models the identity and profile tables added in `pool/migrations/0012_identities_profiles.json`
(`docs/studies/state-db/everything-else.md` §§1.2, 2.1):

1. **Typed DB rows**:
   - `AgentProfileRow` (`lung.agent_profiles`): `profile_id`, `tenant_id`, `scope_type`, `scope_id`,
     `profile_name`, `default_class`, `route_default_lvl`, `tool_set`, `read_only`, `agent_env`
     (non-secret string map, failing closed on raw secret keys), `orientation_tpl`, `version`, `updated_at`
   - `IdentityRow` (`lung.identities`): `identity_id`, `tenant_id`, `slug`, `display_name`, `kind_label`,
     `profile_id`, `orientation_text`, `identity_bank`, `class_bank_prefix`, `domain_bank_prefix`,
     `memory_zdr`, `channel_bindings`, `active`, `version`, `updated_at`
   - `ScopeAssignmentRow` (`lung.scope_assignments`): `assignment_id`, `tenant_id`, `scope_type`,
     `scope_id`, `identity_id`, `active`, `assigned_at`
   Each with `wellFormed`, canonical `toJson`, fail-closed `ofJson`, soundness (`ofJson_wellFormed`),
   and refusal theorems.

2. **DB-to-Registry projection (`toRegistry`, `decodeDbRegistry`)**:
   Projects active `IdentityRow`s + `AgentProfileRow`s into `LungSpec.Identity.Registry`,
   failing closed on missing `profile_id` references or duplicate/invalid slugs.

3. **`mesh.json` importer (`importMeshDoc`, `importMeshSql`)**:
   Decodes `mesh.json` via `LungSpec.Identity.decode`, validates profile slugs, assigns deterministic
   UUIDv5-shaped keys via `LungSpec.RegisterView.deterministicUuid`, and emits transactional,
   idempotent SQL (`begin; ... commit;`) upserting `lung.agent_profiles` and `lung.identities`.

Generic: no machine, network address, project, forge, or person is named. -/

namespace LungSpec.IdentityDb

open LeanJson.Compat
open LungSpec.Records (mkObj_get)
open LungSpec.RegisterView (sqlQuote deterministicUuid)
open LungSpec.SortCore

/-- Typed refusal reasons for `IdentityDb`, naming the offending field, key, or constraint. -/
inductive Refusal where
  | missing (key : String)
  | wrongType (key : String)
  | empty (key : String)
  | invalidSlug (key : String) (value : String)
  | invalidClass (value : String)
  | invalidScopeType (scopeType : String)
  | invalidKindLabel (kindLabel : String)
  | invalidVersion (version : Nat)
  | rawSecretForbidden (key : String)
  | unknownProfile (identitySlug : String) (profileId : String)
  | identityError (r : LungSpec.Identity.Refusal)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Human-readable refusal message. -/
def refusalMessage : Refusal → String
  | .missing k => s!"missing {k}"
  | .wrongType k => s!"wrong type for {k}"
  | .empty k => s!"empty {k}"
  | .invalidSlug k v => s!"invalid slug for {k}: {v}"
  | .invalidClass v => s!"invalid default_class: {v}"
  | .invalidScopeType s => s!"invalid scope_type: {s}"
  | .invalidKindLabel k => s!"invalid kind_label: {k}"
  | .invalidVersion v => s!"invalid version {v} (must be >= 1)"
  | .rawSecretForbidden k => s!"raw secret forbidden at {k}"
  | .unknownProfile slug pid => s!"identity {slug} references unknown profile_id {pid}"
  | .identityError r => s!"mesh identity error: {repr r}"

/-! ## Schema Validation Predicates (matching `0012_identities_profiles.json`) -/

private def isLowerAlnum (c : Char) : Bool :=
  ('a' ≤ c ∧ c ≤ 'z') || ('0' ≤ c ∧ c ≤ '9')

private def isSlugRestChar (c : Char) : Bool :=
  isLowerAlnum c || c == '.' || c == '_' || c == '-'

/-- `^[a-z0-9][a-z0-9._-]{0,62}$` -/
def validSlug (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => cs.length ≤ 62 && isLowerAlnum c && cs.all isSlugRestChar

private def isClassChar (c : Char) : Bool :=
  ('A' ≤ c ∧ c ≤ 'Z') || isSlugRestChar c

/-- `^[A-Za-z0-9._-]+$` -/
def validClass (s : String) : Bool :=
  !s.isEmpty && s.toList.all isClassChar

/-- `scope_type in ('tenant', 'organisation', 'portfolio', 'project')` for `lung.agent_profiles`. -/
def validProfileScopeType (s : String) : Bool :=
  s == "tenant" || s == "organisation" || s == "portfolio" || s == "project"

/-- `scope_type in ('organisation', 'portfolio', 'project')` for `lung.scope_assignments`. -/
def validAssignmentScopeType (s : String) : Bool :=
  s == "organisation" || s == "portfolio" || s == "project"

/-- `kind_label in ('project_steward', 'portfolio_steward', 'org_steward', 'being', 'service')`. -/
def validKindLabel (s : String) : Bool :=
  s == "project_steward" || s == "portfolio_steward" || s == "org_steward" ||
  s == "being" || s == "service"

/-- Forbidden raw-secret keys in `agent_env` (case-insensitive, matching `0012_identities_profiles.json`). -/
def rawSecretKeys : List String :=
  ["secret", "api_key", "password", "token", "private_key"]

private def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c ∧ c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

private def asciiLower (s : String) : String :=
  String.ofList (s.toList.map asciiLowerChar)

def isSecretKey (k : String) : Bool :=
  rawSecretKeys.contains (asciiLower k)

/-! ## Typed DB Rows -/

/-- Typed row of `lung.agent_profiles`. -/
structure AgentProfileRow where
  profileId       : String
  tenantId        : String
  scopeType       : String := "tenant"
  scopeId         : String
  profileName     : String
  defaultClass    : String
  routeDefaultLvl : String := "low"
  toolSet         : List String := []
  readOnly        : Bool := false
  agentEnv        : List (String × String) := []
  orientationTpl  : String := ""
  version         : Nat := 1
  updatedAt       : Option String := none
  deriving DecidableEq, Repr

/-- Typed row of `lung.identities`. -/
structure IdentityRow where
  identityId       : String
  tenantId         : String
  slug             : String
  displayName      : String
  kindLabel        : String
  profileId        : String
  orientationText  : String := ""
  identityBank     : Option String := none
  classBankPrefix  : String := "lung-class-"
  domainBankPrefix : String := "lung-domain-"
  memoryZdr        : Bool := true
  channelBindings  : List (String × String) := []
  active           : Bool := true
  version          : Nat := 1
  updatedAt        : Option String := none
  deriving DecidableEq, Repr

/-- Typed row of `lung.scope_assignments`. -/
structure ScopeAssignmentRow where
  assignmentId : String
  tenantId     : String
  scopeType    : String
  scopeId      : String
  identityId   : String
  active       : Bool := true
  assignedAt   : Option String := none
  deriving DecidableEq, Repr

def AgentProfileRow.wellFormed (p : AgentProfileRow) : Bool :=
  !p.profileId.isEmpty &&
  !p.tenantId.isEmpty &&
  validProfileScopeType p.scopeType &&
  !p.scopeId.isEmpty &&
  validSlug p.profileName &&
  validClass p.defaultClass &&
  !p.routeDefaultLvl.isEmpty &&
  p.agentEnv.all (fun kv => !kv.1.isEmpty && !isSecretKey kv.1) &&
  0 < p.version

def IdentityRow.wellFormed (i : IdentityRow) : Bool :=
  !i.identityId.isEmpty &&
  !i.tenantId.isEmpty &&
  validSlug i.slug &&
  !i.displayName.isEmpty &&
  validKindLabel i.kindLabel &&
  !i.profileId.isEmpty &&
  (match i.identityBank with | none => true | some b => !b.isEmpty) &&
  !i.classBankPrefix.isEmpty &&
  !i.domainBankPrefix.isEmpty &&
  0 < i.version

def ScopeAssignmentRow.wellFormed (a : ScopeAssignmentRow) : Bool :=
  !a.assignmentId.isEmpty &&
  !a.tenantId.isEmpty &&
  validAssignmentScopeType a.scopeType &&
  !a.scopeId.isEmpty &&
  !a.identityId.isEmpty

/-! ## Canonical JSON Encoding -/

private def optStrJson : Option String → Json
  | none => Json.null
  | some s => Json.str s

private def strMapToJson (kvs : List (String × String)) : Json :=
  Json.mkObj (kvs.map fun kv => (kv.1, Json.str kv.2))

def AgentProfileRow.fields (p : AgentProfileRow) : List (String × Json) :=
  [ ("profile_id", Json.str p.profileId)
  , ("tenant_id", Json.str p.tenantId)
  , ("scope_type", Json.str p.scopeType)
  , ("scope_id", Json.str p.scopeId)
  , ("profile_name", Json.str p.profileName)
  , ("default_class", Json.str p.defaultClass)
  , ("route_default_lvl", Json.str p.routeDefaultLvl)
  , ("tool_set", Json.arr (p.toolSet.map Json.str).toArray)
  , ("read_only", Json.bool p.readOnly)
  , ("agent_env", strMapToJson p.agentEnv)
  , ("orientation_tpl", Json.str p.orientationTpl)
  , ("version", (p.version : Json))
  , ("updated_at", optStrJson p.updatedAt) ]

def AgentProfileRow.keys : List String :=
  [ "profile_id", "tenant_id", "scope_type", "scope_id", "profile_name"
  , "default_class", "route_default_lvl", "tool_set", "read_only"
  , "agent_env", "orientation_tpl", "version", "updated_at" ]

def AgentProfileRow.toJson (p : AgentProfileRow) : Json :=
  Json.mkObj p.fields

def IdentityRow.fields (i : IdentityRow) : List (String × Json) :=
  [ ("identity_id", Json.str i.identityId)
  , ("tenant_id", Json.str i.tenantId)
  , ("slug", Json.str i.slug)
  , ("display_name", Json.str i.displayName)
  , ("kind_label", Json.str i.kindLabel)
  , ("profile_id", Json.str i.profileId)
  , ("orientation_text", Json.str i.orientationText)
  , ("identity_bank", optStrJson i.identityBank)
  , ("class_bank_prefix", Json.str i.classBankPrefix)
  , ("domain_bank_prefix", Json.str i.domainBankPrefix)
  , ("memory_zdr", Json.bool i.memoryZdr)
  , ("channel_bindings", strMapToJson i.channelBindings)
  , ("active", Json.bool i.active)
  , ("version", (i.version : Json))
  , ("updated_at", optStrJson i.updatedAt) ]

def IdentityRow.keys : List String :=
  [ "identity_id", "tenant_id", "slug", "display_name", "kind_label", "profile_id"
  , "orientation_text", "identity_bank", "class_bank_prefix", "domain_bank_prefix"
  , "memory_zdr", "channel_bindings", "active", "version", "updated_at" ]

def IdentityRow.toJson (i : IdentityRow) : Json :=
  Json.mkObj i.fields

def ScopeAssignmentRow.fields (a : ScopeAssignmentRow) : List (String × Json) :=
  [ ("assignment_id", Json.str a.assignmentId)
  , ("tenant_id", Json.str a.tenantId)
  , ("scope_type", Json.str a.scopeType)
  , ("scope_id", Json.str a.scopeId)
  , ("identity_id", Json.str a.identityId)
  , ("active", Json.bool a.active)
  , ("assigned_at", optStrJson a.assignedAt) ]

def ScopeAssignmentRow.keys : List String :=
  ["assignment_id", "tenant_id", "scope_type", "scope_id", "identity_id", "active", "assigned_at"]

def ScopeAssignmentRow.toJson (a : ScopeAssignmentRow) : Json :=
  Json.mkObj a.fields

/-! ## Fail-Closed JSON Decoding -/

private def fieldOf (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with | .ok .null => none | .ok v => some v | .error _ => none

private def reqStr (j : Json) (k : String) : Except Refusal String :=
  match fieldOf j k with
  | none => .error (.missing k)
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok s
  | some _ => .error (.wrongType k)

private def optStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match fieldOf j k with
  | none => .ok none
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok (some s)
  | some _ => .error (.wrongType k)

private def defStr (j : Json) (k dflt : String) : Except Refusal String :=
  match fieldOf j k with
  | none => .ok dflt
  | some (.str s) => .ok s
  | some _ => .error (.wrongType k)

private def defNonEmptyStr (j : Json) (k dflt : String) : Except Refusal String :=
  match fieldOf j k with
  | none => .ok dflt
  | some (.str s) => if s.isEmpty then .error (.empty k) else .ok s
  | some _ => .error (.wrongType k)

private def optBool (j : Json) (k : String) (dflt : Bool) : Except Refusal Bool :=
  match fieldOf j k with
  | none => .ok dflt
  | some (.bool b) => .ok b
  | some _ => .error (.wrongType k)

private def defVersion (j : Json) (k : String := "version") : Except Refusal Nat :=
  match fieldOf j k with
  | none => .ok 1
  | some v => match v.getNat? with
    | .ok n => if 0 < n then .ok n else .error (.invalidVersion n)
    | .error _ => .error (.wrongType k)

private def decodeStrList (key : String) : List Json → Except Refusal (List String)
  | [] => .ok []
  | .str s :: rest => do
    let tl ← decodeStrList key rest
    .ok (s :: tl)
  | _ :: _ => .error (.wrongType key)

private def decodeToolSet (j : Json) : Except Refusal (List String) :=
  match fieldOf j "tool_set" with
  | none => .ok []
  | some (.arr xs) => decodeStrList "tool_set" xs.toList
  | some _ => .error (.wrongType "tool_set")

private def decodeAgentEnvEntry (kv : String × Json) : Except Refusal (String × String) :=
  if kv.1.isEmpty then .error (.empty "agent_env")
  else if isSecretKey kv.1 then .error (.rawSecretForbidden s!"agent_env.{kv.1}")
  else match kv.2 with
    | .str v => .ok (kv.1, v)
    | _ => .error (.wrongType s!"agent_env.{kv.1}")

private def decodeAgentEnv (j : Json) : Except Refusal (List (String × String)) :=
  match fieldOf j "agent_env" with
  | none => .ok []
  | some (.obj o) => o.toList.mapM decodeAgentEnvEntry
  | some _ => .error (.wrongType "agent_env")

private def decodeChannelBindingEntry (kv : String × Json) : Except Refusal (String × String) :=
  match kv.2 with
  | .str v => .ok (kv.1, v)
  | _ => .error (.wrongType s!"channel_bindings.{kv.1}")

private def decodeChannelBindings (j : Json) : Except Refusal (List (String × String)) :=
  match fieldOf j "channel_bindings" with
  | none => .ok []
  | some (.obj o) => o.toList.mapM decodeChannelBindingEntry
  | some _ => .error (.wrongType "channel_bindings")

/-- Decode an `AgentProfileRow` from JSON, failing closed on invalid scope, slug, class, version, or secret keys in `agent_env`. -/
def AgentProfileRow.ofJson (j : Json) : Except Refusal AgentProfileRow := do
  let profileId ← reqStr j "profile_id"
  let tenantId ← reqStr j "tenant_id"
  let scopeType ← reqStr j "scope_type"
  if !validProfileScopeType scopeType then .error (.invalidScopeType scopeType)
  let scopeId ← reqStr j "scope_id"
  let profileName ← reqStr j "profile_name"
  if !validSlug profileName then .error (.invalidSlug "profile_name" profileName)
  let defaultClass ← reqStr j "default_class"
  if !validClass defaultClass then .error (.invalidClass defaultClass)
  let routeDefaultLvl ← defNonEmptyStr j "route_default_lvl" "low"
  let toolSet ← decodeToolSet j
  let readOnly ← optBool j "read_only" false
  let agentEnv ← decodeAgentEnv j
  let orientationTpl ← defStr j "orientation_tpl" ""
  let version ← defVersion j
  let updatedAt ← optStr j "updated_at"
  .ok { profileId, tenantId, scopeType, scopeId, profileName, defaultClass,
        routeDefaultLvl, toolSet, readOnly, agentEnv, orientationTpl, version, updatedAt }

/-- Decode an `IdentityRow` from JSON, failing closed on missing/empty fields, invalid slug, or invalid `kind_label`. -/
def IdentityRow.ofJson (j : Json) : Except Refusal IdentityRow := do
  let identityId ← reqStr j "identity_id"
  let tenantId ← reqStr j "tenant_id"
  let slug ← reqStr j "slug"
  if !validSlug slug then .error (.invalidSlug "slug" slug)
  let displayName ← reqStr j "display_name"
  let kindLabel ← reqStr j "kind_label"
  if !validKindLabel kindLabel then .error (.invalidKindLabel kindLabel)
  let profileId ← reqStr j "profile_id"
  let orientationText ← defStr j "orientation_text" ""
  let identityBank ← optStr j "identity_bank"
  let classBankPrefix ← defNonEmptyStr j "class_bank_prefix" "lung-class-"
  let domainBankPrefix ← defNonEmptyStr j "domain_bank_prefix" "lung-domain-"
  let memoryZdr ← optBool j "memory_zdr" true
  let channelBindings ← decodeChannelBindings j
  let active ← optBool j "active" true
  let version ← defVersion j
  let updatedAt ← optStr j "updated_at"
  .ok { identityId, tenantId, slug, displayName, kindLabel, profileId,
        orientationText, identityBank, classBankPrefix, domainBankPrefix,
        memoryZdr, channelBindings, active, version, updatedAt }

/-- Decode a `ScopeAssignmentRow` from JSON, failing closed on missing/empty fields or invalid `scope_type`. -/
def ScopeAssignmentRow.ofJson (j : Json) : Except Refusal ScopeAssignmentRow := do
  let assignmentId ← reqStr j "assignment_id"
  let tenantId ← reqStr j "tenant_id"
  let scopeType ← reqStr j "scope_type"
  if !validAssignmentScopeType scopeType then .error (.invalidScopeType scopeType)
  let scopeId ← reqStr j "scope_id"
  let identityId ← reqStr j "identity_id"
  let active ← optBool j "active" true
  let assignedAt ← optStr j "assigned_at"
  .ok { assignmentId, tenantId, scopeType, scopeId, identityId, active, assignedAt }

/-! ## Soundness and Refusal Theorems -/

theorem AgentProfileRow.get {p : AgentProfileRow} {k : String} {v : Json}
    (hm : (k, v) ∈ p.fields) : p.toJson.getObjVal? k = .ok v :=
  mkObj_get p.fields AgentProfileRow.keys (by simp [AgentProfileRow.fields, AgentProfileRow.keys]) (by decide) hm

theorem IdentityRow.get {i : IdentityRow} {k : String} {v : Json}
    (hm : (k, v) ∈ i.fields) : i.toJson.getObjVal? k = .ok v :=
  mkObj_get i.fields IdentityRow.keys (by simp [IdentityRow.fields, IdentityRow.keys]) (by decide) hm

theorem ScopeAssignmentRow.get {a : ScopeAssignmentRow} {k : String} {v : Json}
    (hm : (k, v) ∈ a.fields) : a.toJson.getObjVal? k = .ok v :=
  mkObj_get a.fields ScopeAssignmentRow.keys (by simp [ScopeAssignmentRow.fields, ScopeAssignmentRow.keys]) (by decide) hm

private theorem reqStr_ne_empty {j : Json} {k s : String} (h : reqStr j k = .ok s) :
    s.isEmpty = false := by
  unfold reqStr at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h
  | some v =>
    rw [hf] at h
    cases v with
    | str x =>
      by_cases he : x.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h; cases hx : x.isEmpty <;> simp_all
    | _ => simp at h

private theorem optStr_ne_empty {j : Json} {k s : String} (h : optStr j k = .ok (some s)) :
    s.isEmpty = false := by
  unfold optStr at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h
  | some v =>
    rw [hf] at h
    cases v with
    | str x =>
      by_cases he : x.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at h
        subst h; cases hx : x.isEmpty <;> simp_all
    | _ => simp at h

private theorem defNonEmptyStr_ne_empty {j : Json} {k dflt s : String}
    (hd : dflt.isEmpty = false) (h : defNonEmptyStr j k dflt = .ok s) :
    s.isEmpty = false := by
  unfold defNonEmptyStr at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h; subst h; exact hd
  | some v =>
    rw [hf] at h
    cases v with
    | str x =>
      by_cases he : x.isEmpty = true
      · simp [he] at h
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
        subst h; cases hx : x.isEmpty <;> simp_all
    | _ => simp at h

private theorem defVersion_pos {j : Json} {k : String} {v : Nat} (h : defVersion j k = .ok v) :
    0 < v := by
  unfold defVersion at h
  cases hf : fieldOf j k with
  | none => simp [hf] at h; subst h; decide
  | some jv =>
    rw [hf] at h
    cases hn : jv.getNat? with
    | error _ => simp [hn] at h
    | ok n =>
      simp only [hn] at h
      split at h
      · cases h; assumption
      · cases h

private theorem decodeAgentEnv_ok (j : Json) (env : List (String × String))
    (h : decodeAgentEnv j = .ok env) :
    ∀ kv ∈ env, (!kv.1.isEmpty && !isSecretKey kv.1) = true := by
  unfold decodeAgentEnv at h
  split at h
  · cases h; simp
  · rename_i o _
    have go : ∀ (xs : List (String × Json)) (acc : List (String × String)),
        xs.mapM decodeAgentEnvEntry = .ok acc →
        ∀ kv ∈ acc, (!kv.1.isEmpty && !isSecretKey kv.1) = true := by
      intro xs
      induction xs with
      | nil =>
        intro acc hm kv hkv
        simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hm
        subst hm; simp at hkv
      | cons hd tl ih =>
        intro acc hm kv hkv
        simp only [List.mapM_cons, Bind.bind, Except.bind] at hm
        cases h1 : decodeAgentEnvEntry hd with
        | error e => rw [h1] at hm; cases hm
        | ok p0 =>
          rw [h1] at hm; dsimp only at hm
          cases h2 : tl.mapM decodeAgentEnvEntry with
          | error e => rw [h2] at hm; cases hm
          | ok ps =>
            rw [h2] at hm
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at hm
            subst hm
            rcases List.mem_cons.mp hkv with rfl | htl
            · unfold decodeAgentEnvEntry at h1
              by_cases he : hd.1.isEmpty = true
              · simp [he] at h1
              · by_cases hs : isSecretKey hd.1 = true
                · simp [he, hs] at h1
                · simp only [he, Bool.false_eq_true, ↓reduceIte, hs] at h1
                  cases h3 : hd.2 with
                  | str v =>
                    rw [h3] at h1; cases h1
                    simp [he, hs]
                  | _ => rw [h3] at h1; cases h1
            · exact ih ps h2 kv htl
    exact go o.toList env h
  · cases h

/-- Soundness: every `AgentProfileRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem AgentProfileRow.ofJson_wellFormed (j : Json) (p : AgentProfileRow)
    (h : AgentProfileRow.ofJson j = .ok p) : p.wellFormed = true := by
  unfold AgentProfileRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hpid : reqStr j "profile_id" with
  | error e => rw [hpid] at h; cases h
  | ok pid =>
    rw [hpid] at h; dsimp only at h
    cases htid : reqStr j "tenant_id" with
    | error e => rw [htid] at h; cases h
    | ok tid =>
      rw [htid] at h; dsimp only at h
      cases hst : reqStr j "scope_type" with
      | error e => rw [hst] at h; cases h
      | ok st =>
        rw [hst] at h; dsimp only at h
        split at h; · cases h
        rename_i hst_ok
        have hst_ok' : validProfileScopeType st = true := by
          cases hv : validProfileScopeType st <;> simp_all
        cases hsid : reqStr j "scope_id" with
        | error e => rw [hsid] at h; cases h
        | ok sid =>
          rw [hsid] at h; dsimp only at h
          cases hpnm : reqStr j "profile_name" with
          | error e => rw [hpnm] at h; cases h
          | ok pnm =>
            rw [hpnm] at h; dsimp only at h
            split at h; · cases h
            rename_i hpnm_ok
            have hpnm_ok' : validSlug pnm = true := by
              cases hv : validSlug pnm <;> simp_all
            cases hdc : reqStr j "default_class" with
            | error e => rw [hdc] at h; cases h
            | ok dc =>
              rw [hdc] at h; dsimp only at h
              split at h; · cases h
              rename_i hdc_ok
              have hdc_ok' : validClass dc = true := by
                cases hv : validClass dc <;> simp_all
              cases hrdl : defNonEmptyStr j "route_default_lvl" "low" with
              | error e => rw [hrdl] at h; cases h
              | ok rdl =>
                rw [hrdl] at h; dsimp only at h
                cases hts : decodeToolSet j with
                | error e => rw [hts] at h; cases h
                | ok ts =>
                  rw [hts] at h; dsimp only at h
                  cases hro : optBool j "read_only" false with
                  | error e => rw [hro] at h; cases h
                  | ok ro =>
                    rw [hro] at h; dsimp only at h
                    cases henv : decodeAgentEnv j with
                    | error e => rw [henv] at h; cases h
                    | ok env =>
                      rw [henv] at h; dsimp only at h
                      cases hotpl : defStr j "orientation_tpl" "" with
                      | error e => rw [hotpl] at h; cases h
                      | ok otpl =>
                        rw [hotpl] at h; dsimp only at h
                        cases hver : defVersion j with
                        | error e => rw [hver] at h; cases h
                        | ok ver =>
                          rw [hver] at h; dsimp only at h
                          cases hua : optStr j "updated_at" with
                          | error e => rw [hua] at h; cases h
                          | ok ua =>
                            rw [hua] at h; cases h
                            have henv_ok : env.all (fun kv => !kv.1.isEmpty && !isSecretKey kv.1) = true :=
                              List.all_eq_true.mpr (decodeAgentEnv_ok j env henv)
                            simp [AgentProfileRow.wellFormed, reqStr_ne_empty hpid, reqStr_ne_empty htid,
                              hst_ok', reqStr_ne_empty hsid, hpnm_ok', hdc_ok',
                              defNonEmptyStr_ne_empty rfl hrdl, henv_ok, defVersion_pos hver]

/-- Soundness: every `IdentityRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem IdentityRow.ofJson_wellFormed (j : Json) (i : IdentityRow)
    (h : IdentityRow.ofJson j = .ok i) : i.wellFormed = true := by
  unfold IdentityRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases hiid : reqStr j "identity_id" with
  | error e => rw [hiid] at h; cases h
  | ok iid =>
    rw [hiid] at h; dsimp only at h
    cases htid : reqStr j "tenant_id" with
    | error e => rw [htid] at h; cases h
    | ok tid =>
      rw [htid] at h; dsimp only at h
      cases hsl : reqStr j "slug" with
      | error e => rw [hsl] at h; cases h
      | ok sl =>
        rw [hsl] at h; dsimp only at h
        split at h; · cases h
        rename_i hsl_ok
        have hsl_ok' : validSlug sl = true := by
          cases hv : validSlug sl <;> simp_all
        cases hdn : reqStr j "display_name" with
        | error e => rw [hdn] at h; cases h
        | ok dn =>
          rw [hdn] at h; dsimp only at h
          cases hkl : reqStr j "kind_label" with
          | error e => rw [hkl] at h; cases h
          | ok kl =>
            rw [hkl] at h; dsimp only at h
            split at h; · cases h
            rename_i hkl_ok
            have hkl_ok' : validKindLabel kl = true := by
              cases hv : validKindLabel kl <;> simp_all
            cases hpid : reqStr j "profile_id" with
            | error e => rw [hpid] at h; cases h
            | ok pid =>
              rw [hpid] at h; dsimp only at h
              cases hot : defStr j "orientation_text" "" with
              | error e => rw [hot] at h; cases h
              | ok ot =>
                rw [hot] at h; dsimp only at h
                cases hib : optStr j "identity_bank" with
                | error e => rw [hib] at h; cases h
                | ok ib =>
                  rw [hib] at h; dsimp only at h
                  cases hcbp : defNonEmptyStr j "class_bank_prefix" "lung-class-" with
                  | error e => rw [hcbp] at h; cases h
                  | ok cbp =>
                    rw [hcbp] at h; dsimp only at h
                    cases hdbp : defNonEmptyStr j "domain_bank_prefix" "lung-domain-" with
                    | error e => rw [hdbp] at h; cases h
                    | ok dbp =>
                      rw [hdbp] at h; dsimp only at h
                      cases hzdr : optBool j "memory_zdr" true with
                      | error e => rw [hzdr] at h; cases h
                      | ok zdr =>
                        rw [hzdr] at h; dsimp only at h
                        cases hcb : decodeChannelBindings j with
                        | error e => rw [hcb] at h; cases h
                        | ok cb =>
                          rw [hcb] at h; dsimp only at h
                          cases hac : optBool j "active" true with
                          | error e => rw [hac] at h; cases h
                          | ok ac =>
                            rw [hac] at h; dsimp only at h
                            cases hver : defVersion j with
                            | error e => rw [hver] at h; cases h
                            | ok ver =>
                              rw [hver] at h; dsimp only at h
                              cases hua : optStr j "updated_at" with
                              | error e => rw [hua] at h; cases h
                              | ok ua =>
                                rw [hua] at h; cases h
                                cases ib with
                                | none =>
                                  simp [IdentityRow.wellFormed, reqStr_ne_empty hiid, reqStr_ne_empty htid,
                                    hsl_ok', reqStr_ne_empty hdn, hkl_ok', reqStr_ne_empty hpid,
                                    defNonEmptyStr_ne_empty rfl hcbp,
                                    defNonEmptyStr_ne_empty rfl hdbp, defVersion_pos hver]
                                | some b =>
                                  simp [IdentityRow.wellFormed, reqStr_ne_empty hiid, reqStr_ne_empty htid,
                                    hsl_ok', reqStr_ne_empty hdn, hkl_ok', reqStr_ne_empty hpid,
                                    optStr_ne_empty hib, defNonEmptyStr_ne_empty rfl hcbp,
                                    defNonEmptyStr_ne_empty rfl hdbp, defVersion_pos hver]

/-- Soundness: every `ScopeAssignmentRow` decoded by `ofJson` satisfies `wellFormed = true`. -/
theorem ScopeAssignmentRow.ofJson_wellFormed (j : Json) (a : ScopeAssignmentRow)
    (h : ScopeAssignmentRow.ofJson j = .ok a) : a.wellFormed = true := by
  unfold ScopeAssignmentRow.ofJson at h
  simp only [Bind.bind, Except.bind] at h
  cases haid : reqStr j "assignment_id" with
  | error e => rw [haid] at h; cases h
  | ok aid =>
    rw [haid] at h; dsimp only at h
    cases htid : reqStr j "tenant_id" with
    | error e => rw [htid] at h; cases h
    | ok tid =>
      rw [htid] at h; dsimp only at h
      cases hst : reqStr j "scope_type" with
      | error e => rw [hst] at h; cases h
      | ok st =>
        rw [hst] at h; dsimp only at h
        split at h; · cases h
        rename_i hst_ok
        have hst_ok' : validAssignmentScopeType st = true := by
          cases hv : validAssignmentScopeType st <;> simp_all
        cases hsid : reqStr j "scope_id" with
        | error e => rw [hsid] at h; cases h
        | ok sid =>
          rw [hsid] at h; dsimp only at h
          cases hiid : reqStr j "identity_id" with
          | error e => rw [hiid] at h; cases h
          | ok iid =>
            rw [hiid] at h; dsimp only at h
            cases hac : optBool j "active" true with
            | error e => rw [hac] at h; cases h
            | ok ac =>
              rw [hac] at h; dsimp only at h
              cases haa : optStr j "assigned_at" with
              | error e => rw [haa] at h; cases h
              | ok aa =>
                rw [haa] at h; cases h
                simp [ScopeAssignmentRow.wellFormed, reqStr_ne_empty haid, reqStr_ne_empty htid,
                  hst_ok', reqStr_ne_empty hsid, reqStr_ne_empty hiid]

/-- Fail-closed: any `agent_env` entry whose key is a secret key (`secret`, `api_key`, `password`, `token`, `private_key`, case-insensitive) is refused. -/
theorem decodeAgentEnvEntry_secret_refused (k : String) (v : Json)
    (hne : k.isEmpty = false) (hsec : isSecretKey k = true) :
    decodeAgentEnvEntry (k, v) = .error (.rawSecretForbidden s!"agent_env.{k}") := by
  simp [decodeAgentEnvEntry, hne, hsec]

/-- Fail-closed: missing `slug` on `IdentityRow.ofJson` returns `.error (.missing "slug")`. -/
theorem IdentityRow.ofJson_missing_slug (j : Json) (iid tid : String)
    (hiid : reqStr j "identity_id" = .ok iid)
    (htid : reqStr j "tenant_id" = .ok tid)
    (hslug : fieldOf j "slug" = none) :
    IdentityRow.ofJson j = .error (.missing "slug") := by
  unfold IdentityRow.ofJson
  simp only [Bind.bind, Except.bind, hiid, htid]
  simp [reqStr, hslug]

/-! ## DB-to-Registry Projection & SQL Queries -/

def identityRowBefore (a b : IdentityRow) : Bool :=
  decide (a.slug ≤ b.slug)

theorem identityRowBefore_totalPre : TotalPre identityRowBefore where
  trans _ _ _ hab hbc := by
    simp only [identityRowBefore, decide_eq_true_eq] at *
    exact Std.le_trans hab hbc
  total a b := by
    simp only [Bool.or_eq_true, identityRowBefore, decide_eq_true_eq]
    exact Std.le_total (a := a.slug) (b := b.slug)

/-- Project active `IdentityRow`s and `AgentProfileRow`s into `LungSpec.Identity.Registry`.
Fails closed if any active identity references an unknown `profile_id` or produces duplicate/invalid registry ids. -/
def toRegistry (profiles : List AgentProfileRow) (identities : List IdentityRow) :
    Except Refusal LungSpec.Identity.Registry := do
  let activeIds := sortBy identityRowBefore (identities.filter (·.active))
  let entries ← activeIds.mapM fun row =>
    match profiles.find? (fun p => p.profileId == row.profileId) with
    | none => .error (.unknownProfile row.slug row.profileId)
    | some prof =>
      let banks := match row.identityBank with | some b => [b] | none => []
      let orientation := if row.orientationText.isEmpty then none else some row.orientationText
      .ok ({ id := row.slug, profile := prof.profileName, banks, orientation } : LungSpec.Identity.Identity)
  match LungSpec.Identity.Registry.make entries with
  | .error r => .error (.identityError r)
  | .ok reg => .ok reg

/-- Decode JSON lines from `lung.agent_profiles` and `lung.identities` into `LungSpec.Identity.Registry`. -/
def decodeDbRegistry (profileLines identityLines : List String) : Except String LungSpec.Identity.Registry := do
  let profiles ← profileLines.mapM fun l =>
    Json.parse l >>= fun j => (AgentProfileRow.ofJson j).mapError refusalMessage
  let identities ← identityLines.mapM fun l =>
    Json.parse l >>= fun j => (IdentityRow.ofJson j).mapError refusalMessage
  (toRegistry profiles identities).mapError refusalMessage

/-- Decode JSON lines from `lung.scope_assignments`. -/
def decodeDbScopeAssignments (lines : List String) : Except String (List ScopeAssignmentRow) :=
  lines.mapM fun l => Json.parse l >>= fun j => (ScopeAssignmentRow.ofJson j).mapError refusalMessage

/-- SQL query selecting `lung.agent_profiles` as JSON lines, optionally filtered by `tenant_id`. -/
def selectAgentProfilesSql (tenantIdOpt : Option String := none) : String :=
  let whereClause := match tenantIdOpt with
    | some tid => s!" where tenant_id = {sqlQuote tid}::uuid"
    | none => ""
  "select json_build_object(" ++
    "'profile_id', profile_id::text, " ++
    "'tenant_id', tenant_id::text, " ++
    "'scope_type', scope_type, " ++
    "'scope_id', scope_id::text, " ++
    "'profile_name', profile_name, " ++
    "'default_class', default_class, " ++
    "'route_default_lvl', route_default_lvl, " ++
    "'tool_set', coalesce(to_json(tool_set), '[]'::json), " ++
    "'read_only', read_only, " ++
    "'agent_env', agent_env, " ++
    "'orientation_tpl', orientation_tpl, " ++
    "'version', version, " ++
    "'updated_at', to_char(updated_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"')" ++
  s!") from lung.agent_profiles{whereClause} order by profile_name asc, profile_id asc"

/-- SQL query selecting active `lung.identities` as JSON lines, optionally filtered by `tenant_id`. -/
def selectIdentitiesSql (tenantIdOpt : Option String := none) : String :=
  let whereClause := match tenantIdOpt with
    | some tid => s!" where active and tenant_id = {sqlQuote tid}::uuid"
    | none => " where active"
  "select json_build_object(" ++
    "'identity_id', identity_id::text, " ++
    "'tenant_id', tenant_id::text, " ++
    "'slug', slug, " ++
    "'display_name', display_name, " ++
    "'kind_label', kind_label, " ++
    "'profile_id', profile_id::text, " ++
    "'orientation_text', orientation_text, " ++
    "'identity_bank', identity_bank, " ++
    "'class_bank_prefix', class_bank_prefix, " ++
    "'domain_bank_prefix', domain_bank_prefix, " ++
    "'memory_zdr', memory_zdr, " ++
    "'channel_bindings', channel_bindings, " ++
    "'active', active, " ++
    "'version', version, " ++
    "'updated_at', to_char(updated_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"')" ++
  s!") from lung.identities{whereClause} order by slug asc"

/-- SQL query selecting active `lung.scope_assignments` as JSON lines, optionally filtered by `tenant_id`. -/
def selectScopeAssignmentsSql (tenantIdOpt : Option String := none) : String :=
  let whereClause := match tenantIdOpt with
    | some tid => s!" where active and tenant_id = {sqlQuote tid}::uuid"
    | none => " where active"
  "select json_build_object(" ++
    "'assignment_id', assignment_id::text, " ++
    "'tenant_id', tenant_id::text, " ++
    "'scope_type', scope_type, " ++
    "'scope_id', scope_id::text, " ++
    "'identity_id', identity_id::text, " ++
    "'active', active, " ++
    "'assigned_at', to_char(assigned_at at time zone 'UTC', 'YYYY-MM-DD\"T\"HH24:MI:SS\"Z\"')" ++
  s!") from lung.scope_assignments{whereClause} order by scope_type asc, scope_id asc, identity_id asc"

/-! ## `mesh.json` Importer (`LungSpec.Identity` -> Postgres SQL) -/

private def sqlOptText : Option String → String
  | none => "null"
  | some s => sqlQuote s

/-- Validate a `mesh.json` `Registry` for DB import: every `id` and `profile` must be a valid DB slug. -/
def validateMeshForImport (tenantId scopeType scopeId : String) (reg : LungSpec.Identity.Registry) :
    Except Refusal Unit := do
  if tenantId.isEmpty then .error (.empty "tenant_id")
  if !validProfileScopeType scopeType then .error (.invalidScopeType scopeType)
  if scopeId.isEmpty then .error (.empty "scope_id")
  for entry in reg.identities do
    if !validSlug entry.id then .error (.invalidSlug "slug" entry.id)
    if !validSlug entry.profile then .error (.invalidSlug "profile_name" entry.profile)

/-- Decode a `mesh.json` string into a validated `LungSpec.Identity.Registry`. -/
def decodeMeshImport (tenantId scopeType scopeId rawJson : String) :
    Except String LungSpec.Identity.Registry := do
  let j ← Json.parse rawJson
  let reg ← (LungSpec.Identity.decode j).mapError fun r => refusalMessage (.identityError r)
  (validateMeshForImport tenantId scopeType scopeId reg).mapError refusalMessage
  .ok reg

/-- Generate transactional, idempotent SQL (`begin; ... commit;`) upserting `mesh.json` identities
and their referenced `lung.agent_profiles` using deterministic UUIDv5-shaped keys. -/
def importMeshSql (tenantId scopeType scopeId : String) (reg : LungSpec.Identity.Registry)
    (defaultClass : String := "default") (kindLabel : String := "being") : String :=
  let stmts := reg.identities.flatMap fun entry =>
    let pid := deterministicUuid s!"agent_profile:{tenantId}:{scopeType}:{scopeId}:{entry.profile}"
    let iid := deterministicUuid s!"identity:{tenantId}:{entry.id}"
    let bankOpt := entry.banks.head?
    let orient := entry.orientation.getD ""
    let profStmt :=
      s!"insert into lung.agent_profiles (profile_id, tenant_id, scope_type, scope_id, profile_name, default_class) " ++
      s!"values ({sqlQuote pid}::uuid, {sqlQuote tenantId}::uuid, {sqlQuote scopeType}, {sqlQuote scopeId}::uuid, {sqlQuote entry.profile}, {sqlQuote defaultClass}) " ++
      "on conflict (scope_type, scope_id, profile_name) do nothing;"
    let idStmt :=
      s!"insert into lung.identities (identity_id, tenant_id, slug, display_name, kind_label, profile_id, orientation_text, identity_bank, active) " ++
      s!"values ({sqlQuote iid}::uuid, {sqlQuote tenantId}::uuid, {sqlQuote entry.id}, {sqlQuote entry.id}, {sqlQuote kindLabel}, " ++
      s!"(select profile_id from lung.agent_profiles where scope_type = {sqlQuote scopeType} and scope_id = {sqlQuote scopeId}::uuid and profile_name = {sqlQuote entry.profile}), " ++
      s!"{sqlQuote orient}, {sqlOptText bankOpt}, true) " ++
      "on conflict (tenant_id, slug) do update set profile_id = excluded.profile_id, orientation_text = excluded.orientation_text, " ++
      "identity_bank = excluded.identity_bank, active = true, updated_at = now();"
    [profStmt, idStmt]
  "\n".intercalate (["begin;"] ++ stmts ++ ["commit;"])

/-- Importing an empty `Registry` emits an empty transaction and touches no rows. -/
theorem importMeshSql_empty (tid st sid dc kl : String) :
    importMeshSql tid st sid ⟨[]⟩ dc kl = "begin;\ncommit;" := rfl

/-! ## Non-vacuity Witnesses -/

def sampleProfileRow : AgentProfileRow :=
  { profileId := "00000000-0000-7000-8000-000000000010"
  , tenantId := "00000000-0000-7000-8000-000000000001"
  , scopeType := "tenant"
  , scopeId := "00000000-0000-7000-8000-000000000001"
  , profileName := "coder"
  , defaultClass := "fast"
  , routeDefaultLvl := "low"
  , toolSet := ["read", "edit"]
  , readOnly := false
  , agentEnv := [("LUNG_MODE", "worker")]
  , orientationTpl := "Be concise."
  , version := 1
  , updatedAt := some "2026-11-26T00:00:00Z" }

def sampleIdentityRow : IdentityRow :=
  { identityId := "00000000-0000-7000-8000-000000000020"
  , tenantId := "00000000-0000-7000-8000-000000000001"
  , slug := "forge"
  , displayName := "Forge"
  , kindLabel := "being"
  , profileId := "00000000-0000-7000-8000-000000000010"
  , orientationText := "AGENTS.md"
  , identityBank := some "forge-v2"
  , classBankPrefix := "lung-class-"
  , domainBankPrefix := "lung-domain-"
  , memoryZdr := true
  , channelBindings := [("web_principal_id", "p-1")]
  , active := true
  , version := 1
  , updatedAt := some "2026-11-26T00:00:00Z" }

def sampleScopeAssignmentRow : ScopeAssignmentRow :=
  { assignmentId := "00000000-0000-7000-8000-000000000030"
  , tenantId := "00000000-0000-7000-8000-000000000001"
  , scopeType := "project"
  , scopeId := "00000000-0000-7000-8000-000000000002"
  , identityId := "00000000-0000-7000-8000-000000000020"
  , active := true
  , assignedAt := some "2026-11-26T00:00:00Z" }

example : sampleProfileRow.wellFormed = true := by decide
example : sampleIdentityRow.wellFormed = true := by decide
example : sampleScopeAssignmentRow.wellFormed = true := by decide

-- Canonical JSON round-trip witnesses:
example : AgentProfileRow.ofJson sampleProfileRow.toJson = .ok sampleProfileRow := by decide
example : IdentityRow.ofJson sampleIdentityRow.toJson = .ok sampleIdentityRow := by decide
example : ScopeAssignmentRow.ofJson sampleScopeAssignmentRow.toJson = .ok sampleScopeAssignmentRow := by decide

-- Fail-closed witnesses:
example : AgentProfileRow.ofJson (Json.mkObj [
    ("profile_id", Json.str "p1"),
    ("tenant_id", Json.str "t1"),
    ("scope_type", Json.str "tenant"),
    ("scope_id", Json.str "t1"),
    ("profile_name", Json.str "coder"),
    ("default_class", Json.str "fast"),
    ("agent_env", Json.mkObj [("API_KEY", Json.str "raw")])]) =
    .error (.rawSecretForbidden "agent_env.API_KEY") := by decide

example : IdentityRow.ofJson (Json.mkObj [
    ("identity_id", Json.str "i1"),
    ("tenant_id", Json.str "t1")]) =
    .error (.missing "slug") := by decide

-- DB-to-Registry projection witness:
example : toRegistry [sampleProfileRow] [sampleIdentityRow] =
    .ok ⟨[⟨"forge", "coder", ["forge-v2"], some "AGENTS.md"⟩]⟩ := by
  simp [toRegistry, sampleProfileRow, sampleIdentityRow, sortBy,
    LungSpec.Identity.Registry.make, LungSpec.Identity.dupId]
  decide +kernel

-- mesh.json validation + import SQL witness:
example : validateMeshForImport "00000000-0000-7000-8000-000000000001" "tenant" "00000000-0000-7000-8000-000000000001"
    ⟨[⟨"forge", "coder", ["forge-v2"], some "AGENTS.md"⟩]⟩ = .ok () := by decide

end LungSpec.IdentityDb
