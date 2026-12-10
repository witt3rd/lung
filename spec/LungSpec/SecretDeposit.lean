import LeanJson.Compat
import LungSpec.Authz
/-! # LungSpec.SecretDeposit: Write-Only Secret Deposit & Non-Leakage (I-21, **unwired**)

Pure specification of write-only secret deposit (`pool/migrations/0022_secret_deposit_and_scoped_files.json`,
`public.lung_gateway_deposit_secret`):
1. **Owner/admin-only admission**: `canDeposit` requires an `.active` principal holding `.owner` or `.admin`
   (i.e. `Role.admin.rank ≤ role.rank`) in `authState` for the target scope/tenant; `.viewer`, `.operator`,
   and non-`.active` principals are always refused (`forbidden`).
2. **Sanitized secret name**: `sanitizeName` trims leading/trailing ASCII whitespace, lowercases ASCII letters,
   and replaces runs of characters outside `[a-z0-9_.-]` with a single `'_'`. Empty sanitized names are
   refused (`badRequest`).
3. **Non-empty value check**: empty `secretValue` is refused (`badRequest`).
4. **Non-leakage theorems**:
   - `deposit_ref_independent_of_value`: the returned `DepositRef` (`secretRef`, `secretName`, `storedWriteOnly`)
     is identical for any two non-empty `secretValue`s.
   - `deposit_ask_note_independent_of_value`: the `AskNote` (`askId`, `noteText`) recorded when an ask is
     linked is independent of `secretValue`.
   - `deposit_audit_independent_of_value`: the `AuditRecord` (`actionKind`, `decision`, `reason`) is
     independent of `secretValue`.
   - `deposit_outputs_independent_of_value`: combined non-leakage across `(ref, askNote, audit)` for any two
     non-empty `secretValue`s (only the opaque `VaultWrite` payload carries `secretValue`).

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Uses `LeanJson.Compat` only (never `Lean.Data.Json`).
Generic: names no host, project, person, network address, or forge.
Every conditional theorem has a concrete non-vacuity `example` witness beside it.
-/

namespace LungSpec.SecretDeposit

open LeanJson.Compat
open LungSpec.Authz

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Sanitization -/

/-- ASCII whitespace characters trimmed from secret names and ask IDs. -/
def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Trim leading and trailing ASCII whitespace using total `List Char` operations. -/
def trimAscii (s : String) : String :=
  let rec dropLeading : List Char → List Char
    | [] => []
    | c :: cs => if isAsciiSpace c then dropLeading cs else c :: cs
  String.ofList (dropLeading (dropLeading s.toList).reverse).reverse

/-- Lowercase a single ASCII uppercase character. -/
def toAsciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Allowed characters in a sanitized secret name (`[a-z0-9_.-]`). -/
def isAllowedNameChar (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') || c == '_' || c == '.' || c == '-'

/-- Collapse runs of disallowed characters into a single `'_'`. -/
def collapseDisallowedGo : Bool → List Char → List Char
  | _, [] => []
  | prevUnderscore, c :: rest =>
    let lc := toAsciiLowerChar c
    if isAllowedNameChar lc then
      lc :: collapseDisallowedGo false rest
    else if prevUnderscore then
      collapseDisallowedGo true rest
    else
      '_' :: collapseDisallowedGo true rest

/-- Sanitize a secret name: trim whitespace, lowercase ASCII, and collapse disallowed runs to `'_'`. -/
def sanitizeName (raw : String) : String :=
  String.ofList (collapseDisallowedGo false (trimAscii raw).toList)

/-! ## Core Request / Output / Error Types -/

/-- Input to write-only secret deposit. -/
structure DepositRequest where
  actor : Principal
  targetScope : String
  rawName : String
  secretValue : String
  askId : Option String := none
  description : String := ""
  deriving DecidableEq, Repr

/-- Typed refusal reasons for secret deposit. -/
inductive DepositError where
  | forbidden
  | badRequest (detail : String)
  deriving DecidableEq, Repr

/-- Non-secret reference returned to the caller (never contains `secretValue`). -/
structure DepositRef where
  ok : Bool
  secretRef : String
  secretName : String
  storedWriteOnly : Bool
  deriving DecidableEq, Repr

/-- Non-secret note recorded on an optional linked ask (never contains `secretValue`). -/
structure AskNote where
  askId : String
  noteText : String
  deriving DecidableEq, Repr

/-- Non-secret audit record written to `lung.auth_audit` (never contains `secretValue`). -/
structure AuditRecord where
  tenantId : String
  actorId : String
  targetId : String
  actionKind : String
  decision : String
  reason : String
  deriving DecidableEq, Repr

/-- Write-only payload sent exclusively to the encrypted Vault sink. -/
structure VaultWrite where
  secretName : String
  secretValue : String
  description : String
  deriving DecidableEq, Repr

/-- Complete result of an admitted secret deposit:
    - `vaultWrite`: encrypted sink payload (sole field carrying `secretValue`),
    - `ref`: caller-facing non-secret reference,
    - `askNote`: optional non-secret ask annotation,
    - `audit`: non-secret audit record. -/
structure DepositResult where
  vaultWrite : VaultWrite
  ref : DepositRef
  askNote : Option AskNote
  audit : AuditRecord
  deriving DecidableEq, Repr

/-! ## JSON Codecs (`LeanJson.Compat`) -/

instance : ToJson DepositRef where
  toJson r := Json.mkObj
    [ ("ok", toJson r.ok)
    , ("secret_ref", toJson r.secretRef)
    , ("secret_name", toJson r.secretName)
    , ("stored_write_only", toJson r.storedWriteOnly) ]

instance : FromJson DepositRef where
  fromJson? j := do
    let ok ← j.getObjValAs? Bool "ok"
    let secretRef ← j.getObjValAs? String "secret_ref"
    let secretName ← j.getObjValAs? String "secret_name"
    let storedWriteOnly ← j.getObjValAs? Bool "stored_write_only"
    pure { ok, secretRef, secretName, storedWriteOnly }

instance : ToJson AuditRecord where
  toJson a := Json.mkObj
    [ ("tenant_id", toJson a.tenantId)
    , ("actor_id", toJson a.actorId)
    , ("target_id", toJson a.targetId)
    , ("action_kind", toJson a.actionKind)
    , ("decision", toJson a.decision)
    , ("reason", toJson a.reason) ]

instance : FromJson AuditRecord where
  fromJson? j := do
    let tenantId ← j.getObjValAs? String "tenant_id"
    let actorId ← j.getObjValAs? String "actor_id"
    let targetId ← j.getObjValAs? String "target_id"
    let actionKind ← j.getObjValAs? String "action_kind"
    let decision ← j.getObjValAs? String "decision"
    let reason ← j.getObjValAs? String "reason"
    pure { tenantId, actorId, targetId, actionKind, decision, reason }

/-! ## Admission & Pure Deposit Transition -/

/-- Whether `actor` is admitted to deposit secrets on `targetScope`:
    `actor` must be `.active` and hold effective role `.admin` or `.owner` on `targetScope`
    (equivalently `authorize state actor targetScope .configure = true`). -/
def canDeposit (state : AuthState) (actor : Principal) (targetScope : String) : Bool :=
  authorize state actor targetScope .configure

/-- Normalize an optional `askId`: `none` if absent or whitespace-only. -/
def normalizeAskId : Option String → Option String
  | none => none
  | some s =>
    let t := trimAscii s
    if t.isEmpty then none else some t

/-- Pure write-only secret deposit transition. -/
def deposit (state : AuthState) (req : DepositRequest) : Except DepositError DepositResult :=
  if !canDeposit state req.actor req.targetScope then
    .error .forbidden
  else
    let cleanName := sanitizeName req.rawName
    if cleanName.isEmpty then
      .error (.badRequest "secret name must not be empty")
    else if req.secretValue.isEmpty then
      .error (.badRequest "secret value must not be empty")
    else
      let normAsk := normalizeAskId req.askId
      let desc :=
        let d := trimAscii req.description
        if d.isEmpty then "Deposited via gateway" else req.description
      let ref : DepositRef :=
        { ok := true
        , secretRef := "vault:" ++ cleanName
        , secretName := cleanName
        , storedWriteOnly := true }
      let askNote : Option AskNote :=
        normAsk.map fun aid =>
          { askId := aid
          , noteText := "Write-only secret deposited: vault:" ++ cleanName }
      let audit : AuditRecord :=
        { tenantId := req.actor.tenantId
        , actorId := req.actor.id
        , targetId := req.actor.id
        , actionKind := "deposit_secret:" ++ cleanName
        , decision := "grant"
        , reason := match normAsk with
            | some aid => "Write-only secret deposited for ask " ++ aid
            | none     => "Write-only secret deposited" }
      let vaultWrite : VaultWrite :=
        { secretName := cleanName
        , secretValue := req.secretValue
        , description := desc }
      .ok { vaultWrite, ref, askNote, audit }

/-! ## Theorems & Non-Vacuity Witnesses -/

/-- **Non-active principal always refused**: any principal with `status ≠ .active` is denied by `deposit`. -/
theorem deposit_nonactive_forbidden (state : AuthState) (req : DepositRequest)
    (hstatus : req.actor.status ≠ .active) :
    deposit state req = .error .forbidden := by
  have hcan : canDeposit state req.actor req.targetScope = false := by
    simp [canDeposit, authorize, hstatus]
  simp [deposit, hcan]

/-- **Viewer/operator always refused**: if `actor` has no `.admin`/`.owner` membership on `targetScope`
    or an ancestor scope in `state.edges`, `deposit` fails closed with `.forbidden`. -/
theorem deposit_unprivileged_forbidden (state : AuthState) (req : DepositRequest)
    (hno : ∀ m ∈ state.memberships,
      m.principalId = req.actor.id →
      m.tenantId = req.actor.tenantId →
      reaches state.edges m.scopeId req.targetScope = true →
      m.role.rank < Role.admin.rank) :
    deposit state req = .error .forbidden := by
  have hcan : canDeposit state req.actor req.targetScope = false := by
    unfold canDeposit authorize
    split
    · rfl
    · simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
      intro m hm hids hle
      have hlt := hno m hm hids.1.1 hids.1.2 hids.2
      simp only [Role.le, ActionKind.requiredRole] at hle
      have hle' : Role.admin.rank ≤ m.role.rank := of_decide_eq_true hle
      omega
  simp [deposit, hcan]

/-- **Empty sanitized name refused**: when admitted, an empty `sanitizeName req.rawName` fails with `.badRequest`. -/
theorem deposit_empty_name_badRequest (state : AuthState) (req : DepositRequest)
    (hadm : canDeposit state req.actor req.targetScope = true)
    (hempty : sanitizeName req.rawName = "") :
    deposit state req = .error (.badRequest "secret name must not be empty") := by
  simp [deposit, hadm, hempty]

/-- **Empty secret value refused**: when admitted with a valid name, an empty `secretValue` fails with `.badRequest`. -/
theorem deposit_empty_value_badRequest (state : AuthState) (req : DepositRequest)
    (hadm : canDeposit state req.actor req.targetScope = true)
    (hname : sanitizeName req.rawName ≠ "")
    (hval : req.secretValue = "") :
    deposit state req = .error (.badRequest "secret value must not be empty") := by
  have hne : (sanitizeName req.rawName).isEmpty = false := by
    cases h : (sanitizeName req.rawName).isEmpty with
    | false => rfl
    | true => exact absurd (String.isEmpty_iff.mp h) hname
  simp [deposit, hadm, hne, hval]

/-- **Sanitized name character safety**: every character in `sanitizeName raw` satisfies `isAllowedNameChar`. -/
theorem collapseDisallowedGo_all_allowed (prev : Bool) (cs : List Char) :
    ∀ c ∈ collapseDisallowedGo prev cs, isAllowedNameChar c = true := by
  induction cs generalizing prev with
  | nil =>
    intro c hc
    simp [collapseDisallowedGo] at hc
  | cons x xs ih =>
    intro c hc
    simp only [collapseDisallowedGo] at hc
    by_cases hallow : isAllowedNameChar (toAsciiLowerChar x) = true
    · simp only [hallow, ↓reduceIte, List.mem_cons] at hc
      rcases hc with rfl | hc'
      · exact hallow
      · exact ih false c hc'
    · have hfalse : isAllowedNameChar (toAsciiLowerChar x) = false :=
        Bool.eq_false_iff.mpr hallow
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hc
      cases prev
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hc
        rcases hc with rfl | hc'
        · decide
        · exact ih true c hc'
      · simp only [↓reduceIte] at hc
        exact ih true c hc

theorem sanitizeName_all_allowed (raw : String) :
    ∀ c ∈ (sanitizeName raw).toList, isAllowedNameChar c = true := by
  intro c hc
  unfold sanitizeName at hc
  rw [String.toList_ofList] at hc
  exact collapseDisallowedGo_all_allowed false (trimAscii raw).toList c hc

/-- **Admission equivalence**: `deposit` succeeds iff `canDeposit` holds, `sanitizeName req.rawName ≠ ""`,
    and `req.secretValue ≠ ""`. -/
theorem deposit_ok_iff (state : AuthState) (req : DepositRequest) :
    (∃ res, deposit state req = .ok res) ↔
      canDeposit state req.actor req.targetScope = true ∧
      sanitizeName req.rawName ≠ "" ∧
      req.secretValue ≠ "" := by
  unfold deposit
  by_cases hadm : canDeposit state req.actor req.targetScope = true
  · simp only [hadm, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hname : sanitizeName req.rawName = ""
    · simp [hname]
    · have hne : (sanitizeName req.rawName).isEmpty = false := by
        cases h : (sanitizeName req.rawName).isEmpty with
        | false => rfl
        | true => exact absurd (String.isEmpty_iff.mp h) hname
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hval : req.secretValue = ""
      · simp [hval]
      · have hve : req.secretValue.isEmpty = false := by
          cases h : req.secretValue.isEmpty with
          | false => rfl
          | true => exact absurd (String.isEmpty_iff.mp h) hval
        simp [hve, hname, hval]
  · have hfalse : canDeposit state req.actor req.targetScope = false :=
      Bool.eq_false_iff.mpr hadm
    simp [hfalse]

/-- Helper decomposing an admitted `deposit` result into its deterministic components. -/
private theorem deposit_ok_eq (state : AuthState) (req : DepositRequest) (res : DepositResult)
    (h : deposit state req = .ok res) :
    res.ref =
      { ok := true
      , secretRef := "vault:" ++ sanitizeName req.rawName
      , secretName := sanitizeName req.rawName
      , storedWriteOnly := true } ∧
    res.askNote =
      (normalizeAskId req.askId).map (fun aid =>
        { askId := aid
        , noteText := "Write-only secret deposited: vault:" ++ sanitizeName req.rawName }) ∧
    res.audit =
      { tenantId := req.actor.tenantId
      , actorId := req.actor.id
      , targetId := req.actor.id
      , actionKind := "deposit_secret:" ++ sanitizeName req.rawName
      , decision := "grant"
      , reason := match normalizeAskId req.askId with
          | some aid => "Write-only secret deposited for ask " ++ aid
          | none     => "Write-only secret deposited" } := by
  unfold deposit at h
  cases hcan : canDeposit state req.actor req.targetScope with
  | false =>
    simp only [hcan, Bool.not_false, ↓reduceIte] at h
    cases h
  | true =>
    cases hname : (sanitizeName req.rawName).isEmpty with
    | true =>
      simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hname] at h
      cases h
    | false =>
      cases hval : req.secretValue.isEmpty with
      | true =>
        simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hname, Bool.false_eq_true, hval] at h
        cases h
      | false =>
        simp only [hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hname, Bool.false_eq_true, hval] at h
        have heq := Except.ok.inj h
        subst heq
        exact ⟨rfl, rfl, rfl⟩

/-- **Non-leakage (Response Ref)**: for any two non-empty `secretValue`s `v1`, `v2`, the returned
    `DepositRef` is identical. -/
theorem deposit_ref_independent_of_value
    (state : AuthState) (req : DepositRequest) (v1 v2 : String)
    (_hv1 : v1 ≠ "") (_hv2 : v2 ≠ "")
    (r1 r2 : DepositResult)
    (h1 : deposit state { req with secretValue := v1 } = .ok r1)
    (h2 : deposit state { req with secretValue := v2 } = .ok r2) :
    r1.ref = r2.ref := by
  have ⟨href1, _, _⟩ := deposit_ok_eq state { req with secretValue := v1 } r1 h1
  have ⟨href2, _, _⟩ := deposit_ok_eq state { req with secretValue := v2 } r2 h2
  rw [href1, href2]

/-- **Non-leakage (Ask Note)**: for any two non-empty `secretValue`s `v1`, `v2`, the recorded
    `Option AskNote` is identical. -/
theorem deposit_ask_note_independent_of_value
    (state : AuthState) (req : DepositRequest) (v1 v2 : String)
    (_hv1 : v1 ≠ "") (_hv2 : v2 ≠ "")
    (r1 r2 : DepositResult)
    (h1 : deposit state { req with secretValue := v1 } = .ok r1)
    (h2 : deposit state { req with secretValue := v2 } = .ok r2) :
    r1.askNote = r2.askNote := by
  have ⟨_, hnote1, _⟩ := deposit_ok_eq state { req with secretValue := v1 } r1 h1
  have ⟨_, hnote2, _⟩ := deposit_ok_eq state { req with secretValue := v2 } r2 h2
  rw [hnote1, hnote2]

/-- **Non-leakage (Audit Record)**: for any two non-empty `secretValue`s `v1`, `v2`, the recorded
    `AuditRecord` is identical. -/
theorem deposit_audit_independent_of_value
    (state : AuthState) (req : DepositRequest) (v1 v2 : String)
    (_hv1 : v1 ≠ "") (_hv2 : v2 ≠ "")
    (r1 r2 : DepositResult)
    (h1 : deposit state { req with secretValue := v1 } = .ok r1)
    (h2 : deposit state { req with secretValue := v2 } = .ok r2) :
    r1.audit = r2.audit := by
  have ⟨_, _, haud1⟩ := deposit_ok_eq state { req with secretValue := v1 } r1 h1
  have ⟨_, _, haud2⟩ := deposit_ok_eq state { req with secretValue := v2 } r2 h2
  rw [haud1, haud2]

/-- **Combined non-leakage**: response `ref`, `askNote`, and `audit` are all independent of `secretValue`;
    only `vaultWrite.secretValue` carries the plaintext. -/
theorem deposit_outputs_independent_of_value
    (state : AuthState) (req : DepositRequest) (v1 v2 : String)
    (hv1 : v1 ≠ "") (hv2 : v2 ≠ "")
    (r1 r2 : DepositResult)
    (h1 : deposit state { req with secretValue := v1 } = .ok r1)
    (h2 : deposit state { req with secretValue := v2 } = .ok r2) :
    r1.ref = r2.ref ∧ r1.askNote = r2.askNote ∧ r1.audit = r2.audit :=
  ⟨ deposit_ref_independent_of_value state req v1 v2 hv1 hv2 r1 r2 h1 h2
  , deposit_ask_note_independent_of_value state req v1 v2 hv1 hv2 r1 r2 h1 h2
  , deposit_audit_independent_of_value state req v1 v2 hv1 hv2 r1 r2 h1 h2 ⟩

/-- `DepositRef` JSON round-trip. -/
theorem DepositRef.roundTrip (r : DepositRef) :
    fromJson? (toJson r) = Except.ok r := by
  cases r with
  | mk ok secretRef secretName storedWriteOnly =>
    simp +decide [toJson, fromJson?, Json.getObjValAs?, Json.getObjValD, Json.getObjVal?,
      Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup,
      Json.getBool?, Json.getStr?, pure, Except.pure, bind, Except.bind,
      Except.toOption, Option.getD]

/-- `AuditRecord` JSON round-trip. -/
theorem AuditRecord.roundTrip (a : AuditRecord) :
    fromJson? (toJson a) = Except.ok a := by
  cases a with
  | mk tenantId actorId targetId actionKind decision reason =>
    simp +decide [toJson, fromJson?, Json.getObjValAs?, Json.getObjValD, Json.getObjVal?,
      Json.mkObj, SMap.ofList, SMap.insert, SMap.empty, SMap.insertEntry, SMap.get?, SMap.lookup,
      Json.getStr?, pure, Except.pure, bind, Except.bind,
      Except.toOption, Option.getD]

/-! ## Non-Vacuity Witnesses -/

private def sampleOwner : Principal :=
  { id := "p-owner", tenantId := "t-1", kind := .human, status := .active, displayName := "Owner" }

private def sampleViewer : Principal :=
  { id := "p-viewer", tenantId := "t-1", kind := .human, status := .active, displayName := "Viewer" }

private def sampleSuspendedOwner : Principal :=
  { id := "p-owner", tenantId := "t-1", kind := .human, status := .suspended, displayName := "Owner" }

private def sampleState : AuthState :=
  { principals := [sampleOwner, sampleViewer]
  , edges := [{ parentId := "scope-root", childId := "scope-proj" }]
  , memberships :=
      [ { principalId := "p-owner", tenantId := "t-1", scopeId := "scope-root", role := .owner }
      , { principalId := "p-viewer", tenantId := "t-1", scopeId := "scope-proj", role := .viewer } ] }

private def sampleAdmin : Principal :=
  { id := "p-admin", tenantId := "t-1", kind := .human, status := .active, displayName := "Admin" }

private def sampleAdminState : AuthState :=
  { principals := [sampleAdmin]
  , edges := []
  , memberships := [{ principalId := "p-admin", tenantId := "t-1", scopeId := "scope-proj", role := .admin }] }

-- Witness 1: suspended owner is refused with .forbidden
example : deposit sampleState
    { actor := sampleSuspendedOwner, targetScope := "scope-proj", rawName := "API_KEY", secretValue := "s3cr3t" }
    = .error .forbidden := by decide

-- Witness 2: active viewer is refused with .forbidden
example : deposit sampleState
    { actor := sampleViewer, targetScope := "scope-proj", rawName := "API_KEY", secretValue := "s3cr3t" }
    = .error .forbidden := by decide

-- Witness 3: active owner with empty/whitespace name is refused with .badRequest
example : deposit sampleState
    { actor := sampleOwner, targetScope := "scope-proj", rawName := "   ", secretValue := "s3cr3t" }
    = .error (.badRequest "secret name must not be empty") := by decide

-- Witness 4: active owner with empty value is refused with .badRequest
example : deposit sampleState
    { actor := sampleOwner, targetScope := "scope-proj", rawName := "API_KEY", secretValue := "" }
    = .error (.badRequest "secret value must not be empty") := by decide

-- Witness 5: active owner (inherited via scope DAG) and active admin both succeed;
-- sanitized name normalizes "  My API/Key! " -> "my_api_key_", and non-leakage holds
example :
    sanitizeName "  My API/Key! " = "my_api_key_" ∧
    (∃ r1 r2,
      deposit sampleState
        { actor := sampleOwner, targetScope := "scope-proj", rawName := "  My API/Key! ", secretValue := "alpha-secret", askId := some "ask-42" } = .ok r1 ∧
      deposit sampleState
        { actor := sampleOwner, targetScope := "scope-proj", rawName := "  My API/Key! ", secretValue := "beta-secret", askId := some "ask-42" } = .ok r2 ∧
      r1.ref = r2.ref ∧ r1.askNote = r2.askNote ∧ r1.audit = r2.audit ∧
      r1.vaultWrite.secretValue = "alpha-secret" ∧ r2.vaultWrite.secretValue = "beta-secret") ∧
    (∃ rAdmin,
      deposit sampleAdminState
        { actor := sampleAdmin, targetScope := "scope-proj", rawName := "db_pass", secretValue := "pw" } = .ok rAdmin) := by
  refine ⟨by decide, ?_, ?_⟩
  · refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl⟩

end LungSpec.SecretDeposit
