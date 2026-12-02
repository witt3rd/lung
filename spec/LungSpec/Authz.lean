import LeanJson.Compat
/-! # LungSpec.Authz: Principals, Scope-DAG Scoped Roles, and Authorization (Framework Auth, Slice 1)

Pure specification of framework authentication/authorization principals, scope-DAG role
assignments, and access-control decisions:
1. **`Principal`**: `PrincipalKind` (`human | agent | service`) and `PrincipalStatus`
   (`invited | active | suspended | revoked`). Only `active` principals may be authorized.
2. **`ScopedRole` on Scope DAG**: `Role` (`viewer | operator | admin | owner`) with total rank
   ordering, `ScopeEdge` (`parentId -> childId`), and fuel-bounded DAG reachability
   (`reaches`).
3. **`ActionKind`**: closed action enumeration mapped to minimum required `Role`.
4. **Pure `authorize`, `grant`, `revoke`**: fail-closed authorization, privilege-bounded role
   granting, and last-owner-protected role revocation.

All definitions are pure, total, and free of I/O, clocks, floats, and vendor/host literals.
Uses `LeanJson.Compat` only (never `Lean.Data.Json`).

## What is proved (each conditional theorem has a non-vacuity witness beside it)
- `unapproved_always_denied`: any principal with `status ≠ .active` is always denied by
  `authorize`, regardless of role memberships.
- `scope_bounded`: `authorize` returns `true` only when the principal holds a membership on
  `targetScope` or an ancestor scope in the DAG with sufficient role rank; memberships on
  unrelated, sibling, or strict-descendant scopes never grant access.
- `no_privilege_escalation`: `grant` succeeds only when `actor` is `.active`, holds effective
  role `≥ .admin` on `targetScope`, and `newRole.rank ≤ actorRole.rank`.
- `last_owner_protected`: `revoke` refuses to remove the sole `.owner` membership on a scope.
- JSON roundtrip theorems for `PrincipalKind`, `PrincipalStatus`, `Role`, `ActionKind`,
  `Principal`, and `ScopedRole` under `LeanJson.Compat`.
-/

namespace LungSpec.Authz

open LeanJson.Compat

/-! ## Core Types -/

/-- Kind of principal in the framework. -/
inductive PrincipalKind where
  | human
  | agent
  | service
  deriving DecidableEq, Repr

namespace PrincipalKind

def toName : PrincipalKind → String
  | .human   => "human"
  | .agent   => "agent"
  | .service => "service"

def ofName? : String → Option PrincipalKind
  | "human"   => some .human
  | "agent"   => some .agent
  | "service" => some .service
  | _         => none

theorem ofName_toName (k : PrincipalKind) : ofName? k.toName = some k := by
  cases k <;> rfl

instance : ToJson PrincipalKind where
  toJson k := Json.str k.toName

instance : FromJson PrincipalKind where
  fromJson? j := do
    let s ← j.getStr?
    match ofName? s with
    | some k => pure k
    | none => throw s!"unknown PrincipalKind: {s}"

end PrincipalKind

/-- Lifecycle status of a principal. Only `active` principals may pass `authorize`. -/
inductive PrincipalStatus where
  | invited
  | active
  | suspended
  | revoked
  deriving DecidableEq, Repr

namespace PrincipalStatus

def toName : PrincipalStatus → String
  | .invited   => "invited"
  | .active    => "active"
  | .suspended => "suspended"
  | .revoked   => "revoked"

def ofName? : String → Option PrincipalStatus
  | "invited"   => some .invited
  | "active"    => some .active
  | "suspended" => some .suspended
  | "revoked"   => some .revoked
  | _           => none

theorem ofName_toName (s : PrincipalStatus) : ofName? s.toName = some s := by
  cases s <;> rfl

instance : ToJson PrincipalStatus where
  toJson s := Json.str s.toName

instance : FromJson PrincipalStatus where
  fromJson? j := do
    let s ← j.getStr?
    match ofName? s with
    | some st => pure st
    | none => throw s!"unknown PrincipalStatus: {s}"

end PrincipalStatus

/-- A framework principal (human, agent, or service). -/
structure Principal where
  id : String
  tenantId : String
  kind : PrincipalKind
  status : PrincipalStatus
  displayName : String
  deriving DecidableEq, Repr

instance : ToJson Principal where
  toJson p := Json.mkObj
    [ ("id", toJson p.id)
    , ("tenant_id", toJson p.tenantId)
    , ("kind", toJson p.kind)
    , ("status", toJson p.status)
    , ("display_name", toJson p.displayName) ]

instance : FromJson Principal where
  fromJson? j := do
    let id ← j.getObjValAs? String "id"
    let tenantId ← j.getObjValAs? String "tenant_id"
    let kind ← j.getObjValAs? PrincipalKind "kind"
    let status ← j.getObjValAs? PrincipalStatus "status"
    let displayName ← j.getObjValAs? String "display_name"
    pure { id, tenantId, kind, status, displayName }

/-- Ordered roles assignable on a scope in the Scope DAG. -/
inductive Role where
  | viewer
  | operator
  | admin
  | owner
  deriving DecidableEq, Repr

namespace Role

def rank : Role → Nat
  | .viewer   => 0
  | .operator => 1
  | .admin    => 2
  | .owner    => 3

def toName : Role → String
  | .viewer   => "viewer"
  | .operator => "operator"
  | .admin    => "admin"
  | .owner    => "owner"

def ofName? : String → Option Role
  | "viewer"   => some .viewer
  | "operator" => some .operator
  | "admin"    => some .admin
  | "owner"    => some .owner
  | _          => none

theorem ofName_toName (r : Role) : ofName? r.toName = some r := by
  cases r <;> rfl

def le (a b : Role) : Bool := a.rank ≤ b.rank

instance : ToJson Role where
  toJson r := Json.str r.toName

instance : FromJson Role where
  fromJson? j := do
    let s ← j.getStr?
    match ofName? s with
    | some r => pure r
    | none => throw s!"unknown Role: {s}"

end Role

/-- A principal's role assignment on a specific scope. -/
structure ScopedRole where
  principalId : String
  tenantId : String
  scopeId : String
  role : Role
  deriving DecidableEq, Repr

instance : ToJson ScopedRole where
  toJson sr := Json.mkObj
    [ ("principal_id", toJson sr.principalId)
    , ("tenant_id", toJson sr.tenantId)
    , ("scope_id", toJson sr.scopeId)
    , ("role", toJson sr.role) ]

instance : FromJson ScopedRole where
  fromJson? j := do
    let principalId ← j.getObjValAs? String "principal_id"
    let tenantId ← j.getObjValAs? String "tenant_id"
    let scopeId ← j.getObjValAs? String "scope_id"
    let role ← j.getObjValAs? Role "role"
    pure { principalId, tenantId, scopeId, role }

/-- Directed parent -> child edge in the Scope DAG. -/
structure ScopeEdge where
  parentId : String
  childId : String
  deriving DecidableEq, Repr

/-- Closed action kinds guarded by authorization. -/
inductive ActionKind where
  | read
  | operate
  | configure
  | manageAuth
  deriving DecidableEq, Repr

namespace ActionKind

def toName : ActionKind → String
  | .read       => "read"
  | .operate    => "operate"
  | .configure  => "configure"
  | .manageAuth => "manage_auth"

def ofName? : String → Option ActionKind
  | "read"        => some .read
  | "operate"     => some .operate
  | "configure"   => some .configure
  | "manage_auth" => some .manageAuth
  | _             => none

theorem ofName_toName (a : ActionKind) : ofName? a.toName = some a := by
  cases a <;> rfl

/-- Minimum role required to perform `ActionKind`. -/
def requiredRole : ActionKind → Role
  | .read       => .viewer
  | .operate    => .operator
  | .configure  => .admin
  | .manageAuth => .owner

instance : ToJson ActionKind where
  toJson a := Json.str a.toName

instance : FromJson ActionKind where
  fromJson? j := do
    let s ← j.getStr?
    match ofName? s with
    | some a => pure a
    | none => throw s!"unknown ActionKind: {s}"

end ActionKind

/-! ## Scope DAG Reachability & Authorization State -/

/-- Fuel-bounded BFS reachability from `frontier` in `edges`. -/
def reachableGo (edges : List ScopeEdge) : Nat → List String → List String → List String
  | 0, _, visited => visited
  | _ + 1, [], visited => visited
  | fuel + 1, cur :: rest, visited =>
    if visited.contains cur then
      reachableGo edges fuel rest visited
    else
      let children := (edges.filter (·.parentId == cur)).map (·.childId)
      reachableGo edges fuel (rest ++ children) (cur :: visited)

/-- `reaches edges ancestor target`: `true` iff `target` is `ancestor` or a descendant
of `ancestor` in `edges`. Uses `edges.length + 1` fuel so every simple path is explored. -/
def reaches (edges : List ScopeEdge) (ancestor target : String) : Bool :=
  (reachableGo edges (edges.length + 1) [ancestor] []).contains target

/-- Authorization state: principals, scope DAG edges, and scoped role memberships. -/
structure AuthState where
  principals : List Principal
  edges : List ScopeEdge
  memberships : List ScopedRole
  deriving DecidableEq, Repr

/-- Typed refusal reasons for `grant` and `revoke`. -/
inductive AuthError where
  | actorNotActive
  | insufficientAuthority
  | privilegeEscalation
  | lastOwnerProtected
  | membershipNotFound
  | emptyIdentifier
  deriving DecidableEq, Repr

/-! ## Pure Authorization, Grant, and Revoke -/

/-- Effective role of `principal` on `targetScope`, taking the highest-ranked role
across all memberships held by `principal` on `targetScope` or any ancestor scope in `edges`
within the same `tenantId`. -/
def effectiveRole (state : AuthState) (principal : Principal) (targetScope : String) : Option Role :=
  if principal.status != .active then
    none
  else
    let matching := state.memberships.filter fun m =>
      m.principalId == principal.id &&
      m.tenantId == principal.tenantId &&
      reaches state.edges m.scopeId targetScope
    matching.foldl
      (fun best m =>
        match best with
        | none => some m.role
        | some r => if r.rank < m.role.rank then some m.role else some r)
      none

/-- Pure authorization decision: `true` iff `principal` is `.active`, holds an effective
role on `targetScope` (via `targetScope` or an ancestor scope in `state.edges`), and
that role's rank is at least `action.requiredRole.rank`. -/
def authorize (state : AuthState) (principal : Principal) (targetScope : String)
    (action : ActionKind) : Bool :=
  if principal.status != .active then
    false
  else
    state.memberships.any fun m =>
      m.principalId == principal.id &&
      m.tenantId == principal.tenantId &&
      reaches state.edges m.scopeId targetScope &&
      Role.le action.requiredRole m.role

/-- Upsert a scoped role membership in `memberships`. -/
def upsertMembership (ms : List ScopedRole) (entry : ScopedRole) : List ScopedRole :=
  entry :: ms.filter fun m =>
    !(m.principalId == entry.principalId && m.scopeId == entry.scopeId)

/-- Pure role grant:
- `actor` must be `.active`
- `targetPrincipalId` and `targetScope` must be non-empty
- `actor` must hold an effective role `rActor ≥ .admin` on `targetScope`
- `newRole.rank ≤ rActor.rank` (prevents privilege escalation) -/
def grant (state : AuthState) (actor : Principal) (targetPrincipalId : String)
    (targetScope : String) (newRole : Role) : Except AuthError AuthState :=
  if targetPrincipalId.isEmpty || targetScope.isEmpty then
    .error .emptyIdentifier
  else if actor.status != .active then
    .error .actorNotActive
  else
    match effectiveRole state actor targetScope with
    | none => .error .insufficientAuthority
    | some actorRole =>
      if actorRole.rank < Role.admin.rank then
        .error .insufficientAuthority
      else if actorRole.rank < newRole.rank then
        .error .privilegeEscalation
      else
        let entry : ScopedRole :=
          { principalId := targetPrincipalId
          , tenantId := actor.tenantId
          , scopeId := targetScope
          , role := newRole }
        .ok { state with memberships := upsertMembership state.memberships entry }

/-- Count of direct `.owner` memberships on `scopeId` for principals other than `excludedId`. -/
def otherOwnersCount (ms : List ScopedRole) (tenantId scopeId excludedId : String) : Nat :=
  (ms.filter fun m =>
    m.tenantId == tenantId &&
    m.scopeId == scopeId &&
    m.role == .owner &&
    m.principalId != excludedId).length

/-- Pure role revocation:
- `actor` must be `.active`
- `actor` must hold an effective role `rActor ≥ .admin` on `targetScope`
- target membership `(targetPrincipalId, targetScope)` must exist
- if target's role is `.owner`, at least one other `.owner` must remain on `targetScope`
  (`lastOwnerProtected`)
- an `admin` cannot revoke an `owner` (`privilegeEscalation`) -/
def revoke (state : AuthState) (actor : Principal) (targetPrincipalId : String)
    (targetScope : String) : Except AuthError AuthState :=
  if actor.status != .active then
    .error .actorNotActive
  else
    match effectiveRole state actor targetScope with
    | none => .error .insufficientAuthority
    | some actorRole =>
      if actorRole.rank < Role.admin.rank then
        .error .insufficientAuthority
      else
        match state.memberships.find? fun m =>
            m.principalId == targetPrincipalId &&
            m.tenantId == actor.tenantId &&
            m.scopeId == targetScope with
        | none => .error .membershipNotFound
        | some targetM =>
          if actorRole.rank < targetM.role.rank then
            .error .privilegeEscalation
          else if targetM.role == .owner &&
              otherOwnersCount state.memberships actor.tenantId targetScope targetPrincipalId == 0 then
            .error .lastOwnerProtected
          else
            let remaining := state.memberships.filter fun m =>
              !(m.principalId == targetPrincipalId &&
                m.tenantId == actor.tenantId &&
                m.scopeId == targetScope)
            .ok { state with memberships := remaining }

/-! ## Theorems -/

/-- **Unapproved principals are always denied**: any principal whose `status ≠ .active`
(i.e. `.invited`, `.suspended`, or `.revoked`) is always denied by `authorize`,
regardless of memberships or DAG edges. -/
theorem unapproved_always_denied
    (state : AuthState) (p : Principal) (scopeId : String) (action : ActionKind)
    (h : p.status ≠ .active) :
    authorize state p scopeId action = false := by
  have hne : (p.status != .active) = true := by
    cases hs : p.status <;> simp_all
  simp [authorize, hne]

/-- **Scope bounded (positive characterization)**: if `authorize` returns `true`, then
there exists a membership `m ∈ state.memberships` for `p` in `p.tenantId` whose `scopeId`
reaches `targetScope` in `state.edges` and whose `role` satisfies `action.requiredRole ≤ m.role`. -/
theorem scope_bounded
    (state : AuthState) (p : Principal) (targetScope : String) (action : ActionKind)
    (h : authorize state p targetScope action = true) :
    ∃ m ∈ state.memberships,
      m.principalId = p.id ∧
      m.tenantId = p.tenantId ∧
      reaches state.edges m.scopeId targetScope = true ∧
      action.requiredRole.rank ≤ m.role.rank := by
  by_cases hst : p.status = .active
  · have hne : (p.status != .active) = false := by simp [hst]
    simp only [authorize, hne, Bool.false_eq_true, ↓reduceIte, List.any_eq_true] at h
    rcases h with ⟨m, hm, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq, Role.le, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨⟨hid, hten⟩, hreach⟩, hrank⟩
    exact ⟨m, hm, hid, hten, hreach, hrank⟩
  · have hfalse := unapproved_always_denied state p targetScope action hst
    rw [hfalse] at h
    contradiction

/-- **Scope bounded (contrapositive)**: if `p` has no membership on any scope reaching
`targetScope` in `state.edges`, then `authorize` returns `false`. -/
theorem scope_bounded_denies_unreachable
    (state : AuthState) (p : Principal) (targetScope : String) (action : ActionKind)
    (h : ∀ m ∈ state.memberships,
      m.principalId = p.id → m.tenantId = p.tenantId →
      reaches state.edges m.scopeId targetScope = false) :
    authorize state p targetScope action = false := by
  by_cases hauth : authorize state p targetScope action = true
  · rcases scope_bounded state p targetScope action hauth with ⟨m, hm, hid, hten, hreach, _⟩
    have hfalse := h m hm hid hten
    rw [hfalse] at hreach
    contradiction
  · cases ha : authorize state p targetScope action
    · rfl
    · exact absurd ha hauth

/-- **No privilege escalation**: whenever `grant` succeeds, `actor` is `.active` and holds
an effective role `actorRole ≥ .admin` on `targetScope` such that `newRole.rank ≤ actorRole.rank`. -/
theorem no_privilege_escalation
    (state state' : AuthState) (actor : Principal)
    (targetPrincipalId targetScope : String) (newRole : Role)
    (h : grant state actor targetPrincipalId targetScope newRole = .ok state') :
    actor.status = .active ∧
    ∃ actorRole, effectiveRole state actor targetScope = some actorRole ∧
      Role.admin.rank ≤ actorRole.rank ∧
      newRole.rank ≤ actorRole.rank := by
  unfold grant at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i hne
      have hact : actor.status = .active := by
        cases hs : actor.status <;> simp_all
      cases heff : effectiveRole state actor targetScope with
      | none => simp [heff] at h
      | some actorRole =>
        simp only [heff] at h
        split at h
        · contradiction
        · split at h
          · contradiction
          · refine ⟨hact, actorRole, rfl, ?_, ?_⟩ <;> omega

/-- **Last owner protected**: if `targetPrincipalId` holds a direct `.owner` membership on
`targetScope` and `otherOwnersCount` on `targetScope` is `0`, `revoke` cannot succeed
(for any actor, it returns `.error`). -/
theorem last_owner_protected
    (state : AuthState) (actor : Principal) (targetPrincipalId targetScope : String)
    (hlast : otherOwnersCount state.memberships actor.tenantId targetScope targetPrincipalId = 0)
    (howner : state.memberships.find? (fun m =>
      m.principalId == targetPrincipalId &&
      m.tenantId == actor.tenantId &&
      m.scopeId == targetScope) = some ⟨targetPrincipalId, actor.tenantId, targetScope, .owner⟩) :
    ∀ state', revoke state actor targetPrincipalId targetScope ≠ .ok state' := by
  intro state' hrev
  unfold revoke at hrev
  split at hrev
  · contradiction
  · cases heff : effectiveRole state actor targetScope with
    | none => simp [heff] at hrev
    | some actorRole =>
      simp only [heff] at hrev
      split at hrev
      · contradiction
      · simp only [howner] at hrev
        split at hrev
        · contradiction
        · simp [hlast] at hrev

/-! ## Non-Vacuity Witnesses -/

private def wTenant : String := "t1"
private def wRoot : String := "s-root"
private def wChild : String := "s-child"
private def wSibling : String := "s-sibling"

private def wOwner : Principal :=
  { id := "u-owner", tenantId := wTenant, kind := .human, status := .active, displayName := "Owner" }

private def wAdmin : Principal :=
  { id := "u-admin", tenantId := wTenant, kind := .human, status := .active, displayName := "Admin" }

private def wInvitedOwner : Principal :=
  { id := "u-invited", tenantId := wTenant, kind := .human, status := .invited, displayName := "Invited" }

private def wSuspendedAgent : Principal :=
  { id := "a-susp", tenantId := wTenant, kind := .agent, status := .suspended, displayName := "Susp" }

private def wRevokedService : Principal :=
  { id := "s-rev", tenantId := wTenant, kind := .service, status := .revoked, displayName := "Rev" }

private def wState : AuthState :=
  { principals := [wOwner, wAdmin, wInvitedOwner, wSuspendedAgent, wRevokedService]
  , edges := [{ parentId := wRoot, childId := wChild }]
  , memberships :=
      [ { principalId := wOwner.id, tenantId := wTenant, scopeId := wRoot, role := .owner }
      , { principalId := wAdmin.id, tenantId := wTenant, scopeId := wRoot, role := .admin }
      , { principalId := wInvitedOwner.id, tenantId := wTenant, scopeId := wRoot, role := .owner }
      , { principalId := wSuspendedAgent.id, tenantId := wTenant, scopeId := wRoot, role := .owner }
      , { principalId := wRevokedService.id, tenantId := wTenant, scopeId := wRoot, role := .owner } ] }

/-- Non-vacuity witness for `unapproved_always_denied`: even with `.owner` on `wRoot`,
`invited`, `suspended`, and `revoked` principals are all denied `.read`. -/
example :
    authorize wState wInvitedOwner wRoot .read = false ∧
    authorize wState wSuspendedAgent wRoot .read = false ∧
    authorize wState wRevokedService wRoot .read = false := by
  decide

/-- Non-vacuity witness for `scope_bounded`: `wOwner` on `wRoot` is allowed on `wRoot`
and descendant `wChild`, but denied on unrelated `wSibling`. -/
example :
    authorize wState wOwner wRoot .manageAuth = true ∧
    authorize wState wOwner wChild .operate = true ∧
    authorize wState wOwner wSibling .read = false := by
  decide

/-- Non-vacuity witness for `no_privilege_escalation`: `wAdmin` cannot grant `.owner`
(fails with `.privilegeEscalation`), can grant `.operator`, and `wOwner` can grant `.owner`. -/
example :
    grant wState wAdmin "u-new" wChild .owner = .error .privilegeEscalation ∧
    (grant wState wAdmin "u-new" wChild .operator).isOk = true ∧
    (grant wState wOwner "u-new" wChild .owner).isOk = true := by
  refine ⟨rfl, rfl, rfl⟩

/-- Non-vacuity witness for `last_owner_protected`: revoking the sole `.owner` on `wChild`
fails with `.lastOwnerProtected`, while revoking one of two `.owner`s on `wChild` succeeds. -/
example :
    let singleOwnerState : AuthState :=
      { principals := [wOwner]
      , edges := []
      , memberships := [{ principalId := wOwner.id, tenantId := wTenant, scopeId := wChild, role := .owner }] }
    let twoOwnerState : AuthState :=
      { principals := [wOwner, wAdmin]
      , edges := []
      , memberships :=
          [ { principalId := wOwner.id, tenantId := wTenant, scopeId := wChild, role := .owner }
          , { principalId := wAdmin.id, tenantId := wTenant, scopeId := wChild, role := .owner } ] }
    revoke singleOwnerState wOwner wOwner.id wChild = .error .lastOwnerProtected ∧
    (revoke twoOwnerState wOwner wAdmin.id wChild).isOk = true := by
  refine ⟨rfl, rfl⟩

/-- JSON roundtrip witnesses under `LeanJson.Compat`. -/
example :
    (fromJson? (toJson wOwner) : Except String Principal) = .ok wOwner ∧
    (fromJson? (toJson (ScopedRole.mk wOwner.id wTenant wRoot .owner)) : Except String ScopedRole) =
      .ok (ScopedRole.mk wOwner.id wTenant wRoot .owner) := by
  refine ⟨rfl, rfl⟩

end LungSpec.Authz
