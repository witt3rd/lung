/-! # LungSpec.Tenant: isolation between tenants, as a proved rule (decision 0056, "Consequences", first bullet; 0055)

A lung fleet serves many customers of one product and builds the product for its owner. One customer's data must never reach another's agent. A TENANT is a name. A SUBJECT (an instance) is tenanted or
untenanted (a builder, a nameless worker). A POLICY is data: a list of explicit, DIRECTIONAL trust edges. An edge from `a` to `b` of kind `read` says: `a` (the owner of a resource) trusts `b`, so `b`'s subjects may
read `a`'s resources; kind `send` likewise for sending. Nothing is transitive and `write` never crosses a tenant. Pure, unwired: nothing imports it.

* `allowed policy subject owner right`: an untenanted subject is allowed nothing (fail closed); a subject of the owner's tenant is allowed every right; a subject of another tenant is allowed `read` only through a
  `read` edge from the owner to the subject's tenant, `send` only through a `send` edge likewise, `write` never.
* `attachOk subject scopeTenants`: an instance attaches only to scopes of its own tenant; a scope with no tenant (it adds nothing to the list) is attachable only by an untenanted subject.
* `eventTenant subject`: the tenant stamped on every event the instance emits (none for untenanted).

Proved, each beside a non-vacuity witness: `allowed_untenanted_none`, `allowed_same_tenant`, `allowed_cross_tenant_needs_edge`, `allowed_no_cross_write`, `edge_directional`, `edge_not_transitive`,
`policy_monotone`, `attachOk_own_tenant`, `attachOk_refuses_foreign_scope`, `eventTenant_stamps`.

Not proved: that every resource carries its true owner (the wiring's duty); that a policy's edges are agreed by the tenants they name. -/
namespace LungSpec.Tenant

/-- A tenant: a name. -/
abbrev Tenant := String

/-- What an edge lets a trusted tenant do to the owner's resources. -/
inductive Kind where
  | read
  | send
  deriving DecidableEq, Repr

/-- An explicit, directional trust edge: `«from»` (the owner) trusts `to`. -/
structure Edge where
  «from» : Tenant
  to : Tenant
  kind : Kind
  deriving DecidableEq, Repr

/-- The trust edges: data. -/
structure Policy where
  edges : List Edge
  deriving DecidableEq, Repr

/-- An instance: of a tenant, or of none (a builder, a nameless worker). -/
inductive Subject where
  | tenanted (t : Tenant)
  | untenanted
  deriving DecidableEq, Repr

/-- A right over a resource. -/
inductive Right where
  | read
  | write
  | send
  deriving DecidableEq, Repr

/-- The policy has an edge of this kind from `owner` to `reader`. -/
def hasEdge (p : Policy) (owner reader : Tenant) (k : Kind) : Bool :=
  p.edges.any (fun e => e.«from» == owner && e.to == reader && e.kind == k)

/-- May this subject exercise this right on a resource of this owner? -/
def allowed (p : Policy) (s : Subject) (owner : Tenant) (r : Right) : Bool :=
  match s with
  | .untenanted => false
  | .tenanted t =>
    if t == owner then true
    else
      match r with
      | .read => hasEdge p owner t .read
      | .send => hasEdge p owner t .send
      | .write => false

/-- May this subject attach to scopes of these tenants (a tenant-less scope adds nothing to the list)? -/
def attachOk (s : Subject) (scopeTenants : List Tenant) : Bool :=
  match s with
  | .untenanted => scopeTenants.isEmpty
  | .tenanted t => scopeTenants.all (fun x => x == t)

/-- The tenant stamped on every event the instance emits. -/
def eventTenant (s : Subject) : Option Tenant :=
  match s with
  | .untenanted => none
  | .tenanted t => some t

theorem hasEdge_iff (p : Policy) (o t : Tenant) (k : Kind) :
    hasEdge p o t k = true ↔ ∃ e ∈ p.edges, e.«from» = o ∧ e.to = t ∧ e.kind = k := by
  simp [hasEdge, List.any_eq_true, and_assoc]

/-- An untenanted subject is allowed no right on any tenant's resource, under every policy. -/
theorem allowed_untenanted_none (p : Policy) (o : Tenant) (r : Right) :
    allowed p .untenanted o r = false := by
  simp [allowed]

example : allowed ⟨[⟨"a", "b", .read⟩]⟩ .untenanted "a" .read = false := by decide +kernel
example : allowed ⟨[⟨"a", "b", .read⟩]⟩ (.tenanted "b") "a" .read = true := by decide +kernel

/-- A subject of the owner's tenant is allowed every right, under every policy. -/
theorem allowed_same_tenant (p : Policy) (t : Tenant) (r : Right) :
    allowed p (.tenanted t) t r = true := by
  simp [allowed]

example : allowed ⟨[]⟩ (.tenanted "a") "a" .write = true := by decide +kernel
example : allowed ⟨[]⟩ (.tenanted "b") "a" .write = false := by decide +kernel

/-- A different tenant is allowed `read` or `send` only when the owner's edge of that kind exists. -/
theorem allowed_cross_tenant_needs_edge (p : Policy) (t o : Tenant) (h : t ≠ o) (r : Right)
    (ha : allowed p (.tenanted t) o r = true) :
    (r = .read ∧ hasEdge p o t .read = true) ∨ (r = .send ∧ hasEdge p o t .send = true) := by
  have hb : (t == o) = false := by simpa using h
  cases r <;> simp [allowed, hb] at ha ⊢ <;> exact ha

example : allowed ⟨[⟨"a", "b", .send⟩]⟩ (.tenanted "b") "a" .send = true ∧
    hasEdge ⟨[⟨"a", "b", .send⟩]⟩ "a" "b" .send = true := by decide +kernel
example : allowed ⟨[⟨"a", "b", .send⟩]⟩ (.tenanted "b") "a" .read = false := by decide +kernel

/-- Write across tenants is never allowed, under every policy. -/
theorem allowed_no_cross_write (p : Policy) (t o : Tenant) (h : t ≠ o) :
    allowed p (.tenanted t) o .write = false := by
  have hb : (t == o) = false := by simpa using h
  simp [allowed, hb]

example : allowed ⟨[⟨"a", "b", .read⟩, ⟨"a", "b", .send⟩]⟩ (.tenanted "b") "a" .write = false := by decide +kernel
example : allowed ⟨[⟨"a", "b", .read⟩, ⟨"a", "b", .send⟩]⟩ (.tenanted "a") "a" .write = true := by decide +kernel

/-- An edge from `a` to `b` gives `b`'s subjects `a`'s resources and does NOT give `a`'s subjects `b`'s (both directions, for each kind). -/
theorem edge_directional (a b : Tenant) (h : a ≠ b) :
    (allowed ⟨[⟨a, b, .read⟩]⟩ (.tenanted b) a .read = true ∧ ∀ r, allowed ⟨[⟨a, b, .read⟩]⟩ (.tenanted a) b r = false) ∧
    (allowed ⟨[⟨a, b, .send⟩]⟩ (.tenanted b) a .send = true ∧ ∀ r, allowed ⟨[⟨a, b, .send⟩]⟩ (.tenanted a) b r = false) := by
  have h1 : (b == a) = false := beq_false_of_ne (Ne.symm h)
  have h2 : (a == b) = false := beq_false_of_ne h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [allowed, hasEdge, h1]
  · intro r; cases r <;> simp [allowed, hasEdge, h2]
  · simp [allowed, hasEdge, h1]
  · intro r; cases r <;> simp [allowed, hasEdge, h2]

example : allowed ⟨[⟨"a", "b", .read⟩]⟩ (.tenanted "b") "a" .read = true ∧
    allowed ⟨[⟨"a", "b", .read⟩]⟩ (.tenanted "a") "b" .read = false := by decide +kernel

/-- Edges `a` to `b` and `b` to `c` do not give `a`'s subjects `c`'s resources (nor `c`'s subjects `a`'s). -/
theorem edge_not_transitive (a b c : Tenant) (k : Kind) (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) (r : Right) :
    allowed ⟨[⟨a, b, k⟩, ⟨b, c, k⟩]⟩ (.tenanted a) c r = false ∧
    allowed ⟨[⟨a, b, k⟩, ⟨b, c, k⟩]⟩ (.tenanted c) a r = false := by
  have h1 : (a == c) = false := beq_false_of_ne hac
  have h2 : (c == a) = false := beq_false_of_ne (Ne.symm hac)
  have h3 : (b == c) = false := beq_false_of_ne hbc
  have h4 : (c == b) = false := beq_false_of_ne (Ne.symm hbc)
  have h5 : (a == b) = false := beq_false_of_ne hab
  have h6 : (b == a) = false := beq_false_of_ne (Ne.symm hab)
  constructor <;> cases r <;> cases k <;> simp_all [allowed, hasEdge]

example : allowed ⟨[⟨"a", "b", .read⟩, ⟨"b", "c", .read⟩]⟩ (.tenanted "c") "b" .read = true ∧
    allowed ⟨[⟨"a", "b", .read⟩, ⟨"b", "c", .read⟩]⟩ (.tenanted "b") "a" .read = true ∧
    allowed ⟨[⟨"a", "b", .read⟩, ⟨"b", "c", .read⟩]⟩ (.tenanted "c") "a" .read = false := by decide +kernel

/-- Adding an edge never removes a right already allowed. -/
theorem policy_monotone (p : Policy) (e : Edge) (s : Subject) (o : Tenant) (r : Right)
    (h : allowed p s o r = true) : allowed ⟨e :: p.edges⟩ s o r = true := by
  cases s with
  | untenanted => simp [allowed] at h
  | tenanted t =>
    by_cases ht : (t == o) = true
    · simp [allowed, ht]
    · have hf : (t == o) = false := by simpa using ht
      cases r <;> simp [allowed, hf, hasEdge] at h ⊢ <;> simp [h]

example : allowed ⟨[]⟩ (.tenanted "b") "a" .read = false ∧
    allowed ⟨[⟨"a", "b", .read⟩]⟩ (.tenanted "b") "a" .read = true ∧
    allowed ⟨[⟨"c", "d", .send⟩, ⟨"a", "b", .read⟩]⟩ (.tenanted "b") "a" .read = true := by decide +kernel

/-- An instance of a tenant attaches to scopes all of its own tenant. -/
theorem attachOk_own_tenant (t : Tenant) (l : List Tenant) :
    attachOk (.tenanted t) l = true ↔ ∀ x ∈ l, x = t := by
  simp [attachOk]

example : attachOk (.tenanted "a") ["a", "a"] = true := by decide +kernel
example : attachOk (.tenanted "a") [] = true := by decide +kernel

/-- A scope of another tenant is refused to a tenanted instance, and any tenanted scope to an untenanted one. -/
theorem attachOk_refuses_foreign_scope (t x : Tenant) (l : List Tenant) (hx : x ∈ l) (h : x ≠ t) :
    attachOk (.tenanted t) l = false ∧ attachOk .untenanted l = false := by
  constructor
  · cases hb : attachOk (.tenanted t) l
    · rfl
    · exact absurd ((attachOk_own_tenant t l).1 hb x hx) h
  · cases l with
    | nil => exact absurd hx (by simp)
    | cons y ys => simp [attachOk]

example : attachOk (.tenanted "a") ["a", "b"] = false ∧ attachOk .untenanted ["a"] = false := by decide +kernel
example : attachOk .untenanted [] = true := by decide +kernel

/-- Every event of a tenanted instance carries its own tenant, never another; an untenanted one stamps none. -/
theorem eventTenant_stamps (t : Tenant) :
    eventTenant (.tenanted t) = some t ∧ (∀ u, eventTenant (.tenanted t) = some u → u = t) ∧
    eventTenant .untenanted = none := by
  refine ⟨rfl, ?_, rfl⟩
  intro u h
  simp [eventTenant] at h
  exact h.symm

example : eventTenant (.tenanted "a") = some "a" := by decide +kernel
example : eventTenant (.tenanted "a") ≠ some "b" := by decide +kernel

end LungSpec.Tenant
