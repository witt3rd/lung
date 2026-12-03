/-! # LungSpec.Capacity: unified formal capacity model across fixed and elastic pools (decision 0084)

Unwired specification (branch by abstraction, decision 0081): models execution capacity across
fixed bare-metal hosts (heartbeat + drain gated) and elastic cloud pools (min/max/enabled gated),
bounded monotonically by the fractal Scope DAG (`lung.scopes.slot_cap`).

Every consumer (`lung-steward`, `lung-dispatch`, cloud worker DO, `@lung/ui`) reads this same
capacity algebra instead of ad-hoc `host_profiles.limits->>'slots'` sums.

Proved invariants:
* `fixed_stale_zero`, `fixed_draining_zero`, `elastic_disabled_zero` (fail closed)
* `empty_chain_fails_closed`, `disabled_ancestor_fails_closed` (fail closed)
* `effective_le_every_ancestor` (child scopes never exceed any ancestor's remaining cap)
* `effective_le_fleet` (never exceeds available fixed + elastic slots matching required labels)
* `admit_respects_all_caps` (admitting `n` items preserves every ancestor's cap and fleet headroom)
-/
namespace LungSpec.Capacity

/-- Kind of execution pool: a fixed persistent host or an elastic on-demand pool. -/
inductive PoolKind where
  /-- Fixed host (bare-metal LAN box or long-lived VM): contributes `slots` only while heartbeat is fresh and not draining. -/
  | fixed (hostId : String) (slots : Nat) (heartbeatFresh : Bool) (draining : Bool)
  /-- Elastic pool (Cloudflare Containers, Fly, K8s): spawns workers on demand up to `maxSlots` while enabled. -/
  | elastic (poolId : String) (minSlots maxSlots : Nat) (enabled : Bool)
  deriving DecidableEq, Repr

/-- One execution pool with its capability labels and current active slot count. -/
structure Pool where
  id : String
  kind : PoolKind
  labels : List String
  active : Nat
  deriving DecidableEq, Repr

/-- One scope in the fractal Scope DAG (`lung.scopes`), ordered from target scope up to root. -/
structure ScopeNode where
  scopeId : String
  slotCap : Nat
  active : Nat
  enabled : Bool
  deriving DecidableEq, Repr

/-- Total gross slot capacity of a single pool (fails closed to 0 when stale, draining, or disabled). -/
def poolCapacity : PoolKind → Nat
  | .fixed _ slots fresh draining => if fresh && !draining then slots else 0
  | .elastic _ _ maxSlots enabled => if enabled then maxSlots else 0

/-- Remaining available slots in a single pool (saturating subtraction). -/
def poolAvailable (p : Pool) : Nat :=
  poolCapacity p.kind - p.active

/-- Whether a pool satisfies every required capability label. -/
def poolMatchesLabels (p : Pool) (requiredLabels : List String) : Bool :=
  requiredLabels.all fun lbl => p.labels.contains lbl

/-- Total available slots across all pools matching `requiredLabels`. -/
def fleetAvailable (pools : List Pool) (requiredLabels : List String) : Nat :=
  (pools.filter fun p => poolMatchesLabels p requiredLabels).foldl (fun acc p => acc + poolAvailable p) 0

/-- Remaining slot headroom in a single scope (fails closed to 0 when disabled). -/
def scopeRemaining (s : ScopeNode) : Nat :=
  if s.enabled then s.slotCap - s.active else 0

/-- Minimum remaining headroom across a scope's ancestor chain (`none` when chain is empty: fail closed). -/
def chainRemaining : List ScopeNode → Option Nat
  | [] => none
  | [s] => some (scopeRemaining s)
  | s :: rest =>
    match chainRemaining rest with
    | none => none
    | some r => some (min (scopeRemaining s) r)

/-- Effective dispatch budget for a scope chain over a hybrid fixed + elastic fleet. -/
def effectiveDispatchBudget (chain : List ScopeNode) (pools : List Pool) (requiredLabels : List String) : Nat :=
  match chainRemaining chain with
  | none => 0
  | some sc => min sc (fleetAvailable pools requiredLabels)

/-- Whether admitting `n` additional concurrent items is permitted under all scope and fleet caps. -/
def canAdmit (chain : List ScopeNode) (pools : List Pool) (requiredLabels : List String) (n : Nat) : Bool :=
  decide (n ≤ effectiveDispatchBudget chain pools requiredLabels)

/-! ## Theorems -/

/-- A fixed host whose heartbeat is stale contributes 0 capacity. -/
theorem fixed_stale_zero (h : String) (slots : Nat) (draining : Bool) :
    poolCapacity (.fixed h slots false draining) = 0 := rfl

/-- A fixed host that is draining contributes 0 capacity. -/
theorem fixed_draining_zero (h : String) (slots : Nat) (fresh : Bool) :
    poolCapacity (.fixed h slots fresh true) = 0 := by
  cases fresh <;> rfl

/-- A disabled elastic pool contributes 0 capacity. -/
theorem elastic_disabled_zero (id : String) (mn mx : Nat) :
    poolCapacity (.elastic id mn mx false) = 0 := rfl

/-- An empty scope chain fails closed with 0 dispatch budget. -/
theorem empty_chain_fails_closed (pools : List Pool) (req : List String) :
    effectiveDispatchBudget [] pools req = 0 := rfl

/-- `chainRemaining` is `some r` for every non-empty chain, and `r ≤ scopeRemaining s` for every `s` in the chain. -/
theorem chainRemaining_le_mem :
    ∀ (chain : List ScopeNode) (r : Nat),
      chainRemaining chain = some r →
      ∀ s ∈ chain, r ≤ scopeRemaining s
  | [], _, h, _, _ => by cases h
  | [s], r, h, x, hx => by
      simp [chainRemaining] at h
      subst h
      simp at hx
      subst hx
      exact Nat.le_refl _
  | s :: t :: rest, r, h, x, hx => by
      simp only [chainRemaining] at h
      cases htr : chainRemaining (t :: rest) with
      | none => simp [htr] at h
      | some rt =>
        simp [htr] at h
        subst h
        cases hx with
        | head => exact Nat.min_le_left _ _
        | tail _ hmem =>
          exact Nat.le_trans (Nat.min_le_right _ _) (chainRemaining_le_mem (t :: rest) rt htr x hmem)

/-- If any scope in the ancestor chain is disabled, `effectiveDispatchBudget` fails closed to 0. -/
theorem disabled_ancestor_fails_closed (chain : List ScopeNode) (pools : List Pool) (req : List String)
    (s : ScopeNode) (hmem : s ∈ chain) (hdis : s.enabled = false) :
    effectiveDispatchBudget chain pools req = 0 := by
  unfold effectiveDispatchBudget
  cases hc : chainRemaining chain with
  | none => rfl
  | some r =>
    have hle : r ≤ scopeRemaining s := chainRemaining_le_mem chain r hc s hmem
    have hzero : scopeRemaining s = 0 := by simp [scopeRemaining, hdis]
    rw [hzero] at hle
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hle
    simp [hr0]

/-- Effective dispatch budget never exceeds the remaining headroom of any scope in the ancestor chain. -/
theorem effective_le_every_ancestor (chain : List ScopeNode) (pools : List Pool) (req : List String)
    (s : ScopeNode) (hmem : s ∈ chain) :
    effectiveDispatchBudget chain pools req ≤ scopeRemaining s := by
  unfold effectiveDispatchBudget
  cases hc : chainRemaining chain with
  | none => exact Nat.zero_le _
  | some r =>
    exact Nat.le_trans (Nat.min_le_left _ _) (chainRemaining_le_mem chain r hc s hmem)

/-- Effective dispatch budget never exceeds total available capacity across matching fixed + elastic pools. -/
theorem effective_le_fleet (chain : List ScopeNode) (pools : List Pool) (req : List String) :
    effectiveDispatchBudget chain pools req ≤ fleetAvailable pools req := by
  unfold effectiveDispatchBudget
  cases chainRemaining chain with
  | none => exact Nat.zero_le _
  | some r => exact Nat.min_le_right _ _

/-- Admitting `n` items respects every ancestor scope's `slotCap` and total fleet availability. -/
theorem admit_respects_all_caps (chain : List ScopeNode) (pools : List Pool) (req : List String) (n : Nat)
    (hadmit : canAdmit chain pools req n = true) :
    n ≤ fleetAvailable pools req ∧
    ∀ s ∈ chain, s.active ≤ s.slotCap → s.active + n ≤ s.slotCap := by
  have hn : n ≤ effectiveDispatchBudget chain pools req := of_decide_eq_true hadmit
  refine ⟨Nat.le_trans hn (effective_le_fleet chain pools req), ?_⟩
  intro s hmem hact
  have hle : n ≤ scopeRemaining s := Nat.le_trans hn (effective_le_every_ancestor chain pools req s hmem)
  by_cases hen : s.enabled = true
  · simp [scopeRemaining, hen] at hle
    omega
  · have hdis : s.enabled = false := by cases he : s.enabled <;> simp_all
    simp [scopeRemaining, hdis] at hle
    omega

/-! ## Non-vacuity witnesses -/

/-- Witness: hybrid fleet (fixed healthy LAN host + draining LAN host + elastic cloud pool)
    under a two-level Scope DAG (`loamis-dev` cap 3 inside `loamis` root cap 4). -/
private def samplePools : List Pool := [
  { id := "et", kind := .fixed "et" 4 true false, labels := ["lean", "lan"], active := 2 },
  { id := "mcfeely", kind := .fixed "mcfeely" 4 true true, labels := ["lean", "lan"], active := 0 },
  { id := "cf-loamis", kind := .elastic "cf-loamis" 0 4 true, labels := ["lean", "cloud"], active := 1 }
]

private def sampleChain : List ScopeNode := [
  { scopeId := "loamis-dev", slotCap := 3, active := 1, enabled := true },
  { scopeId := "loamis", slotCap := 4, active := 1, enabled := true }
]

theorem witness_hybrid_capacity :
    fleetAvailable samplePools ["lean"] = 5 ∧
    fleetAvailable samplePools ["lean", "cloud"] = 3 ∧
    effectiveDispatchBudget sampleChain samplePools ["lean", "cloud"] = 2 ∧
    canAdmit sampleChain samplePools ["lean", "cloud"] 2 = true ∧
    canAdmit sampleChain samplePools ["lean", "cloud"] 3 = false := by
  decide

/-- Witness: disabling the root ancestor fails closed even when child scope and elastic pool have headroom. -/
theorem witness_disabled_root_fails_closed :
    let chain := [
      { scopeId := "loamis-dev", slotCap := 3, active := 0, enabled := true },
      { scopeId := "loamis", slotCap := 4, active := 0, enabled := false }
    ]
    effectiveDispatchBudget chain samplePools ["lean", "cloud"] = 0 ∧
    canAdmit chain samplePools ["lean", "cloud"] 1 = false := by
  decide

end LungSpec.Capacity
