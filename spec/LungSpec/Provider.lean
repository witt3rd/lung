import LungSpec.Agent
/-! # Provider layer (docs/plan.md S7)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

Failover across a chain of providers, quota parking, and what to do after a failure that happened after
output had already started. Permanent failures never walk the chain; the chain position stays in
bounds; recovery steps are one-shot per step; output that was already durable is continued, never
replayed. Locked specification.
-/
namespace LungSpec

/-- Transient failures are worth another provider; the rest are about *us* (credentials, config, a
request no provider will accept), so another provider would only repeat them. -/
def ProviderClass.walksChain : ProviderClass → Bool
  | .rateLimit | .overloaded | .transport | .timeout | .output => true
  | _ => false

theorem permanent_never_walks (c : ProviderClass)
    (h : c = .auth ∨ c = .config ∨ c = .invalid ∨ c = .refused ∨ c = .overflow ∨ c = .interrupted ∨ c = .quota) :
    c.walksChain = false := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Walking the chain is a subset of retrying, never beyond it. -/
theorem walks_implies_retryable (c : ProviderClass) (h : c.walksChain = true) : c.retryable = true := by
  cases c <;> simp_all [ProviderClass.walksChain, ProviderClass.retryable]

/-- **The link that makes restart safe**: the only provider class reported as the (restartable) kind
`provider` is one that is transient. A permanent class can never be mistaken for a transient outage
(found live: a 404 `invalid` used to be reported as `provider` and was restarted). -/
theorem kind_provider_is_transient (c : ProviderClass) (h : c.kind = .provider) : c.walksChain = true := by
  cases c <;> simp_all [ProviderClass.kind, ProviderClass.walksChain]

/-- Where to go after a failure: stay in bounds, advance at most one step, only on a chain-walking class. -/
def failover (pos len : Nat) (c : ProviderClass) : Nat :=
  if c.walksChain ∧ pos + 1 < len then pos + 1 else pos

theorem failover_in_bounds (pos len : Nat) (c : ProviderClass) (h : pos < len) :
    failover pos len c < len := by
  unfold failover; split <;> omega

theorem failover_step (pos len : Nat) (c : ProviderClass) : pos ≤ failover pos len c ∧ failover pos len c ≤ pos + 1 := by
  unfold failover; split <;> omega

theorem failover_permanent_stays (pos len : Nat) (c : ProviderClass) (h : c.walksChain = false) :
    failover pos len c = pos := by simp [failover, h]

/-- A success after failing over restores the primary after enough consecutive successes. -/
def restore (pos succ need : Nat) : Nat := if need ≤ succ then 0 else pos

theorem restore_in_bounds (pos succ need len : Nat) (h : pos < len) (hl : 0 < len) :
    restore pos succ need < len := by
  unfold restore; split <;> omega

/-- Quota exhausted: park the agent until the quota resets instead of failing or spinning. -/
inductive Handling | retrySame | nextProvider | park | fail
  deriving DecidableEq, Repr

def handle (c : ProviderClass) (pos len attemptsLeft : Nat) : Handling :=
  if c = .quota then .park
  else if c.retryable ∧ 1 < attemptsLeft then .retrySame
  else if c.walksChain ∧ pos + 1 < len then .nextProvider
  else .fail

theorem quota_parks (pos len a : Nat) : handle .quota pos len a = .park := by simp [handle]

theorem permanent_fails_fast (c : ProviderClass) (pos len a : Nat)
    (h : c = .auth ∨ c = .config ∨ c = .invalid ∨ c = .refused ∨ c = .overflow ∨ c = .interrupted) :
    handle c pos len a = .fail := by
  have hq : c ≠ .quota := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hr : c.retryable = false := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hw : c.walksChain = false := by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  simp [handle, hq, hr, hw]

/-! ### Replay vs continue -/

inductive Recovery | replay | continueFrom | none
  deriving DecidableEq, Repr

/-- After a failure mid-stream: if durable output already started (a tool ran, text was committed),
replaying would duplicate it, so continue from it; if nothing durable happened, replay is safe.
Each recovery kind is one-shot per step (`used`). -/
def recoverMode (durableStarted used : Bool) : Recovery :=
  if used then .none else if durableStarted then .continueFrom else .replay

theorem durable_never_replayed (used : Bool) : recoverMode true used ≠ .replay := by
  cases used <;> simp [recoverMode]

theorem recovery_one_shot : recoverMode true true = .none ∧ recoverMode false true = .none := by
  simp [recoverMode]

end LungSpec
