import LungSpec.WorkItem
import LungSpec.Agent
/-! # Supervisor policy (docs/plan.md S5-19, S5-21)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

How a parent reads a child's report and decides what to do about a failure. Only a transient provider
failure that exhausted its own retries is restarted, a bounded number of times; a permanent failure,
a lost call (`interrupted`: it may have been billed) and a finished item never restart on their own;
anything the supervisor will not restart is escalated to its parent. Locked specification.
-/
namespace LungSpec

/-- A child's report as a work-item event. -/
def reportEvent : Payload → WEvent
  | .ref _ _ => .succeed
  | .failure .budgetExhausted => .exhaust
  | .failure _ => .fail

inductive Decision where
  | restart
  | escalate
  deriving DecidableEq, Repr

/-- Restart only a transient provider failure, and only while the restart budget lasts. -/
def supervise (maxRestarts used : Nat) (k : FailureKind) : Decision :=
  if k = .provider ∧ used < maxRestarts then .restart else .escalate

theorem restart_only_transient {m u : Nat} {k : FailureKind} (h : supervise m u k = .restart) :
    k = .provider := by
  unfold supervise at h; split at h
  · rename_i hc; exact hc.1
  · cases h

/-- A restart is paid for: it always fits the restart budget, so restarts are bounded. -/
theorem restart_bounded {m u : Nat} {k : FailureKind} (h : supervise m u k = .restart) : u + 1 ≤ m := by
  unfold supervise at h; split at h
  · rename_i hc; exact hc.2
  · cases h

/-- A lost call is never restarted automatically. -/
theorem interrupted_never_restarted (m u : Nat) : supervise m u .interrupted = .escalate := by
  simp [supervise]

/-- Permanent failures are never restarted. -/
theorem permanent_never_restarted (m u : Nat) (k : FailureKind) (hk : k ≠ .provider) :
    supervise m u k = .escalate := by
  simp [supervise, hk]

/-- Whether a supervisor may restart a work item: it must have failed (a finished or live item is
left alone) and the decision must say so. "Stopped never revives." -/
def mayRestart (m u : Nat) (s : WStatus) (k : FailureKind) : Bool :=
  decide (s = WStatus.failed) && decide (supervise m u k = Decision.restart)

theorem succeeded_never_restarted (m u : Nat) (k : FailureKind) :
    mayRestart m u .succeeded k = false := by
  simp [mayRestart]

theorem live_never_restarted (m u : Nat) (k : FailureKind) (s : WStatus) (h : s ≠ .failed) :
    mayRestart m u s k = false := by
  simp [mayRestart, h]

/-- Reports map into the lifecycle: a reply is success, running out of budget is the budget-limited
state the parent can top up, everything else is a failure. -/
theorem reply_is_success (h n : Nat) : reportEvent (.ref h n) = .succeed := rfl
theorem budget_is_limited : reportEvent (.failure .budgetExhausted) = .exhaust := rfl

/-! ### Restarting a child -/

/-- The replacement for a failed child: a fresh agent with the same configuration and exactly the
budget the old one had left (a restart never creates budget; the mandate is conserved). -/
def Agent.restart (old : Agent) : Agent :=
  Agent.init old.budget old.reserve old.admitCap old.limit old.follow.cap true old.bySummary

theorem restart_conserves_budget (old : Agent) : (Agent.restart old).budget = old.budget := rfl

theorem restart_wf (old : Agent) : (Agent.restart old).Wf := Agent.init_wf old.budget old.reserve old.admitCap old.limit old.follow.cap true

theorem restart_fresh (old : Agent) : (Agent.restart old).ctx = [] ∧ (Agent.restart old).phase = .idle :=
  ⟨rfl, rfl⟩

/-! ### Low-budget reminder -/

/-- Remind the agent once, when a fifth or less of its budget is left. `sent` records that it was done. -/
def remind (initial budget : Nat) (sent : Bool) : Bool × Bool :=
  if sent = false ∧ budget * 5 ≤ initial then (true, true) else (false, sent)

/-- At most once: after a reminder, no further one. -/
theorem remind_once (initial budget budget' : Nat) (sent : Bool) (h : (remind initial budget sent).1 = true) :
    (remind initial budget' (remind initial budget sent).2).1 = false := by
  by_cases hs : sent = false ∧ budget * 5 ≤ initial
  · simp [remind, hs]
  · simp [remind, hs] at h

theorem remind_only_when_low (initial budget : Nat) (sent : Bool) (h : (remind initial budget sent).1 = true) :
    budget * 5 ≤ initial := by
  unfold remind at h
  split at h
  · rename_i hc; exact hc.2
  · simp at h

end LungSpec
