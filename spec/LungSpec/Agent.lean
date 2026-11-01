import LungSpec.Actor
/-! # The agent loop (docs/decisions/0001-direction.md)

A single agent as a pure total `step`, following rung's loop semantics: an iteration cap, a call
budget with a one-shot grace call, a final text-only call, bounded retry of transient provider
failures, and a closed failure taxonomy. Locked specification.
-/
namespace LungSpec

inductive Phase where
  | idle | awaitLlm | done | failed
  deriving DecidableEq, Repr

structure Agent where
  phase    : Phase
  parent   : ActorId   -- who commissioned us; the only actor we ever address
  budget   : Nat       -- model calls remaining (before the grace call)
  grace    : Bool      -- the one-shot extra call is still available
  calls    : Nat       -- model calls made so far (retries are not counted)
  maxIter  : Nat       -- iteration cap
  attempts : Nat       -- attempts left for the call in flight
  req      : LlmReq    -- the call in flight (kept so it can be retried)
  deriving Repr

/-- rung's `DEFAULT_MAX_ATTEMPTS`. -/
def maxAttempts : Nat := 3

def Agent.init (budget maxIter : Nat) (grace : Bool := true) : Agent :=
  ⟨.idle, 0, budget, grace, 0, maxIter, 0, ⟨.ref 0, false, 0⟩⟩

/-- Calls still available: under the cap, and budget left or the grace call unspent. -/
def Agent.canCall (s : Agent) : Bool :=
  decide (s.calls < s.maxIter) && (decide (0 < s.budget) || s.grace)

/-- The next call is the last allowed one (rung's `is_last_call`): tools off, text only. -/
def Agent.isFinal (s : Agent) : Bool :=
  decide (s.maxIter ≤ s.calls + 1) || (decide (s.budget = 0) && s.grace)

/-- Budget plus the grace call: what is left to spend. -/
def Agent.spent (s : Agent) : Nat := s.budget + (if s.grace then 1 else 0)

/-- Why no further call is possible. -/
def Agent.noCallKind (s : Agent) : FailureKind :=
  if s.maxIter ≤ s.calls then .maxIterations else .budgetExhausted

/-- Start a new model call (precondition: `canCall`). Spends one unit of budget, or the grace
call when the budget is zero. -/
def Agent.issue (s : Agent) (prompt : Payload) : Agent × List Effect :=
  let r : LlmReq := ⟨prompt, s.isFinal, 0⟩
  ({ s with phase := .awaitLlm, calls := s.calls + 1,
            budget := if 0 < s.budget then s.budget - 1 else s.budget,
            grace := if 0 < s.budget then s.grace else false,
            attempts := maxAttempts, req := r },
   [.callLlm r])

/-- Stop with a failure report to `to`. -/
def Agent.failWith (s : Agent) (k : FailureKind) (to : ActorId) : Agent × List Effect :=
  ({ s with phase := .failed }, [.send to (.failure k)])

/-- Transient failures are retried; the rest end the turn. -/
def ProviderClass.retryable : ProviderClass → Bool
  | .rateLimit | .overloaded | .transport | .timeout => true
  | _ => false

/-- The closed mapping from a provider failure to why the turn stopped. -/
def ProviderClass.kind : ProviderClass → FailureKind
  | .rateLimit | .overloaded | .transport | .timeout | .invalid | .output => .provider
  | .auth => .auth
  | .quota => .quota
  | .config => .config
  | .refused => .contentPolicy
  | .overflow => .overflow

/-- rung's retry schedule, before the runtime's ±20% jitter: exponential from 500 ms capped at
10 s; a provider-requested wait is honoured (capped at 10 s, or 120 s for a rate limit). -/
def jexp (i : Nat) : Nat := min (500 * 2 ^ (min i 8)) 10000

def retryDelay (attemptIdx : Nat) (f : ProviderFailure) : Nat :=
  if f.cls = .rateLimit then min (f.retryAfterMs.getD (jexp attemptIdx)) 120000
  else match f.retryAfterMs with
    | some ms => min ms 10000
    | none => jexp attemptIdx

/-- `continues x` : does reply `x` ask for another model call (e.g. a tool round-trip)? -/
def agentStep (continues : Payload → Bool) (s : Agent) : Event → Agent × List Effect
  | .deliver e =>
    match s.phase with
    | .idle =>
      if ({ s with parent := e.sender } : Agent).canCall then
        ({ s with parent := e.sender } : Agent).issue e.payload
      else ({ s with parent := e.sender } : Agent).failWith s.noCallKind e.sender
    | _ => (s, [])
  | .sys (.llmReply x) =>
    match s.phase with
    | .awaitLlm =>
      if s.req.final || !continues x then ({ s with phase := .done }, [.send s.parent x])
      else if s.canCall then s.issue x
      else s.failWith s.noCallKind s.parent
    | _ => (s, [])
  | .sys (.llmFailed f) =>
    match s.phase with
    | .awaitLlm =>
      if f.cls.retryable && decide (1 < s.attempts) then
        let r := { s.req with delayMs := retryDelay (maxAttempts - s.attempts) f }
        ({ s with attempts := s.attempts - 1, req := r }, [.callLlm r])
      else s.failWith f.cls.kind s.parent
    | _ => (s, [])
  | .sys (.refused _ _) => (s, [])

section
variable (continues : Payload → Bool) (s : Agent) (ev : Event)

/-- One step requests at most one effect. -/
theorem step_at_most_one : ((agentStep continues s ev).2).length ≤ 1 := by
  cases ev with
  | deliver e =>
    simp only [agentStep]; split
    · split <;> simp [Agent.issue, Agent.failWith]
    · simp
  | sys se =>
    cases se <;> simp only [agentStep] <;> (try split) <;> (try split) <;> (try split) <;>
      simp [Agent.issue, Agent.failWith]


/-- Well-formedness: the counters stay within their bounds. -/
def Agent.Wf (s : Agent) : Prop :=
  s.calls ≤ s.maxIter ∧ s.attempts ≤ maxAttempts ∧ (s.phase = .awaitLlm → 1 ≤ s.attempts)

theorem Agent.init_wf (budget maxIter : Nat) (grace : Bool) : (Agent.init budget maxIter grace).Wf := by
  simp [Agent.Wf, Agent.init]

theorem issue_wf {s : Agent} (hc : s.canCall = true) (p : Payload) :
    (s.issue p).1.Wf := by
  simp only [Agent.canCall, Bool.and_eq_true, decide_eq_true_eq] at hc
  simp [Agent.issue, Agent.Wf, maxAttempts]
  omega

/-- The counters stay in bounds across any step. -/
theorem step_wf (hw : s.Wf) : (agentStep continues s ev).1.Wf := by
  obtain ⟨hw1, hw2, hw3⟩ := hw
  have hw : s.Wf := ⟨hw1, hw2, hw3⟩
  cases ev with
  | deliver e =>
    simp only [agentStep]; split
    · split
      · rename_i hc
        exact issue_wf (s := { s with parent := e.sender }) hc _
      · simp [Agent.failWith, Agent.Wf, hw.1, hw.2.1]
    · exact hw
  | sys se =>
    cases se with
    | refused _ _ => exact hw
    | llmReply x =>
      simp only [agentStep]; split
      · split
        · simp [Agent.Wf, hw.1, hw.2.1]
        · split
          · rename_i hc; exact issue_wf hc _
          · simp [Agent.failWith, Agent.Wf, hw.1, hw.2.1]
      · exact hw
    | llmFailed f =>
      simp only [agentStep]; split
      · split
        · rename_i hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          simp [Agent.Wf, hw1]
          omega
        · simp [Agent.failWith, Agent.Wf, hw.1, hw.2.1]
      · exact hw

theorem issue_account (t : Agent) (p : Payload) (hc : t.canCall = true) :
    (t.issue p).1.calls = t.calls + 1 ∧ (t.issue p).1.spent + 1 = t.spent := by
  simp only [Agent.canCall, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  refine ⟨rfl, ?_⟩
  by_cases hb : 0 < t.budget
  · simp only [Agent.issue, Agent.spent, hb, ite_true]
    omega
  · have hg : t.grace = true := by
      rcases hc.2 with h | h
      · exact absurd h hb
      · exact h
    have hb0 : t.budget = 0 := by omega
    simp [Agent.issue, Agent.spent, hg, hb0]

/-- Accounting: either nothing is spent and no call starts, or exactly one call starts and
exactly one unit of budget (or the grace call) is spent. Retries are free. -/
theorem step_account :
    ((agentStep continues s ev).1.calls = s.calls ∧ (agentStep continues s ev).1.spent = s.spent) ∨
    ((agentStep continues s ev).1.calls = s.calls + 1 ∧
      (agentStep continues s ev).1.spent + 1 = s.spent) := by
  cases ev with
  | deliver e =>
    simp only [agentStep]; split
    · split
      · rename_i hc
        right; exact issue_account _ _ hc
      · left; exact ⟨rfl, rfl⟩
    · left; exact ⟨rfl, rfl⟩
  | sys se =>
    cases se with
    | refused _ _ => left; exact ⟨rfl, rfl⟩
    | llmReply x =>
      simp only [agentStep]; split
      · split
        · left; exact ⟨rfl, rfl⟩
        · split
          · rename_i hc; right; exact issue_account _ _ hc
          · left; exact ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩
    | llmFailed f =>
      simp only [agentStep]; split
      · split
        · left; exact ⟨rfl, rfl⟩
        · left; exact ⟨rfl, rfl⟩
      · left; exact ⟨rfl, rfl⟩

/-- A retry consumes an attempt, not a call. -/
theorem retry_step (hp : s.phase = .awaitLlm) (f : ProviderFailure) (hr : f.cls.retryable = true)
    (ha : 1 < s.attempts) :
    (agentStep continues s (.sys (.llmFailed f))).1.attempts + 1 = s.attempts ∧
    (agentStep continues s (.sys (.llmFailed f))).1.calls = s.calls := by
  simp [agentStep, hp, hr, ha]; omega

/-- On the final call the reply ends the turn; the loop never starts another call. -/
theorem final_reply_done (hp : s.phase = .awaitLlm) (hf : s.req.final = true) (x : Payload) :
    agentStep continues s (.sys (.llmReply x)) = ({ s with phase := .done }, [.send s.parent x]) := by
  simp [agentStep, hp, hf]

/-- A non-retryable (or exhausted) provider failure ends the turn with exactly the kind the
closed mapping assigns. -/
theorem failure_reported (hp : s.phase = .awaitLlm) (f : ProviderFailure)
    (hn : ¬ (f.cls.retryable = true ∧ 1 < s.attempts)) :
    agentStep continues s (.sys (.llmFailed f)) = s.failWith f.cls.kind s.parent := by
  have hn' : ¬ ((f.cls.retryable && decide (1 < s.attempts)) = true) := by simpa using hn
  simp [agentStep, hp, hn']

/-- Backoff never exceeds the longest wait the loop honours (120 s, a rate limit's). -/
theorem retryDelay_le (i : Nat) (f : ProviderFailure) : retryDelay i f ≤ 120000 := by
  unfold retryDelay jexp
  split
  · exact Nat.min_le_right _ _
  · split <;> omega

/-- A model call is only ever issued from `idle` on a commission, or from `awaitLlm` on the
outcome of the previous call. So calls never overlap. -/
theorem call_only_when_ready {r : LlmReq} (h : Effect.callLlm r ∈ (agentStep continues s ev).2) :
    (s.phase = .idle ∧ ∃ e, ev = .deliver e) ∨
    (s.phase = .awaitLlm ∧ ((∃ x, ev = .sys (.llmReply x)) ∨ (∃ f, ev = .sys (.llmFailed f)))) := by
  cases ev with
  | deliver e =>
    left
    simp only [agentStep] at h; split at h
    · rename_i hp; exact ⟨hp, e, rfl⟩
    · simp at h
  | sys se =>
    right
    cases se with
    | refused _ _ => simp [agentStep] at h
    | llmFailed f =>
      simp only [agentStep] at h; split at h
      · rename_i hp; exact ⟨hp, Or.inr ⟨f, rfl⟩⟩
      · simp at h
    | llmReply x =>
      simp only [agentStep] at h; split at h
      · rename_i hp; exact ⟨hp, Or.inl ⟨x, rfl⟩⟩
      · simp at h

/-- Issuing a call puts the agent in `awaitLlm`. -/
theorem call_sets_await {r : LlmReq} (h : Effect.callLlm r ∈ (agentStep continues s ev).2) :
    (agentStep continues s ev).1.phase = .awaitLlm := by
  cases ev with
  | deliver e =>
    rcases hph : s.phase with _ | _ | _ | _ <;> simp only [agentStep, hph] at h ⊢ <;>
      first | (simp at h; done) | skip
    by_cases hc : ({ s with parent := e.sender } : Agent).canCall = true <;>
      simp_all [Agent.issue, Agent.failWith]
  | sys se =>
    cases se with
    | refused _ _ => simp [agentStep] at h
    | llmReply x =>
      rcases hph : s.phase with _ | _ | _ | _ <;> simp only [agentStep, hph] at h ⊢ <;>
        first | (simp at h; done) | skip
      all_goals (by_cases hc1 : (s.req.final || !continues x) = true <;>
        by_cases hc2 : s.canCall = true <;> simp_all [Agent.issue, Agent.failWith])
    | llmFailed f =>
      rcases hph : s.phase with _ | _ | _ | _ <;> simp only [agentStep, hph] at h ⊢ <;>
        first | (simp at h; done) | skip
      all_goals (by_cases hr : f.cls.retryable = true ∧ 1 < s.attempts <;>
        simp_all [Agent.failWith])

/-- `done` and `failed` are absorbing. -/
theorem terminal_absorbing (h : s.phase = .done ∨ s.phase = .failed) :
    agentStep continues s ev = (s, []) := by
  rcases h with h | h <;>
  · cases ev with
    | deliver e => simp [agentStep, h]
    | sys se => cases se <;> simp [agentStep, h]

/-- The agent only ever addresses its commissioner. -/
theorem sends_only_to_parent {to : ActorId} {p : Payload}
    (h : Effect.send to p ∈ (agentStep continues s ev).2) :
    to = (agentStep continues s ev).1.parent := by
  cases ev with
  | deliver e =>
    rcases hph : s.phase with _ | _ | _ | _ <;> simp only [agentStep, hph] at h ⊢ <;>
      first | (simp at h; done) | skip
    by_cases hc : ({ s with parent := e.sender } : Agent).canCall = true <;>
      simp_all [Agent.issue, Agent.failWith]
  | sys se =>
    cases se with
    | refused _ _ => simp [agentStep] at h
    | llmReply x =>
      rcases hph : s.phase with _ | _ | _ | _ <;> simp only [agentStep, hph] at h ⊢ <;>
        first | (simp at h; done) | skip
      all_goals (by_cases hc1 : (s.req.final || !continues x) = true <;>
        by_cases hc2 : s.canCall = true <;> simp_all [Agent.issue, Agent.failWith])
    | llmFailed f =>
      rcases hph : s.phase with _ | _ | _ | _ <;> simp only [agentStep, hph] at h ⊢ <;>
        first | (simp at h; done) | skip
      all_goals
        by_cases hr : f.cls.retryable = true ∧ 1 < s.attempts
        · simp [hr] at h
        · simp [hr, Agent.failWith] at h ⊢
          exact h.1

end

/-! Sanity: the spec is not vacuous. -/
example : (agentStep (fun _ => false) (Agent.init 2 5) (.deliver ⟨7, .ref 42⟩)).1.phase = .awaitLlm := by
  decide
example : (agentStep (fun _ => false) (Agent.init 0 5 false) (.deliver ⟨7, .ref 42⟩)).1.phase = .failed := by
  decide

end LungSpec
