import LungSpec.Actor
/-! # The agent loop (docs/decisions/0001-direction.md)

A single agent as a pure total `step`. There is **no iteration cap**: the loop is bounded by a
token-denominated *budget* that every model reply must consume (at least one unit), plus a
one-shot grace call, a final text-only call once the budget is down to its reserve, bounded
retry of transient provider failures, and a closed failure taxonomy. Termination follows from
the budget, not from a count. (Progress requirements and wall-clock bounds are separate
mechanisms; see docs/studies/loop-coverage.md.) Locked specification.
-/
namespace LungSpec

inductive Phase where
  | idle | awaitLlm | done | failed
  deriving DecidableEq, Repr

structure Agent where
  phase    : Phase
  parent   : ActorId   -- who commissioned us; the only actor we ever address
  budget   : Nat       -- budget units (tokens) left
  reserve  : Nat       -- at or below this the next call is the final text-only call
  grace    : Bool      -- the one-shot call allowed when the budget is spent
  attempts : Nat       -- attempts left for the call in flight
  req      : LlmReq    -- the call in flight (kept so it can be retried)
  deriving Repr

/-- rung's `DEFAULT_MAX_ATTEMPTS`. -/
def maxAttempts : Nat := 3

def Agent.init (budget reserve : Nat) (grace : Bool := true) : Agent :=
  ⟨.idle, 0, budget, reserve, grace, 0, ⟨.ref 0, false, 0⟩⟩

/-- A call is allowed while budget remains or the grace call is unspent. -/
def Agent.canCall (s : Agent) : Bool := decide (0 < s.budget) || s.grace

/-- The next call is the last: tools off, text only. -/
def Agent.isFinal (s : Agent) : Bool := decide (s.budget ≤ s.reserve)

/-- Budget plus the grace call: what is left to spend. -/
def Agent.spent (s : Agent) : Nat := s.budget + (if s.grace then 1 else 0)

/-- Why no further call is possible. -/
def Agent.noCallKind (_ : Agent) : FailureKind := .budgetExhausted

/-- Start a new model call (precondition: `canCall`). A call at zero budget spends the grace call. -/
def Agent.issue (s : Agent) (prompt : Payload) : Agent × List Effect :=
  let r : LlmReq := ⟨prompt, s.isFinal, 0⟩
  ({ s with phase := .awaitLlm, grace := if 0 < s.budget then s.grace else false,
            attempts := maxAttempts, req := r },
   [.callLlm r])

/-- Charge a reply: at least one unit, whatever it reported, so budget strictly falls. -/
def Agent.charge (s : Agent) (usage : Nat) : Agent :=
  { s with budget := s.budget - max 1 usage }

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
  | .sys (.llmReply x u) =>
    match s.phase with
    | .awaitLlm =>
      if s.req.final || !continues x then ({ s.charge u with phase := .done }, [.send s.parent x])
      else if (s.charge u).canCall then (s.charge u).issue x
      else (s.charge u).failWith s.noCallKind s.parent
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

theorem issue_spent_le (t : Agent) (p : Payload) : (t.issue p).1.spent ≤ t.spent := by
  by_cases hg : t.grace = true <;> by_cases hb : 0 < t.budget <;>
    simp [Agent.issue, Agent.spent, hg, hb]

theorem charge_spent_le (t : Agent) (u : Nat) : (t.charge u).spent ≤ t.spent := by
  by_cases hg : t.grace = true <;> simp [Agent.charge, Agent.spent, hg] <;> omega

theorem charge_spent_lt (t : Agent) (u : Nat) (hb : 0 < t.budget) :
    (t.charge u).spent < t.spent := by
  by_cases hg : t.grace = true <;> simp [Agent.charge, Agent.spent, hg] <;> omega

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

/-- Well-formedness: attempt counters in bounds, and a non-final call in flight means budget
above the reserve (nothing is debited until its reply). -/
def Agent.Wf (s : Agent) : Prop :=
  s.attempts ≤ maxAttempts ∧ (s.phase = .awaitLlm → 1 ≤ s.attempts) ∧
  (s.phase = .awaitLlm → s.req.final = false → s.reserve < s.budget)

theorem Agent.init_wf (budget reserve : Nat) (grace : Bool) :
    (Agent.init budget reserve grace).Wf := by
  simp [Agent.Wf, Agent.init]

theorem issue_wf {t : Agent} (p : Payload) : (t.issue p).1.Wf := by
  simp only [Agent.issue, Agent.Wf, maxAttempts, Agent.isFinal]
  refine ⟨by omega, by omega, ?_⟩
  intro _ h
  simp only [decide_eq_false_iff_not] at h
  omega

/-- The invariant holds across any step. -/
theorem step_wf (hw : s.Wf) : (agentStep continues s ev).1.Wf := by
  obtain ⟨hw1, hw2, hw3⟩ := hw
  cases ev with
  | deliver e =>
    simp only [agentStep]; split
    · split
      · exact issue_wf _
      · simp [Agent.failWith, Agent.Wf, hw1]
    · exact ⟨hw1, hw2, hw3⟩
  | sys se =>
    cases se with
    | refused _ _ => exact ⟨hw1, hw2, hw3⟩
    | llmReply x u =>
      simp only [agentStep]; split
      · split
        · simp [Agent.Wf, Agent.charge, hw1]
        · split
          · exact issue_wf _
          · simp [Agent.failWith, Agent.Wf, Agent.charge, hw1]
      · exact ⟨hw1, hw2, hw3⟩
    | llmFailed f =>
      simp only [agentStep]; split
      · rename_i hp
        split
        · rename_i hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          exact ⟨(by show s.attempts - 1 ≤ maxAttempts; omega),
            (by intro _; show 1 ≤ s.attempts - 1; omega),
            (by intro _ hf; exact hw3 hp hf)⟩
        · simp [Agent.failWith, Agent.Wf, hw1]
      · exact ⟨hw1, hw2, hw3⟩

/-- Spending never increases. -/
theorem step_spent_le : (agentStep continues s ev).1.spent ≤ s.spent := by
  cases ev with
  | deliver e =>
    simp only [agentStep]; split
    · split
      · exact issue_spent_le _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  | sys se =>
    cases se with
    | refused _ _ => exact Nat.le_refl _
    | llmReply x u =>
      simp only [agentStep]; split
      · split
        · exact charge_spent_le _ _
        · split
          · exact Nat.le_trans (issue_spent_le _ _) (charge_spent_le _ _)
          · exact charge_spent_le _ _
      · exact Nat.le_refl _
    | llmFailed f =>
      simp only [agentStep]; split
      · split
        · exact Nat.le_refl _
        · exact Nat.le_refl _
      · exact Nat.le_refl _

/-- **Termination.** Every call the loop issues after the first (one started by a reply, not by
a commission) strictly decreases what is left to spend. So the number of such calls is at most
the initial budget plus the grace call: a finite budget bounds the loop with no iteration count. -/
theorem loop_call_spends {x : Payload} {u : Nat} {r : LlmReq} (hp : s.phase = .awaitLlm)
    (hw : s.Wf) (h : Effect.callLlm r ∈ (agentStep continues s (.sys (.llmReply x u))).2) :
    (agentStep continues s (.sys (.llmReply x u))).1.spent < s.spent := by
  obtain ⟨_, _, hw3⟩ := hw
  simp only [agentStep, hp] at h ⊢
  by_cases hc1 : (s.req.final || !continues x) = true
  · simp [hc1] at h
  · by_cases hc2 : (s.charge u).canCall = true
    · have hc1' : s.req.final = false ∧ continues x = true := by simpa using hc1
      have hf : s.req.final = false := hc1'.1
      have hres := hw3 hp hf
      have hb : 0 < s.budget := by omega
      simp only [hc1, hc2, ite_true]
      exact Nat.lt_of_le_of_lt (issue_spent_le _ _) (charge_spent_lt s u hb)
    · simp [hc1, hc2, Agent.failWith] at h

/-- A retry consumes an attempt, not budget. -/
theorem retry_step (hp : s.phase = .awaitLlm) (f : ProviderFailure) (hr : f.cls.retryable = true)
    (ha : 1 < s.attempts) :
    (agentStep continues s (.sys (.llmFailed f))).1.attempts + 1 = s.attempts ∧
    (agentStep continues s (.sys (.llmFailed f))).1.budget = s.budget := by
  simp [agentStep, hp, hr, ha]; omega

/-- On the final call the reply ends the turn; the loop never starts another. -/
theorem final_reply_done (hp : s.phase = .awaitLlm) (hf : s.req.final = true) (x : Payload) (u : Nat) :
    agentStep continues s (.sys (.llmReply x u)) =
      ({ s.charge u with phase := .done }, [.send s.parent x]) := by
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
    (s.phase = .awaitLlm ∧
      ((∃ x u, ev = .sys (.llmReply x u)) ∨ (∃ f, ev = .sys (.llmFailed f)))) := by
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
    | llmReply x u =>
      simp only [agentStep] at h; split at h
      · rename_i hp; exact ⟨hp, Or.inl ⟨x, u, rfl⟩⟩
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
    | llmReply x u =>
      rcases hph : s.phase with _ | _ | _ | _ <;> simp only [agentStep, hph] at h ⊢ <;>
        first | (simp at h; done) | skip
      all_goals (by_cases hc1 : (s.req.final || !continues x) = true <;>
        by_cases hc2 : (s.charge u).canCall = true <;>
        simp_all [Agent.issue, Agent.failWith, Agent.charge])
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
    | llmReply x u =>
      rcases hph : s.phase with _ | _ | _ | _ <;> simp only [agentStep, hph] at h ⊢ <;>
        first | (simp at h; done) | skip
      all_goals (by_cases hc1 : (s.req.final || !continues x) = true <;>
        by_cases hc2 : (s.charge u).canCall = true <;>
        simp_all [Agent.issue, Agent.failWith, Agent.charge])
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
example : (agentStep (fun _ => false) (Agent.init 100 10) (.deliver ⟨7, .ref 42⟩)).1.phase = .awaitLlm := by
  decide
example : (agentStep (fun _ => false) (Agent.init 0 0 false) (.deliver ⟨7, .ref 42⟩)).1.phase = .failed := by
  decide

end LungSpec
