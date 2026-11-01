import LungSpec.Actor
/-! # The agent loop (docs/decisions/0001-direction.md)

A single agent as a pure total `step`. There is **no iteration cap**: the loop is bounded by a
token-denominated *budget* that every model reply must consume (at least one unit), plus a
one-shot grace call, a final text-only call once the budget is down to its reserve, bounded
retry of transient provider failures, and a closed failure taxonomy. Termination follows from
the budget, not from a count. (Progress requirements and wall-clock bounds are separate
mechanisms; see docs/studies/loop-coverage.md.) Locked specification.
-/
set_option linter.unusedSimpArgs false

namespace LungSpec

inductive Phase where
  | idle | awaitLlm | done | failed
  deriving DecidableEq, Repr

/-- Admission (decision 0002): a user block is admitted only if its size is within the cap. -/
def Block.admitted (cap : Nat) : Block → Prop
  | .user _ p => p.size ≤ cap
  | .assistant _ => True

structure Agent where
  phase    : Phase
  parent   : ActorId    -- who commissioned us; the only actor we address unprompted
  budget   : Nat        -- budget units (tokens) left
  reserve  : Nat        -- at or below this the next call is the final text-only call
  grace    : Bool       -- the one-shot call allowed when the budget is spent
  attempts : Nat        -- attempts left for the call in flight
  req      : LlmReq     -- the call in flight (kept so it can be retried)
  admitCap : Nat        -- largest input block this agent admits to its context
  ctx      : List Block -- the context: append-only, every block immutable once added
  pending  : List Block -- admitted inputs that arrived mid-run, delivered at the next turn boundary
  deriving Repr

/-- rung's `DEFAULT_MAX_ATTEMPTS`. -/
def maxAttempts : Nat := 3

def Agent.init (budget reserve admitCap : Nat) (grace : Bool := true) : Agent :=
  ⟨.idle, 0, budget, reserve, grace, 0, ⟨[], false, 0⟩, admitCap, [], []⟩

/-- A call is allowed while budget remains or the grace call is unspent. -/
def Agent.canCall (s : Agent) : Bool := decide (0 < s.budget) || s.grace

/-- The next call is the last: tools off, text only. -/
def Agent.isFinal (s : Agent) : Bool := decide (s.budget ≤ s.reserve)

/-- Budget plus the grace call: what is left to spend. -/
def Agent.spent (s : Agent) : Nat := s.budget + (if s.grace then 1 else 0)

/-- Start a new model call over the current context (precondition: `canCall`). A call at zero
budget spends the grace call. -/
def Agent.issue (s : Agent) : Agent × List Effect :=
  let r : LlmReq := ⟨s.ctx, s.isFinal, 0⟩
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
  | .interrupted => .interrupted

/-- rung's retry schedule, before the runtime's ±20% jitter: exponential from 500 ms capped at
10 s; a provider-requested wait is honoured (capped at 10 s, or 120 s for a rate limit). -/
def jexp (i : Nat) : Nat := min (500 * 2 ^ (min i 8)) 10000

def retryDelay (attemptIdx : Nat) (f : ProviderFailure) : Nat :=
  if f.cls = .rateLimit then min (f.retryAfterMs.getD (jexp attemptIdx)) 120000
  else match f.retryAfterMs with
    | some ms => min ms 10000
    | none => jexp attemptIdx

/-- `continues x` : does reply `x` ask for another model call (e.g. a tool round-trip)?

Input that arrives while a call is in flight is **buffered** (`pending`) and delivered at the next
turn boundary; it is never dropped. When the model would stop but input is waiting, the loop
continues with that input instead of stopping. -/
def agentStep (continues : Payload → Bool) (s : Agent) : Event → Agent × List Effect
  | .deliver e =>
    match s.phase with
    | .idle =>
      let s0 : Agent := { s with parent := e.sender }
      if e.payload.size ≤ s.admitCap then
        let s1 : Agent := { s0 with ctx := s0.ctx ++ [.user e.sender e.payload] }
        if s1.canCall then s1.issue else s1.failWith .budgetExhausted e.sender
      else s0.failWith .oversized e.sender
    | .awaitLlm =>
      if e.payload.size ≤ s.admitCap then
        ({ s with pending := s.pending ++ [.user e.sender e.payload] }, [])
      else (s, [.send e.sender (.failure .oversized)])
    | _ => (s, [.send e.sender (.failure .notAccepting)])
  | .sys (.llmReply x u) =>
    match s.phase with
    | .awaitLlm =>
      let s2 : Agent := { s.charge u with ctx := (s.charge u).ctx ++ [.assistant x] }
      if s.req.final then ({ s2 with phase := .done }, [.send s.parent x])
      else if !continues x && s2.pending.isEmpty then ({ s2 with phase := .done }, [.send s.parent x])
      else
        let s3 : Agent := { s2 with ctx := s2.ctx ++ s2.pending, pending := [] }
        if s3.canCall then s3.issue else s3.failWith .budgetExhausted s.parent
    | _ => (s, [])
  | .sys (.llmFailed f) =>
    match s.phase with
    | .awaitLlm =>
      if f.cls.retryable && decide (1 < s.attempts) then
        let r := { s.req with delayMs := retryDelay (maxAttempts - s.attempts) f }
        ({ s with attempts := s.attempts - 1, req := r }, [.callLlm r])
      else s.failWith f.cls.kind s.parent
    | _ => (s, [])
  | .sys (.refused _ _ _) => (s, [])

theorem issue_spent_le (t : Agent) : t.issue.1.spent ≤ t.spent := by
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
    simp only [agentStep]
    repeat' split
    all_goals simp [Agent.issue, Agent.failWith]
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals simp [Agent.issue, Agent.failWith]

/-- Well-formedness: attempt counters in bounds; a non-final call in flight means budget above the
reserve (nothing is debited until its reply); the call in flight was issued over a prefix of the
context; every block in context or pending was admitted. -/
def Agent.Wf (s : Agent) : Prop :=
  s.attempts ≤ maxAttempts ∧ (s.phase = .awaitLlm → 1 ≤ s.attempts) ∧
  (s.phase = .awaitLlm → s.req.final = false → s.reserve < s.budget) ∧
  (s.phase = .awaitLlm → s.req.context <+: s.ctx) ∧
  (∀ b ∈ s.ctx ++ s.pending, b.admitted s.admitCap)

theorem Agent.init_wf (budget reserve admitCap : Nat) (grace : Bool) :
    (Agent.init budget reserve admitCap grace).Wf := by
  simp [Agent.Wf, Agent.init]

theorem issue_wf {t : Agent} (h : ∀ b ∈ t.ctx ++ t.pending, b.admitted t.admitCap) : t.issue.1.Wf := by
  simp only [Agent.issue, Agent.Wf, maxAttempts, Agent.isFinal]
  refine ⟨by omega, by omega, ?_, by simp, h⟩
  intro _ hf
  simp only [decide_eq_false_iff_not] at hf
  omega

/-- The invariant holds across any step. -/
theorem step_wf (hw : s.Wf) : (agentStep continues s ev).1.Wf := by
  obtain ⟨hw1, hw2, hw3, hw4, hw5⟩ := hw
  have hmax : maxAttempts = 3 := rfl
  simp only [Block.admitted] at hw5
  simp only [hmax] at hw1
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals (simp_all [Agent.Wf, Agent.issue, Agent.failWith, maxAttempts, Agent.isFinal, Block.admitted])
    all_goals grind
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals (simp only [Agent.Wf, Agent.issue, Agent.failWith, Agent.charge, maxAttempts, Agent.isFinal, Block.admitted])
    all_goals grind

/-- Spending never increases. -/
theorem step_spent_le : (agentStep continues s ev).1.spent ≤ s.spent := by
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals simp only [Agent.spent, Agent.issue, Agent.failWith]
    all_goals grind
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals simp only [Agent.spent, Agent.issue, Agent.failWith, Agent.charge]
    all_goals grind

/-- **Termination.** Every call the loop issues after the first (one started by a reply, not by
a commission) strictly decreases what is left to spend. So the number of such calls is at most
the initial budget plus the grace call: a finite budget bounds the loop with no iteration count. -/
theorem loop_call_spends {x : Payload} {u : Nat} {r : LlmReq} (hp : s.phase = .awaitLlm)
    (hw : s.Wf) (h : Effect.callLlm r ∈ (agentStep continues s (.sys (.llmReply x u))).2) :
    (agentStep continues s (.sys (.llmReply x u))).1.spent < s.spent := by
  obtain ⟨_, _, hw3, _, _⟩ := hw
  revert h
  simp only [agentStep, hp]
  repeat' split
  all_goals intro h
  all_goals first | (simp [Agent.failWith] at h; done) | skip
  all_goals first | (simp at h; done) | skip
  all_goals simp only [Agent.spent, Agent.issue, Agent.charge]
  all_goals grind

/-- A retry consumes an attempt, not budget. -/
theorem retry_step (hp : s.phase = .awaitLlm) (f : ProviderFailure) (hr : f.cls.retryable = true)
    (ha : 1 < s.attempts) :
    (agentStep continues s (.sys (.llmFailed f))).1.attempts + 1 = s.attempts ∧
    (agentStep continues s (.sys (.llmFailed f))).1.budget = s.budget := by
  simp [agentStep, hp, hr, ha]; omega

/-- On the final call the reply ends the turn; the loop never starts another. -/
theorem final_reply_done (hp : s.phase = .awaitLlm) (hf : s.req.final = true) (x : Payload) (u : Nat) :
    (agentStep continues s (.sys (.llmReply x u))).1.phase = .done ∧
    (agentStep continues s (.sys (.llmReply x u))).2 = [.send s.parent x] := by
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
    revert h
    simp only [agentStep]
    repeat' split
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals exact ⟨by grind, e, rfl⟩
  | sys se =>
    right
    cases se with
    | refused _ _ _ => simp [agentStep] at h
    | llmFailed f =>
      revert h
      simp only [agentStep]
      repeat' split
      all_goals intro h
      all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
      all_goals exact ⟨by grind, Or.inr ⟨f, rfl⟩⟩
    | llmReply x u =>
      revert h
      simp only [agentStep]
      repeat' split
      all_goals intro h
      all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
      all_goals first | (simp at h; done) | skip
      all_goals exact ⟨by grind, Or.inl ⟨x, u, rfl⟩⟩

/-- Issuing a call puts the agent in `awaitLlm`. -/
theorem call_sets_await {r : LlmReq} (h : Effect.callLlm r ∈ (agentStep continues s ev).2) :
    (agentStep continues s ev).1.phase = .awaitLlm := by
  revert h
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals (simp [Agent.issue]; try grind)
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals first | (simp at h; done) | skip
    all_goals (simp [Agent.issue]; try grind)

/-- `done` and `failed` take no further turn: the agent state is unchanged. -/
theorem terminal_absorbing (h : s.phase = .done ∨ s.phase = .failed) :
    (agentStep continues s ev).1 = s := by
  rcases h with h | h <;>
  · cases ev with
    | deliver e => simp [agentStep, h]
    | sys se => cases se <;> simp [agentStep, h]

/-- The agent addresses its commissioner, or tells a sender its input was not accepted. -/
theorem sends_only_to_parent_or_sender {to : ActorId} {p : Payload}
    (h : Effect.send to p ∈ (agentStep continues s ev).2) :
    to = (agentStep continues s ev).1.parent ∨ ∃ e, ev = .deliver e ∧ to = e.sender := by
  revert h
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals simp_all [Agent.failWith]
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals first | (simp at h; done) | skip
    all_goals simp_all [Agent.failWith, Agent.charge]

/-- The context is append-only: a step only ever extends it (no block is changed or removed). -/
theorem step_ctx_extends : s.ctx <+: (agentStep continues s ev).1.ctx := by
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals simp [Agent.issue, Agent.failWith]
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals simp [Agent.issue, Agent.failWith, Agent.charge]

/-- **Prefix invariant for requests (decision 0002).** Every model call the loop issues extends the
previous request's context: same blocks, same bytes, in the same order, then more. (A retry
reissues exactly the same context.) Nothing in this spec edits an earlier block; compaction, the
only sanctioned break, does not exist yet and will arrive as an explicit event. -/
theorem request_extends (hw : s.Wf) (hp : s.phase = .awaitLlm) {r : LlmReq}
    (h : Effect.callLlm r ∈ (agentStep continues s ev).2) :
    s.req.context <+: r.context := by
  obtain ⟨_, _, _, hw4, _⟩ := hw
  have hpre := hw4 hp
  revert h
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals first | (simp at h; done) | skip
    all_goals grind
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals first | (simp at h; done) | skip
    all_goals (simp [Agent.issue] at h; subst h)
    all_goals first | exact List.prefix_refl _ | exact hpre.trans (by simp [Agent.charge]) | (simp [Agent.charge]; exact hpre.trans (by simp))

/-- **No input is lost.** A delivered envelope ends up in the context, in the pending buffer, or
is explicitly refused to its sender with a typed reason. -/
theorem deliver_accounted (e : Envelope) :
    Block.user e.sender e.payload ∈ (agentStep continues s (.deliver e)).1.ctx ∨
    Block.user e.sender e.payload ∈ (agentStep continues s (.deliver e)).1.pending ∨
    Effect.send e.sender (.failure .oversized) ∈ (agentStep continues s (.deliver e)).2 ∨
    Effect.send e.sender (.failure .notAccepting) ∈ (agentStep continues s (.deliver e)).2 := by
  simp only [agentStep]
  repeat' split
  all_goals simp [Agent.issue, Agent.failWith]

/-- Buffered input is never discarded: it moves to the context or stays pending. -/
theorem pending_kept {b : Block} (hb : b ∈ s.pending) :
    b ∈ (agentStep continues s ev).1.ctx ∨ b ∈ (agentStep continues s ev).1.pending := by
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals simp [Agent.issue, Agent.failWith, hb]
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals simp [Agent.issue, Agent.failWith, Agent.charge, hb]

end

/-! Sanity: the spec is not vacuous. -/
example : (agentStep (fun _ => false) (Agent.init 100 10 50) (.deliver ⟨7, .ref 42 5⟩)).1.phase = .awaitLlm := by
  decide
example : (agentStep (fun _ => false) (Agent.init 100 10 50) (.deliver ⟨7, .ref 42 500⟩)).1.phase = .failed := by
  decide
example : (agentStep (fun _ => false) (Agent.init 0 0 50 false) (.deliver ⟨7, .ref 42 5⟩)).1.phase = .failed := by
  decide

end LungSpec
