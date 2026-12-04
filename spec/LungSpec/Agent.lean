import LungSpec.Actor
import LungSpec.Context
import LungSpec.FollowSpill
/-! # The agent loop (docs/decisions/0001-direction.md)

A single agent as a pure total `step`. There is **no iteration cap**: the loop is bounded by a
token-denominated *budget* that every model reply must consume (at least one unit), plus a
one-shot grace call, a final text-only call once the budget is down to its reserve, bounded
retry of transient provider failures, and a closed failure taxonomy. Termination follows from
the budget, not from a count. (Progress requirements and wall-clock bounds are separate
mechanisms; see docs/studies/loop-coverage.md.)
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
  | .elided _ _ => True

structure Agent where
  phase    : Phase
  parent   : ActorId    -- who commissioned us; the only actor we address unprompted
  budget   : Nat        -- budget units (tokens) left
  reserve  : Nat        -- at or below this the next call is the final text-only call
  grace    : Bool       -- the one-shot call allowed when the budget is spent
  attempts : Nat        -- attempts left for the call in flight
  req      : LlmReq     -- the call in flight (kept so it can be retried)
  admitCap : Nat        -- largest input block this agent admits to its context
  limit    : Nat        -- largest prompt (tokens) a request may carry
  ctx      : List Block -- the context: append-only, except elision (which raises `epoch`)
  epoch    : Nat        -- cache epoch: the number of times the context was elided
  cancelled : Bool      -- a cancel arrived while a call was in flight: no further call; end `interrupted`
  pending  : List Block -- steers: admitted inputs from the commissioner that arrived mid-run,
                        -- delivered at the next turn boundary
  follow   : FollowSpill.Queue Block -- follow-ups: admitted inputs from anyone else that arrived mid-run,
                        -- delivered only when the agent would otherwise stop; hot buffer + journal-handle spill
  bySummary : Bool      -- compaction strategy: neutral summary (true) or self handoff (false)
  deriving Repr

/-- Follow-up journal handles are resolved against the in-memory block payload (`e.payload.handle`)
when replayed/drained; in the pure `Agent` model, spilled handles carry the spilled follow-up's
`Block.user` via `followSpill` or `toList` (empty placeholder when no external store is passed). -/
abbrev Agent.followResolve (_h : FollowSpill.Handle) : Block := .elided true 0

/-- The follow-ups held, oldest first (in-memory hot prefix + resolved spilled handles). -/
abbrev Agent.later (s : Agent) : List Block := s.follow.toList Agent.followResolve

/-- All follow-ups held in memory and spilled, when `resolve` maps spilled handles to their blocks. -/
abbrev Agent.laterWith (s : Agent) (resolve : FollowSpill.Handle → Block) : List Block :=
  s.follow.toList resolve

@[simp] theorem follow_drain_later (q : FollowSpill.Queue Block) :
    q.drain.2.toList Agent.followResolve = [] := by
  simp [FollowSpill.Queue.drain, FollowSpill.Queue.toList, FollowSpill.Queue.empty]

theorem follow_enqueue_mem (q : FollowSpill.Queue Block) (x : Block) (h : FollowSpill.Handle)
    {b : Block} (hb : b ∈ q.toList Agent.followResolve) :
    b ∈ (q.enqueue x h).1.toList Agent.followResolve := by
  unfold FollowSpill.Queue.toList at hb ⊢
  unfold FollowSpill.Queue.enqueue
  split
  · simp only [List.mem_append] at hb ⊢; rcases hb with hb | hb; exact Or.inl (Or.inl hb); exact Or.inr hb
  · simp only [List.mem_append, List.map_append] at hb ⊢; rcases hb with hb | hb; exact Or.inl hb; exact Or.inr (Or.inl hb)

theorem follow_enqueue_admitted (q : FollowSpill.Queue Block) (x : Block) (h : FollowSpill.Handle) (cap : Nat)
    (hx : x.admitted cap) (hq : ∀ b ∈ q.toList Agent.followResolve, b.admitted cap) :
    ∀ b ∈ (q.enqueue x h).1.toList Agent.followResolve, b.admitted cap := by
  intro b hb
  unfold FollowSpill.Queue.enqueue FollowSpill.Queue.toList at hb
  split at hb
  · simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (hb | rfl) | hb
    · exact hq b (by simp [FollowSpill.Queue.toList, hb])
    · exact hx
    · exact hq b (by simp [FollowSpill.Queue.toList, hb])
  · simp only [List.mem_append, List.map_append, List.map_cons, List.map_nil, List.mem_singleton] at hb
    rcases hb with hb | hb | rfl
    · exact hq b (by simp [FollowSpill.Queue.toList, hb])
    · exact hq b (by simp [FollowSpill.Queue.toList, hb])
    · simp [Block.admitted]

/-- Pacing ceiling for the legacy `attempts` countdown (`3` retries). In `LungSpec.RetryPace`
(caps audit slice 8a, C10), transient-failure retries are unbounded and `attemptIdx` is pacing
data only. -/
def maxAttempts : Nat := 3

/-- Pacing index for retry backoff (`RetryPace`): how many retries have been taken for the call
in flight (`0` on initial issue, advancing by `1` on each retry). -/
abbrev Agent.paceIdx (s : Agent) : Nat := maxAttempts - s.attempts

/-- Pacing-index bound for the retry schedule: `s.attempts ≤ maxAttempts`, equivalently
`s.attempts + s.paceIdx = maxAttempts` so `s.paceIdx` stays aligned with the countdown.
(`RetryPace` drops the `maxAttempts` ceiling and treats `attemptIdx` as unbounded pacing data.) -/
abbrev Agent.paceBounded (s : Agent) : Prop := s.attempts ≤ maxAttempts

def Agent.init (budget reserve admitCap limit followCap : Nat) (grace : Bool := true) (bySummary : Bool := false) : Agent :=
  ⟨.idle, 0, budget, reserve, grace, 0, ⟨[], false, 0, 0, false, false⟩, admitCap, limit, [], 0, false, [], FollowSpill.Queue.empty followCap, bySummary⟩

/-- A call is allowed while budget remains or the grace call is unspent. -/
def Agent.canCall (s : Agent) : Bool := decide (0 < s.budget) || s.grace

/-- The next call is the last: tools off, text only. -/
def Agent.isFinal (s : Agent) : Bool := decide (s.budget ≤ s.reserve)

/-- Budget plus the grace call: what is left to spend. -/
def Agent.spent (s : Agent) : Nat := s.budget + (if s.grace then 1 else 0)

/-- Stop with a failure report to `to`. -/
def Agent.failWith (s : Agent) (k : FailureKind) (to : ActorId) : Agent × List Effect :=
  ({ s with phase := .failed }, [.send to (.failure k)])

/-- The context after fitting: within the working budget (half of the limit) it is as it is; past it the old bulky blocks are elided (`elideOld`: the pinned library's decision), keeping the first block
and the latest `keepTurns` turns; past the limit itself (the provider refused a prompt and the agent lowered its limit, or a few huge turns) only the latest turn is kept. -/
def Agent.fitCtx (s : Agent) : List Block :=
  if ctxSize s.ctx ≤ Policy.elideAtOf s.limit then s.ctx
  else elideOld (if ctxSize s.ctx ≤ s.limit then VbmContext.keepTurns else 1) s.ctx

/-- Keep the working context within its budget by eliding the old bulky blocks, in one batch (`fitCtx`). The limit is a fixed number, the model's window only a ceiling over it. Raises `epoch` exactly
when something was elided (an explicit cache break); a context within the budget is returned untouched. -/
def Agent.fit (s : Agent) : Agent :=
  { s with ctx := s.fitCtx, epoch := s.epoch + (if s.fitCtx = s.ctx then 0 else 1) }

@[simp] theorem fit_phase (t : Agent) : t.fit.phase = t.phase := rfl
@[simp] theorem fit_parent (t : Agent) : t.fit.parent = t.parent := rfl
@[simp] theorem fit_budget (t : Agent) : t.fit.budget = t.budget := rfl
@[simp] theorem fit_reserve (t : Agent) : t.fit.reserve = t.reserve := rfl
@[simp] theorem fit_grace (t : Agent) : t.fit.grace = t.grace := rfl
@[simp] theorem fit_attempts (t : Agent) : t.fit.attempts = t.attempts := rfl
@[simp] theorem fit_req (t : Agent) : t.fit.req = t.req := rfl
@[simp] theorem fit_admitCap (t : Agent) : t.fit.admitCap = t.admitCap := rfl
@[simp] theorem fit_limit (t : Agent) : t.fit.limit = t.limit := rfl
@[simp] theorem fit_cancelled (t : Agent) : t.fit.cancelled = t.cancelled := rfl
@[simp] theorem fit_pending (t : Agent) : t.fit.pending = t.pending := rfl
@[simp] theorem fit_follow (t : Agent) : t.fit.follow = t.follow := rfl


/-- Fitting either leaves the context exactly as it was (no epoch change) or raises the epoch by one:
a cache break is never silent. -/
theorem fit_unchanged_or_break (t : Agent) :
    (t.fit.ctx = t.ctx ∧ t.fit.epoch = t.epoch) ∨ t.fit.epoch = t.epoch + 1 := by
  unfold Agent.fit
  by_cases h : t.fitCtx = t.ctx
  · left; simp [h]
  · right; simp [h]

theorem fit_prefix_or_epoch (t : Agent) : t.ctx <+: t.fit.ctx ∨ t.epoch < t.fit.epoch := by
  rcases fit_unchanged_or_break t with ⟨h1, _⟩ | h
  · left; rw [h1]; exact List.prefix_refl _
  · right; omega

/-- A prefix of the context survives fitting, or the epoch rises (the explicit break). -/
theorem fit_ctx' (t : Agent) (c0 : List Block) (e0 : Nat) (hc : c0 <+: t.ctx) (he : e0 ≤ t.epoch) :
    c0 <+: t.fit.ctx ∨ e0 < t.fit.epoch := by
  rcases fit_unchanged_or_break t with ⟨h1, _⟩ | h
  · left; rw [h1]; exact hc
  · right; omega

/-- Nothing in the context vanishes when fitting: the block survives or a placeholder stands in. -/
theorem fit_keep (t : Agent) {b : Block} (hb : b ∈ t.ctx) :
    b ∈ t.fit.ctx ∨ ∃ u h, Block.elided u h ∈ t.fit.ctx := by
  unfold Agent.fit
  dsimp only
  unfold Agent.fitCtx
  split
  · exact Or.inl hb
  · exact elideOld_keep hb

theorem fit_keep_or (t : Agent) (b : Block) (hb : b ∈ t.ctx) (P : Prop) :
    b ∈ t.fit.ctx ∨ (∃ u h, Block.elided u h ∈ t.fit.ctx) ∨ P := by
  rcases fit_keep t hb with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- A context within the working budget is left exactly as it is: fitting never causes a needless break. -/
theorem fit_noop {t : Agent} (h : ctxSize t.ctx ≤ Policy.elideAtOf t.limit) : t.fit = t := by
  simp [Agent.fit, Agent.fitCtx, h]

/-- Start a new model call over the current context (precondition: `canCall`). The context is first
fitted to the working budget (an explicit, counted cache break when anything is elided). If what is left
(the commission and the latest turns are never elided) is still past three quarters of the limit, a handoff
is asked for instead of a turn; a request over the model's window itself is refused by the runtime as an
`overflow` failure (`Reply.intake`), the window being the hard ceiling. A call at zero budget spends the grace call. -/
def Agent.issue (s : Agent) : Agent × List Effect :=
  let f := s.fit
  -- past the high-water mark (3/4 of the limit; the headroom holds the handoff instruction and note),
  -- with more than a handoff's worth of blocks, and only if a handoff can actually shrink it (hysteresis:
  -- the largest rebased context is the commission, a note of an eighth and a tail of a quarter of the
  -- limit): ask for a handoff instead of a turn
  let r : LlmReq := ⟨f.ctx, f.isFinal, 0, f.epoch, decide (f.limit * 3 / 4 < ctxSize f.ctx ∧ 2 < f.ctx.length ∧ f.isFinal = false ∧
      ctxSize (f.ctx.take 1) + f.limit / 8 + f.limit / 4 < ctxSize f.ctx), f.bySummary⟩
  ({ f with phase := .awaitLlm, grace := if 0 < f.budget then f.grace else false,
            attempts := maxAttempts, req := r },
   [.callLlm r])

/-- Charge a reply: at least one unit, whatever it reported, so budget strictly falls. -/
def Agent.charge (s : Agent) (usage : Nat) : Agent :=
  { s with budget := s.budget - max 1 usage }

/-- The model would stop and no steer is waiting. (A named predicate: keeps proofs about the
step from unfolding a compound boolean.) -/
def Agent.wouldStop (s : Agent) (continues : Payload → Bool) (x : Payload) : Bool :=
  !continues x && s.pending.isEmpty

/-- Transient failures are retried; the rest end the turn. -/
def ProviderClass.retryable : ProviderClass → Bool
  | .rateLimit | .overloaded | .transport | .timeout | .output => true   -- empty or malformed output is transient
  | _ => false

/-- The attempts a failed call must still have for it to be retried: a route that did not answer (`timeout`) is asked once more, never twice (a stall must free the worker in
minutes, not burn the wall limit); every other transient failure is retried while two attempts are left. -/
def ProviderClass.floor : ProviderClass → Nat
  | .timeout => 2
  | _ => 1

theorem ProviderClass.floor_pos (c : ProviderClass) : 1 ≤ c.floor := by cases c <;> decide

/-- The closed mapping from a provider failure to why the turn stopped. A route that never answered is the harness's own typed `providerStall`. -/
def ProviderClass.kind : ProviderClass → FailureKind
  | .timeout => .providerStall
  | .rateLimit | .overloaded | .transport | .output => .provider
  | .invalid => .config   -- a request no provider will accept is about us, not a transient outage: never restarted
  | .auth => .auth
  | .quota => .quota
  | .config => .config
  | .refused => .contentPolicy
  | .overflow => .overflow
  | .interrupted => .interrupted
  | .off => .off

/-- rung's retry schedule, before the runtime's ±20% jitter: exponential from 500 ms capped at
10 s; a provider-requested wait is honoured (capped at 10 s, or 120 s for a rate limit). -/
def jexp (i : Nat) : Nat := min (500 * 2 ^ (min i 8)) 10000

def retryDelay (attemptIdx : Nat) (f : ProviderFailure) : Nat :=
  if f.cls = .rateLimit then min (f.retryAfterMs.getD (jexp attemptIdx)) 120000
  else match f.retryAfterMs with
    | some ms => min ms 120000   -- the server's deadline is honoured up to the cap
    | none => jexp attemptIdx

/-- Rebase onto `[commission, note] ++ tail`: the note is a user-role block stamped with the parent; the
tail is the most recent work kept verbatim (at most a quarter of the limit, starting at an assistant
block so a result is never separated from its call). -/
def Agent.rebase (s : Agent) (note : Payload) : Agent :=
  match s.ctx with
  | [] => s
  | c :: rest => { s with ctx := c :: .user s.parent note :: tailOf (s.limit / 4) rest, epoch := s.epoch + 1 }

/-- `continues x` : does reply `x` ask for another model call (e.g. a tool round-trip)?

Input that arrives while a call is in flight is **buffered**, never dropped, in one of two classes
chosen by who sent it: from the commissioner it is a **steer** (`pending`: delivered, all of it, at
the next turn boundary, and it keeps the loop going if the model would stop); from anyone else it is a
**follow-up** (`later`: delivered, all of it, only when the agent would otherwise stop). Steers take
precedence over follow-ups. -/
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
        if e.sender = s.parent then
          ({ s with pending := s.pending ++ [.user e.sender e.payload] }, [])
        else
          let (q', _) := s.follow.enqueue (.user e.sender e.payload) e.payload.handle
          ({ s with follow := q' }, [])
      else (s, [.send e.sender (.failure .oversized)])
    | _ => (s, [.send e.sender (.failure .notAccepting)])
  | .cancel =>
    match s.phase with
    | .idle => ({ s with phase := .failed }, [])          -- never started: take no commission later
    | .awaitLlm => ({ s with cancelled := true }, [])     -- no further call; end when this one settles
    | _ => (s, [])
  | .sys (.llmReply x u) =>
    match s.phase with
    | .awaitLlm =>
      if s.cancelled then (s.charge u).failWith .interrupted s.parent else
      let s2 : Agent := { s.charge u with ctx := (s.charge u).ctx ++ [.assistant x] }
      if s.req.final then ({ s2 with phase := .done }, [.send s.parent x])
      else if s.wouldStop continues x = true then
        if s.follow.len == 0 then ({ s2 with phase := .done }, [.send s.parent x])
        else
          -- would stop, no steers: deliver the follow-ups
          let s3 : Agent := { s2 with ctx := s2.ctx ++ s2.later, follow := s2.follow.drain.2 }
          if s3.canCall then s3.issue else s3.failWith .budgetExhausted s.parent
      else
        -- the model asked to continue, or steers are waiting: deliver the steers
        let s3 : Agent := { s2 with ctx := s2.ctx ++ s2.pending, pending := [] }
        if s3.canCall then s3.issue else s3.failWith .budgetExhausted s.parent
    | _ => (s, [])
  | .sys (.llmFailed f) =>
    match s.phase with
    | .awaitLlm =>
      if s.cancelled then s.failWith .interrupted s.parent
      else if f.cls.retryable && decide (f.cls.floor < s.attempts) then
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
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals simp
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals simp [Agent.issue, Agent.failWith]

/-- Well-formedness: pacing index in bounds (`paceBounded`: `s.attempts ≤ maxAttempts`, so
`s.paceIdx` tracks retries taken from `0`); a non-final call in flight means budget above the
reserve (nothing is debited until its reply); the call in flight was issued over a prefix of the
context; every block in context or pending was admitted. -/
def Agent.Wf (s : Agent) : Prop :=
  s.paceBounded ∧ (s.phase = .awaitLlm → 1 ≤ s.attempts) ∧
  (s.phase = .awaitLlm → s.req.final = false → s.reserve < s.budget) ∧
  (s.phase = .awaitLlm → s.req.context <+: s.ctx) ∧
  (s.phase = .awaitLlm → s.req.epoch = s.epoch) ∧
  (∀ b ∈ s.ctx ++ s.pending ++ s.later, b.admitted s.admitCap)

/-- Pacing-not-a-cap invariant: whenever `s.paceBounded` holds, the pacing index `s.paceIdx` and
remaining `attempts` partition `maxAttempts` (`s.attempts + s.paceIdx = maxAttempts`), and
`s.paceIdx ≤ maxAttempts`. -/
theorem paceBounded_iff_paceIdx (s : Agent) :
    s.paceBounded ↔ s.attempts + s.paceIdx = maxAttempts := by
  unfold Agent.paceBounded Agent.paceIdx
  omega

theorem wf_paceIdx_eq {s : Agent} (hw : s.Wf) : s.attempts + s.paceIdx = maxAttempts :=
  (paceBounded_iff_paceIdx s).mp hw.1

theorem wf_paceIdx_le {s : Agent} (hw : s.Wf) : s.paceIdx ≤ maxAttempts := by
  have := wf_paceIdx_eq hw
  omega

/-- Issuing a new call resets the retry pacing index to `0` (`RetryPace.reset`). -/
theorem issue_paceIdx (t : Agent) : t.issue.1.paceIdx = 0 := by
  simp [Agent.issue, Agent.paceIdx]

theorem Agent.init_wf (budget reserve admitCap limit followCap : Nat) (grace : Bool) :
    (Agent.init budget reserve admitCap limit followCap grace).Wf := by
  simp [Agent.Wf, Agent.init, Agent.later]

/-- Fitting keeps every block admitted: it only ever swaps a block for a placeholder. -/
theorem fit_admitted {t : Agent} (h : ∀ b ∈ t.ctx ++ t.pending ++ t.later, b.admitted t.admitCap) :
    ∀ b ∈ t.fit.ctx ++ t.pending ++ t.later, b.admitted t.admitCap := by
  intro b hb
  simp only [List.mem_append] at hb
  rcases hb with (hb | hb) | hb
  · have hc : b ∈ t.ctx ∨ ∃ u k, b = Block.elided u k := by
      unfold Agent.fit at hb
      dsimp only at hb
      unfold Agent.fitCtx at hb
      split at hb
      · exact Or.inl hb
      · exact elideOld_mem hb
    rcases hc with h1 | ⟨u, k, rfl⟩
    · exact h b (by simp [h1])
    · simp [Block.admitted]
  · exact h b (by simp [hb])
  · exact h b (by simp [hb])

theorem issue_wf {t : Agent} (h : ∀ b ∈ t.ctx ++ t.pending ++ t.later, b.admitted t.admitCap) :
    t.issue.1.Wf := by
  refine ⟨by simp [Agent.issue, maxAttempts], by simp [Agent.issue, maxAttempts], ?_,
    by simp [Agent.issue], by simp [Agent.issue], ?_⟩
  · intro _ hf
    simp only [Agent.issue, Agent.isFinal] at hf ⊢
    exact Nat.lt_of_not_le (of_decide_eq_false hf)
  · simpa [Agent.issue] using fit_admitted h

/-- Continue the loop from `s3`: start the next call, or stop because the budget is spent. -/
def Agent.proceed (s3 : Agent) : Agent × List Effect :=
  if s3.canCall then s3.issue else s3.failWith .budgetExhausted s3.parent

/-- What the loop does with a reply: end (final call, nothing waiting), or deliver buffered input
and continue. `s2` already has the reply charged and appended to its context. (`agentStep`'s
reply branch is exactly this; see `agentStep_reply`.) -/
def Agent.afterReply (continues : Payload → Bool) (s2 : Agent) (isFinal : Bool) (x : Payload) :
    Agent × List Effect :=
  if isFinal then ({ s2 with phase := .done }, [.send s2.parent x])
  else if s2.wouldStop continues x = true then
    if s2.follow.len == 0 then ({ s2 with phase := .done }, [.send s2.parent x])
    else Agent.proceed { s2 with ctx := s2.ctx ++ s2.later, follow := s2.follow.drain.2 }
  else Agent.proceed { s2 with ctx := s2.ctx ++ s2.pending, pending := [] }

theorem agentStep_reply (continues : Payload → Bool) (s : Agent) (x : Payload) (u : Nat)
    (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) :
    agentStep continues s (.sys (.llmReply x u)) =
      Agent.afterReply continues { s.charge u with ctx := (s.charge u).ctx ++ [.assistant x] }
        s.req.final x := by
  simp only [agentStep, hp, hc]
  rfl

theorem proceed_wf {t : Agent} (hA : t.paceBounded)
    (h : ∀ b ∈ t.ctx ++ t.pending ++ t.later, b.admitted t.admitCap) :
    t.proceed.1.Wf := by
  unfold Agent.proceed
  split
  · exact issue_wf h
  · simp only [Agent.failWith, Agent.Wf]
    exact ⟨hA, by simp, by simp, by simp, by simp, h⟩

theorem afterReply_wf (continues : Payload → Bool) {s2 : Agent} (isFinal : Bool) (x : Payload)
    (hA : s2.paceBounded)
    (h : ∀ b ∈ s2.ctx ++ s2.pending ++ s2.later, b.admitted s2.admitCap) :
    (Agent.afterReply continues s2 isFinal x).1.Wf := by
  unfold Agent.afterReply
  split
  · exact ⟨hA, by simp, by simp, by simp, by simp, h⟩
  · split
    · split
      · exact ⟨hA, by simp, by simp, by simp, by simp, h⟩
      · refine proceed_wf hA ?_
        intro b hb
        simp only [Agent.later, follow_drain_later, List.append_nil, List.mem_append] at hb
        apply h
        simp only [List.mem_append]
        rcases hb with (hb | hb) | hb
        · exact Or.inl (Or.inl hb)
        · exact Or.inr hb
        · exact Or.inl (Or.inr hb)
    · refine proceed_wf hA ?_
      intro b hb
      apply h
      simp only [List.mem_append] at hb ⊢
      grind

/-- The invariant holds across any step. -/
theorem step_wf (hw : s.Wf) : (agentStep continues s ev).1.Wf := by
  have hw0 := hw
  obtain ⟨hw1, hw2, hw3, hw4, hw4e, hw5⟩ := hw
  have hmax : maxAttempts = 3 := rfl
  simp only [Block.admitted] at hw5
  simp only [Agent.paceBounded, hmax] at hw1
  cases ev with
  | deliver e =>
    rcases hr : agentStep continues s (.deliver e) with ⟨s', effs⟩
    show s'.Wf
    simp only [agentStep] at hr
    repeat' split at hr
    all_goals (cases hr)
    all_goals first
      | exact issue_wf (fun b hb => by
          simp only [List.mem_append, List.mem_singleton] at hb
          have := hw5 b
          simp only [List.mem_append] at this
          simp only [Block.admitted]
          grind)
      | (refine ⟨by simpa [hmax] using hw1, hw2, hw3, hw4, hw4e, ?_⟩
         intro b hb
         simp only [Agent.later, List.mem_append] at hb ⊢
         rcases hb with (hb | hb) | hb
         · exact hw5 b (by simp [hb])
         · exact hw5 b (by simp [hb])
         · exact follow_enqueue_admitted s.follow (.user e.sender e.payload) e.payload.handle s.admitCap (by assumption)
             (fun b' hb' => hw5 b' (by simp [Agent.later, hb'])) b hb)
      | (simp only [Agent.Wf, Agent.failWith, Agent.charge, maxAttempts, Block.admitted]; grind)
  | cancel =>
    rcases hr : agentStep continues s .cancel with ⟨s', effs⟩
    show s'.Wf
    simp only [agentStep] at hr
    repeat' split at hr
    all_goals (cases hr)
    all_goals (simp only [Agent.Wf, Agent.failWith, Agent.charge, maxAttempts, Block.admitted])
    all_goals grind
  | sys se =>
    cases se with
    | refused _ _ _ => simpa [agentStep] using hw0
    | llmReply x u =>
      by_cases hp : s.phase = .awaitLlm
      · by_cases hcn : s.cancelled = true
        · simp only [agentStep, hp, hcn, ite_true, Agent.failWith, Agent.charge]
          refine ⟨by simpa [hmax] using hw1, by simp, by simp, by simp, by simp, ?_⟩
          simpa [Block.admitted] using hw5
        have hcn' : s.cancelled = false := by simpa using hcn
        rw [agentStep_reply continues s x u hp hcn']
        refine afterReply_wf continues _ x (by simp [Agent.charge]; omega) ?_
        intro b hb
        have h5 := hw5 b
        simp only [List.mem_append] at h5
        simp only [Agent.charge, List.mem_append, List.mem_singleton, Block.admitted] at hb ⊢
        grind
      · simpa [agentStep, hp] using hw0
    | llmFailed f =>
      have hf := ProviderClass.floor_pos f.cls
      rcases hr : agentStep continues s (.sys (.llmFailed f)) with ⟨s', effs⟩
      show s'.Wf
      simp only [agentStep] at hr
      repeat' split at hr
      all_goals (cases hr)
      all_goals (simp only [Agent.Wf, Agent.issue, Agent.failWith, Agent.charge, maxAttempts, Agent.isFinal, Block.admitted])
      all_goals grind

/-- Spending never increases. -/
theorem step_spent_le : (agentStep continues s ev).1.spent ≤ s.spent := by
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals simp only [Agent.spent, Agent.issue, Agent.failWith, fit_budget, fit_grace]
    all_goals grind
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals simp [Agent.spent]
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals simp only [Agent.spent, Agent.issue, Agent.failWith, Agent.charge, fit_budget, fit_grace]
    all_goals grind

/-- **Termination.** Every call the loop issues after the first (one started by a reply, not by
a commission) strictly decreases what is left to spend. So the number of such calls is at most
the initial budget plus the grace call: a finite budget bounds the loop with no iteration count. -/
theorem loop_call_spends {x : Payload} {u : Nat} {r : LlmReq} (hp : s.phase = .awaitLlm)
    (hw : s.Wf) (h : Effect.callLlm r ∈ (agentStep continues s (.sys (.llmReply x u))).2) :
    (agentStep continues s (.sys (.llmReply x u))).1.spent < s.spent := by
  obtain ⟨_, _, hw3, _, _, _⟩ := hw
  revert h
  simp only [agentStep, hp]
  repeat' split
  all_goals intro h
  all_goals first | (simp [Agent.failWith] at h; done) | skip
  all_goals first | (simp at h; done) | skip
  all_goals simp only [Agent.spent, Agent.issue, Agent.charge, fit_budget, fit_grace]
  all_goals grind

/-- A retry advances the pacing index by `1` (while consuming an attempt) and never spends budget. -/
theorem retry_step (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) (f : ProviderFailure) (hr : f.cls.retryable = true)
    (ha : f.cls.floor < s.attempts) :
    (agentStep continues s (.sys (.llmFailed f))).1.attempts + 1 = s.attempts ∧
    (agentStep continues s (.sys (.llmFailed f))).1.budget = s.budget := by
  simp [agentStep, hp, hc, hr, ha]; omega

/-- Under `paceBounded`, a retry advances `paceIdx` by `1` and sets `req.delayMs` using the current `paceIdx`. -/
theorem retry_paceIdx (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) (f : ProviderFailure)
    (hr : f.cls.retryable = true) (ha : f.cls.floor < s.attempts) (hb : s.paceBounded) :
    (agentStep continues s (.sys (.llmFailed f))).1.paceIdx = s.paceIdx + 1 ∧
    (agentStep continues s (.sys (.llmFailed f))).1.req.delayMs = retryDelay s.paceIdx f := by
  have hpos := ProviderClass.floor_pos f.cls
  unfold Agent.paceBounded at hb
  simp [agentStep, hp, hc, hr, ha, Agent.paceIdx]
  omega

/-- On the final call the reply ends the turn; the loop never starts another. -/
theorem final_reply_done (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) (hf : s.req.final = true) (x : Payload) (u : Nat) :
    (agentStep continues s (.sys (.llmReply x u))).1.phase = .done ∧
    (agentStep continues s (.sys (.llmReply x u))).2 = [.send s.parent x] := by
  simp [agentStep, hp, hc, hf]

/-- A non-retryable (or exhausted) provider failure ends the turn with exactly the kind the
closed mapping assigns. -/
theorem failure_reported (hp : s.phase = .awaitLlm) (hc : s.cancelled = false) (f : ProviderFailure)
    (hn : ¬ (f.cls.retryable = true ∧ f.cls.floor < s.attempts)) :
    agentStep continues s (.sys (.llmFailed f)) = s.failWith f.cls.kind s.parent := by
  have hn' : ¬ ((f.cls.retryable && decide (f.cls.floor < s.attempts)) = true) := by simpa using hn
  simp [agentStep, hp, hc, hn']

/-- **The server's retry deadline is never undercut** (up to the cap). -/
theorem retryDelay_honours_server (i : Nat) (f : ProviderFailure) (ms : Nat)
    (h : f.retryAfterMs = some ms) (hc : ms ≤ 120000) : ms ≤ retryDelay i f := by
  unfold retryDelay
  split <;> simp [h] <;> omega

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
  | cancel =>
    left
    simp only [agentStep] at h
    repeat' split at h
    all_goals simp at h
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
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals (intro h; simp at h)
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
    | cancel => simp [agentStep, h]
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
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals (intro h; simp at h)
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals first | (simp at h; done) | skip
    all_goals simp_all [Agent.failWith, Agent.charge]

/-- The context is append-only except for elision: a step either extends it (no block changed or
removed) or raises the epoch, the explicit cache break. -/
theorem step_ctx_extends_or_break : s.ctx <+: (agentStep continues s ev).1.ctx ∨
    s.epoch < (agentStep continues s ev).1.epoch := by
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals (try simp only [Agent.issue, Agent.failWith])
    all_goals first
      | exact Or.inl (by simp)
      | (refine fit_ctx' _ s.ctx s.epoch ?_ ?_ <;> simp)
      | simp
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals simp
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals (try simp only [Agent.issue, Agent.failWith, Agent.charge])
    all_goals first
      | (refine fit_ctx' _ s.ctx s.epoch ?_ ?_ <;> simp)
      | exact Or.inl (by simp)
      | simp

/-- **Prefix invariant for requests (decision 0002).** Every model call the loop issues extends the
previous request's context (same blocks, same bytes, in the same order, then more), or carries a
higher cache epoch: the break is explicit, counted, and caused only by elision. A retry reissues
exactly the same request. -/
theorem request_extends_or_break (hw : s.Wf) (hp : s.phase = .awaitLlm) {r : LlmReq}
    (h : Effect.callLlm r ∈ (agentStep continues s ev).2) :
    s.req.context <+: r.context ∨ s.req.epoch < r.epoch := by
  obtain ⟨_, _, _, hw4, hw4e, _⟩ := hw
  have hpre := hw4 hp
  have hep := hw4e hp
  revert h
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals first | (simp at h; done) | skip
    all_goals grind
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals (intro h; simp at h)
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals intro h
    all_goals first | (simp [Agent.issue, Agent.failWith] at h; done) | skip
    all_goals first | (simp at h; done) | skip
    all_goals (simp only [Agent.issue, List.mem_singleton, Effect.callLlm.injEq] at h; subst h)
    all_goals first
      | exact Or.inl (List.prefix_refl _)
      | exact fit_ctx' _ s.req.context s.req.epoch (hpre.trans (by simp [Agent.charge])) (by simp [Agent.charge]; omega)

/-- **No input is lost.** A delivered envelope ends up in the context, in the pending buffer, in
the follow-up queue (in memory or spilled to a journal handle), or is explicitly refused to its
sender with a typed reason (`oversized` or `notAccepting`; never `queueFull`). -/
theorem deliver_accounted (e : Envelope) :
    Block.user e.sender e.payload ∈ (agentStep continues s (.deliver e)).1.ctx ∨
    (∃ u h, Block.elided u h ∈ (agentStep continues s (.deliver e)).1.ctx) ∨
    Block.user e.sender e.payload ∈ (agentStep continues s (.deliver e)).1.pending ∨
    Block.user e.sender e.payload ∈ (agentStep continues s (.deliver e)).1.later ∨
    e.payload.handle ∈ (agentStep continues s (.deliver e)).1.follow.spilled ∨
    Effect.send e.sender (.failure .oversized) ∈ (agentStep continues s (.deliver e)).2 ∨
    Effect.send e.sender (.failure .notAccepting) ∈ (agentStep continues s (.deliver e)).2 := by
  simp only [agentStep]
  repeat' split
  all_goals simp only [Agent.issue, Agent.failWith]
  all_goals first
    | (simp only [Agent.later, FollowSpill.Queue.toList, FollowSpill.Queue.enqueue]; split <;> simp; done)
    | grind [fit_keep]
    | simp

/-! ### Self handoff (decision 0004)

Compaction is a handoff the agent wrote itself: the new context is the commission and the agent's own
note, and the epoch is bumped (the explicit cache break). The old blocks stay in the journal. -/

theorem rebase_epoch {s : Agent} {note : Payload} (h : s.ctx ≠ []) : s.epoch < (s.rebase note).epoch := by
  cases hc : s.ctx with
  | nil => exact absurd hc h
  | cons c cs => simp [Agent.rebase, hc]

/-- The commission survives the rebase, as the first block. -/
theorem rebase_commission {s : Agent} {note : Payload} {c : Block} {cs : List Block}
    (h : s.ctx = c :: cs) :
    (s.rebase note).ctx = c :: .user s.parent note :: tailOf (s.limit / 4) cs := by
  simp [Agent.rebase, h]

/-- A rebased context is small: the commission, the note, and a tail of at most a quarter of the limit. -/
theorem rebase_size_le {s : Agent} {note : Payload} {c : Block} {cs : List Block}
    (h : s.ctx = c :: cs) :
    ctxSize (s.rebase note).ctx ≤ c.size + note.size + s.limit / 4 := by
  rw [rebase_commission h]
  have := tailOf_size (s.limit / 4) cs
  simp [ctxSize, Block.size] at this ⊢
  omega

theorem rebase_wf {s : Agent} {note : Payload} (hw : s.Wf) (hp : s.phase ≠ .awaitLlm)
    (hn : note.size ≤ s.admitCap) : (s.rebase note).Wf := by
  obtain ⟨h1, _, _, _, _, h6⟩ := hw
  cases hc : s.ctx with
  | nil => simp only [Agent.rebase, hc]; exact ⟨h1, by simp_all, by simp_all, by simp_all, by simp_all, by simpa [hc] using h6⟩
  | cons c cs =>
    simp only [Agent.rebase, hc, Agent.Wf]
    refine ⟨h1, by simp_all, by simp_all, by simp_all, by simp_all, ?_⟩
    intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · have hb2 : b = c ∨ b = Block.user s.parent note ∨ b ∈ tailOf (s.limit / 4) cs := by simpa using hb
        rcases hb2 with rfl | rfl | hb2
        · exact h6 _ (by simp [hc])
        · simpa [Block.admitted] using hn
        · exact h6 _ (by simp [hc, tailOf_mem hb2])
      · exact h6 _ (by simp [hb])
    · exact h6 _ (by simp [hb])

/-- **Hysteresis**: a handoff is only requested when it is guaranteed to shrink the context, so a
rebased context that is still near the mark never triggers another handoff in a loop. -/
theorem issue_handoff_shrinks (t : Agent) {r : LlmReq} (h : Effect.callLlm r ∈ t.issue.2)
    (hh : r.handoff = true) :
    ctxSize (r.context.take 1) + t.limit / 8 + t.limit / 4 < ctxSize r.context := by
  simp only [Agent.issue, List.mem_singleton, Effect.callLlm.injEq] at h
  subst h
  simp only [fit_limit] at hh
  obtain ⟨_, _, _, h4⟩ := of_decide_eq_true hh
  exact h4

/-- **Accepted input and completed answers survive any later failure.** Whatever a step does,
including failing or being cancelled, every block already in the context is still there or has been
replaced by an elision marker (its full content stays in the journal). -/
theorem ctx_kept {b : Block} (hb : b ∈ s.ctx) :
    b ∈ (agentStep continues s ev).1.ctx ∨ ∃ u h, Block.elided u h ∈ (agentStep continues s ev).1.ctx := by
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals (try simp only [Agent.issue, Agent.failWith])
    all_goals first
      | (simp [hb]; done)
      | exact fit_keep _ (by simp [hb])
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals (simp [Agent.failWith, hb]; try grind)
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals (try simp only [Agent.issue, Agent.failWith, Agent.charge])
    all_goals first
      | (simp [hb]; done)
      | exact fit_keep _ (by simp [hb])

/-- Buffered input is never discarded: it moves to the context or stays buffered. -/
theorem pending_kept {b : Block} (hb : b ∈ s.pending ∨ b ∈ s.later) :
    b ∈ (agentStep continues s ev).1.ctx ∨ (∃ u h, Block.elided u h ∈ (agentStep continues s ev).1.ctx) ∨
      b ∈ (agentStep continues s ev).1.pending ∨ b ∈ (agentStep continues s ev).1.later := by
  rcases hb with hb | hb <;>
  · cases ev with
    | deliver e =>
      simp only [agentStep]
      repeat' split
      all_goals (try simp only [Agent.issue, Agent.failWith])
      all_goals first
        | (simp [hb]; done)
        | exact Or.inr (Or.inr (Or.inr (follow_enqueue_mem _ _ _ hb)))
        | grind
        | exact fit_keep_or _ b (by simp [hb]) _
    | cancel =>
      simp only [agentStep]
      repeat' split
      all_goals (simp [Agent.failWith, hb]; try grind)
    | sys se =>
      cases se
      all_goals (simp only [agentStep]; repeat' split)
      all_goals (try simp only [Agent.issue, Agent.failWith, Agent.charge])
      all_goals first
        | (simp [hb]; done)
        | exact fit_keep_or _ b (by simp [hb]) _

/-- A cancel never emits an effect and never moves an agent into or out of `awaitLlm`: an idle agent
is closed (it will take no commission), an awaiting agent is marked and stays awaiting. -/
theorem cancel_step :
    (agentStep continues s .cancel).2 = [] ∧
    ((s.phase = .awaitLlm → (agentStep continues s .cancel).1.phase = .awaitLlm) ∧
     (s.phase ≠ .awaitLlm → (agentStep continues s .cancel).1.phase ≠ .awaitLlm)) := by
  simp only [agentStep]
  repeat' split
  all_goals simp_all

/-- Once cancelled, a call in flight is the last: its outcome never starts another. -/
theorem cancelled_issues_no_call (hp : s.phase = .awaitLlm) (hc : s.cancelled = true) {r : LlmReq} :
    Effect.callLlm r ∉ (agentStep continues s ev).2 := by
  cases ev with
  | deliver e =>
    simp only [agentStep, hp]
    repeat' split
    all_goals simp
  | cancel => simp [agentStep, hp]
  | sys se =>
    cases se with
    | refused _ _ _ => simp [agentStep]
    | llmReply x u => simp [agentStep, hp, hc, Agent.failWith]
    | llmFailed f => simp [agentStep, hp, hc, Agent.failWith]

/-- A cancelled agent ends with `interrupted`, reported to its commissioner, whatever the call
returns (reply, failure, or the substrate's abort). -/
theorem cancelled_reports_interrupted (hp : s.phase = .awaitLlm) (hc : s.cancelled = true)
    (x : Payload) (u : Nat) :
    agentStep continues s (.sys (.llmReply x u)) = (s.charge u).failWith .interrupted s.parent := by
  simp [agentStep, hp, hc]

theorem cancelled_failed_reports_interrupted (hp : s.phase = .awaitLlm) (hc : s.cancelled = true)
    (f : ProviderFailure) :
    agentStep continues s (.sys (.llmFailed f)) = s.failWith .interrupted s.parent := by
  simp [agentStep, hp, hc]

/-- Cancelling twice is the same as cancelling once. -/
theorem cancel_idempotent :
    (agentStep continues (agentStep continues s .cancel).1 .cancel).1 =
      (agentStep continues s .cancel).1 := by
  rcases hph : s.phase with _ | _ | _ | _ <;> simp [agentStep, hph]

end

/-! Sanity: the spec is not vacuous. -/
example : (Agent.init 100 10 50 1000 8).paceBounded := by
  simp [Agent.paceBounded, Agent.init, maxAttempts]
example : (agentStep (fun _ => false) (Agent.init 100 10 50 1000 8) (.deliver ⟨7, .ref 42 5⟩)).1.phase = .awaitLlm := by
  decide
example : (agentStep (fun _ => false) (Agent.init 100 10 50 1000 8) (.deliver ⟨7, .ref 42 5⟩)).1.paceIdx = 0 := by
  decide
example : (agentStep (fun _ => false) (Agent.init 100 10 50 1000 8) (.deliver ⟨7, .ref 42 500⟩)).1.phase = .failed := by
  decide
example : (agentStep (fun _ => false) (Agent.init 0 0 50 1000 8 false) (.deliver ⟨7, .ref 42 5⟩)).1.phase = .failed := by
  decide

end LungSpec
