import LungSpec.Agent
/-! # Self handoff in the loop (docs/decisions/0004-self-handoff.md)

`Agent.issue` asks for a handoff (`LlmReq.handoff`) when the context still exceeds the limit after
elision. The reply to such a request is the agent's own note, not a turn: the context is rebased onto
`[commission, note]` (an explicit cache break) and the loop goes on. `agentStepH` is the agent step the
runtime uses: the ordinary `agentStep`, except for that one reply. Locked specification.
-/
namespace LungSpec

/-- The reply to a handoff request: the note is the new context's second block. -/
def handoffReply (s : Agent) (x : Payload) (u : Nat) : Agent × List Effect :=
  if x.size ≤ s.admitCap then ((s.charge u).rebase x).proceed
  else (s.charge u).failWith .oversized s.parent

def agentStepH (continues : Payload → Bool) (s : Agent) : Event → Agent × List Effect
  | .sys (.llmReply x u) =>
    if s.phase = .awaitLlm ∧ s.cancelled = false ∧ s.req.handoff = true then handoffReply s x u
    else agentStep continues s (.sys (.llmReply x u))
  | ev => agentStep continues s ev

variable {continues : Payload → Bool} {s : Agent} {ev : Event}

theorem rebase_admitted {t : Agent} {note : Payload} (hn : note.size ≤ t.admitCap)
    (h : ∀ b ∈ t.ctx ++ t.pending ++ t.later, b.admitted t.admitCap) :
    ∀ b ∈ (t.rebase note).ctx ++ (t.rebase note).pending ++ (t.rebase note).later,
      b.admitted (t.rebase note).admitCap := by
  cases hc : t.ctx with
  | nil => simpa [Agent.rebase, hc] using h
  | cons c cs =>
    intro b hb
    simp only [Agent.rebase, hc] at hb ⊢
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · have hb2 : b = c ∨ b = Block.user t.parent note ∨ b ∈ tailOf (t.limit / 4) cs := by simpa using hb
        rcases hb2 with hb2 | hb2 | hb2
        · subst hb2; exact h b (by simp [hc])
        · subst hb2; simpa [Block.admitted] using hn
        · exact h b (by simp [hc, tailOf_mem hb2])
      · exact h b (by simp [hb])
    · exact h b (by simp [hb])

theorem stepH_wf (hw : s.Wf) : (agentStepH continues s ev).1.Wf := by
  unfold agentStepH
  split
  · rename_i x u
    split
    · rename_i hh
      unfold handoffReply
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hw
      split
      · rename_i hn
        apply proceed_wf
        · simpa [Agent.rebase] using (by cases hc : s.ctx <;> simp [Agent.rebase, Agent.charge, hc, h1] : (((s.charge u).rebase x).attempts ≤ maxAttempts))
        · have h6' : ∀ b ∈ (s.charge u).ctx ++ (s.charge u).pending ++ (s.charge u).later,
              b.admitted (s.charge u).admitCap := h6
          exact rebase_admitted (t := s.charge u) (note := x) hn h6'
      · simp only [Agent.failWith, Agent.charge, Agent.Wf, maxAttempts]
        refine ⟨by simpa [maxAttempts] using h1, by simp, by simp, by simp, by simp, ?_⟩
        simpa [Block.admitted] using h6
    · exact step_wf _ _ _ hw
  · exact step_wf _ _ _ hw

@[simp] theorem rebase_budget (t : Agent) (n : Payload) : (t.rebase n).budget = t.budget := by
  cases hc : t.ctx <;> simp [Agent.rebase, hc]
@[simp] theorem rebase_grace (t : Agent) (n : Payload) : (t.rebase n).grace = t.grace := by
  cases hc : t.ctx <;> simp [Agent.rebase, hc]
@[simp] theorem rebase_fit_budget (t : Agent) : t.fit.budget = t.budget := by simp [Agent.fit]

/-- A handoff is always a visible cache break: the epoch rises. -/
theorem handoffReply_epoch {x : Payload} {u : Nat} (hn : x.size ≤ s.admitCap) (hne : s.ctx ≠ []) :
    s.epoch < (handoffReply s x u).1.epoch := by
  unfold handoffReply
  simp only [hn, ↓reduceIte]
  cases hc : s.ctx with
  | nil => exact absurd hc hne
  | cons c cs =>
    simp only [Agent.proceed, Agent.rebase, Agent.charge, hc]
    split <;> simp [Agent.issue, Agent.failWith, Agent.fit] <;> split <;> omega

/-- **Termination still holds.** A handoff is a call like any other: continuing after it strictly
decreases what is left to spend, so repeated handoffs are bounded by the budget. -/
theorem handoff_spends {x : Payload} {u : Nat} {r : LlmReq} (hw : s.Wf)
    (h : Effect.callLlm r ∈ (handoffReply s x u).2) :
    (handoffReply s x u).1.spent < s.spent := by
  unfold handoffReply at h ⊢
  split at h
  · rename_i hn
    simp only [hn, ↓reduceIte] at h ⊢
    simp only [Agent.proceed] at h ⊢
    obtain ⟨_, _, hw3, _, _, _⟩ := hw
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      simp only [Agent.spent, Agent.issue, rebase_budget, rebase_grace, fit_budget, fit_grace, Agent.charge, Agent.canCall] at hc ⊢
      grind
    · simp [Agent.failWith] at h
  · simp [Agent.failWith] at h

/-- **A handoff always shrinks the context** (when the note respects its cap of an eighth of the limit):
with the hysteresis guard in `Agent.issue`, a rebased context is strictly smaller than the one it
replaces, so compaction cannot thrash on a context it cannot shrink. -/
theorem handoff_shrinks {note : Payload} (hnote : note.size ≤ s.limit / 8)
    (hc : ctxSize (s.ctx.take 1) + s.limit / 8 + s.limit / 4 < ctxSize s.ctx) :
    ctxSize (s.rebase note).ctx < ctxSize s.ctx := by
  cases hx : s.ctx with
  | nil => simp [hx, ctxSize] at hc
  | cons c cs =>
    have h1 := rebase_size_le (note := note) hx
    rw [hx] at hc
    simp [ctxSize] at hc ⊢
    simp [ctxSize] at h1
    omega

end LungSpec
