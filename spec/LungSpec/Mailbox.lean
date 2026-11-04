import LungSpec.Turn
import LungSpec.Handoff
import LungSpec.Ring
/-! # The agent's bounded queues (decision 0009): what is proved about the follow-up ring

Slice 1 bounds one queue, the follow-ups (`Agent.follow`, a `Ring`), with its own cap (`Limits.followCap`). The theorems:
the cap never changes, the queue never exceeds it, and the bytes it holds never exceed items times the per-item bound. The behaviour at the
boundary (FIFO, refusal when full, a steer never refused for the follow-up ring's fullness, the refusal journaled) is in `InboxIntake` and `Host`. -/
namespace LungSpec.System
open LungSpec

/-- The ring's capacity is fixed for the life of the agent: a step buffers into it, refuses, or empties it, never resizes. -/
theorem agentStep_follow_cap (continues : Payload → Bool) (s : Agent) (ev : Event) :
    (agentStep continues s ev).1.follow.cap = s.follow.cap := by
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals simp only [Agent.issue, Agent.failWith, Agent.fit, Ring.cap]
    all_goals first | rfl | grind
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals simp only [Ring.cap]
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals simp only [Agent.issue, Agent.failWith, Agent.charge, Agent.fit, Ring.cap]
    all_goals first | rfl | grind

/-- What the follow-up ring holds: only admitted user blocks (the only thing a delivery buffers there). -/
def FollowOk (s : Agent) : Prop := ∀ b ∈ s.later, ∃ a p, b = Block.user a p ∧ p.size ≤ s.admitCap

theorem followOk_init (budget reserve admitCap limit followCap : Nat) (grace : Bool) :
    FollowOk (Agent.init budget reserve admitCap limit followCap grace) := by
  intro b hb
  simp [Agent.init, Agent.later] at hb

theorem agentStep_followOk (continues : Payload → Bool) (s : Agent) (ev : Event) (h : FollowOk s) :
    FollowOk (agentStep continues s ev).1 := by
  unfold FollowOk at h ⊢
  cases ev with
  | deliver e =>
    simp only [agentStep]
    repeat' split
    all_goals simp only [Agent.issue, Agent.failWith, Agent.fit]
    all_goals first | exact h | grind
  | cancel =>
    simp only [agentStep]
    repeat' split
    all_goals first | exact h | grind
  | sys se =>
    cases se
    all_goals (simp only [agentStep]; repeat' split)
    all_goals (try simp only [Agent.issue, Agent.failWith, Agent.charge, Agent.fit])
    all_goals first | exact h | grind

/-- Compaction (`rebase`, `charge`, `issue`, `failWith`) never touches the follow-up ring or the admission cap. -/
theorem proceed_keeps_follow (a : Agent) : (a.proceed.1.follow = a.follow ∧ a.proceed.1.admitCap = a.admitCap) := by
  unfold Agent.proceed; split <;> simp [Agent.issue, Agent.failWith, Agent.fit]

theorem rebase_keeps_follow (a : Agent) (x : Payload) : (a.rebase x).follow = a.follow ∧ (a.rebase x).admitCap = a.admitCap := by
  unfold Agent.rebase; split <;> simp

theorem handoffReply_keeps_follow (s : Agent) (x : Payload) (u : Nat) :
    (handoffReply s x u).1.follow = s.follow ∧ (handoffReply s x u).1.admitCap = s.admitCap := by
  obtain ⟨h1, h2⟩ := proceed_keeps_follow ((s.charge u).rebase x)
  obtain ⟨h3, h4⟩ := rebase_keeps_follow (s.charge u) x
  unfold handoffReply
  split
  · exact ⟨h1.trans h3, h2.trans h4⟩
  · simp [Agent.failWith, Agent.charge]

/-- The same for the step the turn actually runs (`agentStepH`: handoff and overflow recovery as well): the ring is untouched by compaction. -/
theorem agentStepH_follow (continues : Payload → Bool) (s : Agent) (ev : Event) (h : FollowOk s) :
    (agentStepH continues s ev).1.follow.cap = s.follow.cap ∧ FollowOk (agentStepH continues s ev).1 := by
  have base := fun ev => (⟨agentStep_follow_cap continues s ev, agentStep_followOk continues s ev h⟩ :
    (agentStep continues s ev).1.follow.cap = s.follow.cap ∧ FollowOk (agentStep continues s ev).1)
  unfold agentStepH
  split
  · split
    · rename_i x u _
      obtain ⟨h1, h2⟩ := handoffReply_keeps_follow s x u
      refine ⟨by simp [Ring.cap, h1], fun b hb => ?_⟩
      have hb' : b ∈ s.later := by simpa [Agent.later, h1] using hb
      obtain ⟨a, p, rfl, hp⟩ := h b hb'
      exact ⟨a, p, rfl, by rw [h2]; exact hp⟩
    · exact base _
  · split
    · unfold overflowRecover
      simp only [Agent.issue, Agent.fit]
      exact ⟨trivial, h⟩
    · exact base _
  · exact base _

/-- **Never exceeds the bound, and the memory is bounded by items times the item bound.** The follow-ups held number at most the cap, and their
total weight (each block counted as at least 1, so empty blocks cannot defeat the count) is at most `cap * max 1 admitCap`. -/
theorem follow_bounded (s : Agent) (h : FollowOk s) :
    s.later.length ≤ s.follow.cap ∧
    (s.later.map fun b => max 1 b.size).sum ≤ s.follow.cap * max 1 s.admitCap := by
  refine ⟨Ring.len_le_cap _, Ring.weight_le s.follow Block.size _ ?_⟩
  intro b hb
  obtain ⟨a, p, rfl, hp⟩ := h b hb
  simpa [Block.size] using hp

end LungSpec.System
