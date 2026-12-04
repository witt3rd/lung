import LungSpec.Turn
/-! # Steering and the inbox, as events (rung-fleet props 5.1; decision 0007 section 11)

A steer is a durable item in the target's inbox, read at the target's next boundary. The inbox is a port that delivers **at least
once** (an item stays until it is acknowledged), so the consumer must make delivery **exactly once**: it accepts an item only if its
id has not been recorded, and it records the id in the same journal record as the event (`Entry.ev … src`), so the pair cannot be
separated by a crash. `intake` is that decision, pure; the interpreter calls it, it does not re-implement it.

What the machine then does with the event is proved below: from the commissioner it is buffered as a steer and delivered at the
next turn boundary, from anyone else as a follow-up, from an observer it starts nothing (`an_observer_cannot_prompt`). -/
namespace LungSpec.System
open LungSpec

/-- What an inbox item asks: to be read (a steer), or the agent to stop (rung-fleet `stop-records-why`). -/
inductive ItemKind where
  | steer | stop
  deriving DecidableEq

structure InboxItem where
  id      : String      -- the sender's correlation id, stable across retries
  sender  : ActorId
  channel : Channel
  kind    : ItemKind := .steer

/-- The items to accept now: those whose id is neither already recorded nor repeated earlier in the same listing, in order. -/
def intake : List String → List InboxItem → List InboxItem
  | _, [] => []
  | seen, i :: is => if i.id ∈ seen then intake seen is else i :: intake (i.id :: seen) is

theorem intake_fresh (items : List InboxItem) : ∀ (seen : List String), ∀ i ∈ intake seen items, i.id ∉ seen := by
  induction items with
  | nil => intro seen i hi; simp [intake] at hi
  | cons a is ih =>
    intro seen i hi
    unfold intake at hi
    split at hi
    · exact ih seen i hi
    · rename_i hn
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact hn
      · intro hs; exact ih (a.id :: seen) i hi (List.mem_cons_of_mem _ hs)

theorem intake_nodup (items : List InboxItem) : ∀ (seen : List String), ((intake seen items).map (·.id)).Nodup := by
  induction items with
  | nil => intro seen; simp [intake]
  | cons a is ih =>
    intro seen
    unfold intake
    split
    · exact ih seen
    · rename_i hn
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (a.id :: seen)⟩
      intro hm
      simp only [List.mem_map] at hm
      obtain ⟨o, ho, hid⟩ := hm
      exact intake_fresh is (a.id :: seen) o ho (by simp [hid])

/-- Nothing is lost: every listed item was already recorded, or is admitted (or an earlier item with its id is). -/
theorem intake_complete (items : List InboxItem) : ∀ (seen : List String), ∀ i ∈ items,
    i.id ∈ seen ∨ ∃ o ∈ intake seen items, o.id = i.id := by
  induction items with
  | nil => intro seen i hi; simp at hi
  | cons a is ih =>
    intro seen i hi
    unfold intake
    split
    · rename_i hs
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact Or.inl hs
      · exact ih seen i hi
    · simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact Or.inr ⟨i, by simp, rfl⟩
      · rcases ih (a.id :: seen) i hi with h | ⟨o, ho, hid⟩
        · simp only [List.mem_cons] at h
          rcases h with h | h
          · exact Or.inr ⟨a, by simp, h.symm⟩
          · exact Or.inl h
        · exact Or.inr ⟨o, List.mem_cons_of_mem _ ho, hid⟩

/-- Order is kept and nothing is invented: what is admitted is a subsequence of what was listed. -/
theorem intake_sublist (items : List InboxItem) : ∀ (seen : List String), (intake seen items).Sublist items := by
  induction items with
  | nil => intro seen; simp [intake]
  | cons a is ih =>
    intro seen
    unfold intake
    split
    · exact (ih seen).cons _
    · exact (ih (a.id :: seen)).cons_cons _

theorem intake_congr (items : List InboxItem) : ∀ (s1 s2 : List String), (∀ x, x ∈ s1 ↔ x ∈ s2) →
    intake s1 items = intake s2 items := by
  induction items with
  | nil => intro _ _ _; simp [intake]
  | cons a is ih =>
    intro s1 s2 h
    unfold intake
    by_cases ha : a.id ∈ s1
    · have hb : a.id ∈ s2 := (h _).1 ha
      simp [ha, hb, ih s1 s2 h]
    · have hb : a.id ∉ s2 := fun hb => ha ((h _).2 hb)
      simp [ha, hb]
      rw [ih (a.id :: s1) (a.id :: s2) (by intro x; simp [h x])]

/-- **Exactly once.** Once the admitted ids are recorded, listing the same items again accepts nothing: a restart or a repeat
poll cannot deliver an item twice. -/
theorem intake_idempotent (items : List InboxItem) : ∀ (seen : List String),
    intake ((intake seen items).map (·.id) ++ seen) items = [] := by
  induction items with
  | nil => intro seen; simp [intake]
  | cons a is ih =>
    intro seen
    by_cases ha : a.id ∈ seen
    · have h1 : intake seen (a :: is) = intake seen is := by simp [intake, ha]
      rw [h1]
      have hm : a.id ∈ (intake seen is).map (·.id) ++ seen := by simp [ha]
      unfold intake
      simp [hm, ih seen]
    · have h1 : intake seen (a :: is) = a :: intake (a.id :: seen) is := by simp [intake, ha]
      rw [h1]
      have hm : a.id ∈ ((a :: intake (a.id :: seen) is).map (·.id)) ++ seen := by simp
      unfold intake
      simp only [hm, ite_true]
      rw [intake_congr is _ ((intake (a.id :: seen) is).map (·.id) ++ (a.id :: seen)) (by intro x; simp only [List.mem_append, List.mem_map, List.mem_cons]; grind)]
      exact ih (a.id :: seen)

/-- An admitted item becomes the machine's input event on its own channel; a stop request becomes a cancel. -/
def inboxEvent (cap : Nat) (it : InboxItem) (handle size : Nat) : SEvent :=
  match it.kind with
  | .steer => .deliver it.channel ⟨it.sender, resultPayload cap handle size⟩
  | .stop => .cancel

/-- **A stop request is a cancel**, journaled with the id of the item that asked (`hostStep_record_first`), its reason stored out of line; and a cancel
starts nothing (`cancel_starts_nothing`), so the agent ends as interrupted. -/
theorem stop_item_is_cancel (cap : Nat) (it : InboxItem) (h n : Nat) (hk : it.kind = .stop) : inboxEvent cap it h n = .cancel := by
  simp [inboxEvent, hk]

/-! ## What the machine does with it -/

/-- **A steer is buffered, not lost, and starts nothing.** From the commissioner, to an agent waiting on a call, a delivery lands in
`pending` (read at the next turn boundary) and asks the world for nothing. -/
theorem steer_buffers (p : Profile) (t : Turn) (ch : Channel) (hch : ch ≠ .observer) (e : Envelope)
    (hph : t.agent.phase = .awaitLlm) (hs : e.payload.size ≤ t.agent.admitCap) (hp : e.sender = t.agent.parent) :
    (turnStep p t (.deliver ch e)).1.agent.pending = t.agent.pending ++ [Block.user e.sender e.payload] ∧
    (turnStep p t (.deliver ch e)).2 = [] := by
  cases ch
  · simp [turnStep, delegate, agentStepH, agentStep, hph, hs, hp]
  · simp [turnStep, delegate, agentStepH, agentStep, hph, hs, hp]
  · exact absurd rfl hch

/-- From anyone else it is a follow-up: buffered in `later` (in memory while `hot` has room and nothing
has spilled, or spilled to the journal handle otherwise), at the back (FIFO), and never refused. -/
theorem followup_buffers (p : Profile) (t : Turn) (ch : Channel) (hch : ch ≠ .observer) (e : Envelope)
    (hph : t.agent.phase = .awaitLlm) (hs : e.payload.size ≤ t.agent.admitCap) (hp : e.sender ≠ t.agent.parent)
    (hroom : t.agent.follow.hot.length < t.agent.follow.hotCap ∧ t.agent.follow.spilled.isEmpty) :
    (turnStep p t (.deliver ch e)).1.agent.later = t.agent.later ++ [Block.user e.sender e.payload] ∧
    (turnStep p t (.deliver ch e)).2 = [] := by
  cases ch
  · simp [turnStep, delegate, agentStepH, agentStep, hph, hs, hp, Agent.later, FollowSpill.Queue.enqueue,
      FollowSpill.Queue.toList, hroom, List.isEmpty_iff.mp hroom.2]
  · simp [turnStep, delegate, agentStepH, agentStep, hph, hs, hp, Agent.later, FollowSpill.Queue.enqueue,
      FollowSpill.Queue.toList, hroom, List.isEmpty_iff.mp hroom.2]
  · exact absurd rfl hch

/-- **A full hot follow-up buffer spills to a journal handle instead of refusing.** When `hot` is at
`hotCap` (or spilling has already begun), the follow-up is accepted without `queueFull` refusal: its
handle is appended to `follow.spilled`, `hot` stays bounded, and no refusal effect is emitted. -/
theorem followup_spills_when_full (p : Profile) (t : Turn) (ch : Channel) (hch : ch ≠ .observer) (e : Envelope)
    (hph : t.agent.phase = .awaitLlm) (hs : e.payload.size ≤ t.agent.admitCap) (hp : e.sender ≠ t.agent.parent)
    (hfull : ¬ (t.agent.follow.hot.length < t.agent.follow.hotCap ∧ t.agent.follow.spilled.isEmpty)) :
    (turnStep p t (.deliver ch e)).1.agent.follow.spilled = t.agent.follow.spilled ++ [e.payload.handle] ∧
    (turnStep p t (.deliver ch e)).1.agent.follow.len = t.agent.follow.len + 1 ∧
    (turnStep p t (.deliver ch e)).2 = [] := by
  have hfull' : ¬ (t.agent.follow.hot.length < t.agent.follow.hotCap ∧ t.agent.follow.spilled = []) := by
    simpa [List.isEmpty_iff] using hfull
  cases ch
  · simp [turnStep, delegate, agentStepH, agentStep, hph, hs, hp, FollowSpill.Queue.enqueue,
      FollowSpill.Queue.len, hfull', Nat.add_assoc]
  · simp [turnStep, delegate, agentStepH, agentStep, hph, hs, hp, FollowSpill.Queue.enqueue,
      FollowSpill.Queue.len, hfull', Nat.add_assoc]
  · exact absurd rfl hch

/-- **A steer is never blocked or spilled by follow-ups.** The two queues are separate: with the
follow-up hot buffer full, a steer from the commissioner is still buffered in `pending` and leaves
`follow` untouched. (`steer_buffers` has no hypothesis about `follow` at all.) -/
theorem steer_not_refused_by_follow_full (p : Profile) (t : Turn) (ch : Channel) (hch : ch ≠ .observer) (e : Envelope)
    (hph : t.agent.phase = .awaitLlm) (hs : e.payload.size ≤ t.agent.admitCap) (hp : e.sender = t.agent.parent)
    (_hfull : ¬ (t.agent.follow.hot.length < t.agent.follow.hotCap ∧ t.agent.follow.spilled.isEmpty)) :
    (turnStep p t (.deliver ch e)).1.agent.pending = t.agent.pending ++ [Block.user e.sender e.payload] ∧
    (turnStep p t (.deliver ch e)).2 = [] ∧ (turnStep p t (.deliver ch e)).1.agent.follow = t.agent.follow :=
  ⟨(steer_buffers p t ch hch e hph hs hp).1, (steer_buffers p t ch hch e hph hs hp).2, by
    cases ch
    · simp [turnStep, delegate, agentStepH, agentStep, hph, hs, hp]
    · simp [turnStep, delegate, agentStepH, agentStep, hph, hs, hp]
    · exact absurd rfl hch⟩

end LungSpec.System
