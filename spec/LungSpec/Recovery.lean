import LungSpec.Journal
/-! # Recovery: settle in-flight work (docs/plan.md S1-2)

A crash loses every HTTP call that was in flight. Replaying the journal rebuilds the world,
including each agent's outstanding `llm` request, but nothing will ever complete it. Recovery
therefore **settles** every in-flight request by failing it as `interrupted`: not retried (the
provider may have billed it), reported to the agent's commissioner, who decides whether to
commission again. Settling is itself journaled, so recovery is replayable and idempotent
(a crash during recovery is safe). Locked specification.
-/
namespace LungSpec

/-- How a lost call is completed. `interrupted` is not retryable and maps to kind `interrupted`. -/
def interruptedFailure : Completion := .failed ⟨.interrupted, none⟩

/-- The actors below `n` that have a call in flight. -/
def settleActors {S : Type} (n : Nat) (w : World S) : List ActorId :=
  (List.range n).filter fun a => (w.llm a).isSome

/-- The journal entries that settle every in-flight call. -/
def settleActions {S : Type} (n : Nat) (w : World S) : List Action :=
  (settleActors n w).map fun a => .complete a interruptedFailure

/-- The recovered journal: the old one plus the settlement of whatever it left in flight. -/
def recover {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap n : Nat)
    (w0 : World S) (log : List Action) : List Action :=
  log ++ settleActions n (replay step t cap w0 log)

theorem settleActors_nodup {S : Type} (n : Nat) (w : World S) : (settleActors n w).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem mem_settleActors {S : Type} {n : Nat} {w : World S} {a : ActorId} :
    a ∈ settleActors n w ↔ a < n ∧ (w.llm a).isSome = true := by
  simp [settleActors]

/-! ## One completion touches one actor -/

theorem llmComplete_llm_self {S : Type} (cap : Nat) (w : World S) (a : ActorId)
    (r : Completion) : (llmComplete cap w a r).llm a = none := by
  unfold llmComplete
  split
  · rename_i h; exact h
  · dsimp only
    split <;> simp [upd]

theorem llmComplete_llm_other {S : Type} (cap : Nat) (w : World S) {a b : ActorId} (hb : b ≠ a)
    (r : Completion) : (llmComplete cap w a r).llm b = w.llm b := by
  unfold llmComplete
  split
  · rfl
  · dsimp only
    split <;> simp [upd, hb]

theorem llmComplete_sys_other {S : Type} (cap : Nat) (w : World S) {a b : ActorId} (hb : b ≠ a)
    (r : Completion) : (llmComplete cap w a r).sys b = w.sys b := by
  unfold llmComplete
  split
  · rfl
  · dsimp only
    split <;> simp [upd, hb]

/-- A completion queues exactly the event for the outcome (room permitting). -/
theorem llmComplete_queues {S : Type} (cap : Nat) (w : World S) (a : ActorId) (f : ProviderFailure)
    {q : LlmReq} (hq : w.llm a = some q) (hroom : (w.sys a).length < cap) :
    SysEvent.llmFailed f ∈ (llmComplete cap w a (.failed f)).sys a := by
  unfold llmComplete
  rw [hq]
  dsimp only
  have : (({ w with llm := upd w.llm a none } : World S).sys a).length < cap := hroom
  simp [this, upd]

theorem llmComplete_sys_self_mono {S : Type} (cap : Nat) (w : World S) (a : ActorId) (r : Completion)
    (e : SysEvent) (he : e ∈ w.sys a) : e ∈ (llmComplete cap w a r).sys a := by
  unfold llmComplete
  split
  · exact he
  · dsimp only
    split
    · simp [upd, he]
    · simpa [upd] using he

/-! ## Settling a whole world -/

theorem replay_complete_map {S : Type} (step : S → Event → S × List Effect) (t : Topology)
    (cap : Nat) (r : Completion) (L : List ActorId) (w : World S) :
    replay step t cap w (L.map fun a => .complete a r) = L.foldl (fun w a => llmComplete cap w a r) w := by
  induction L generalizing w with
  | nil => rfl
  | cons a rest ih => simp only [List.map_cons, replay, List.foldl_cons] at ih ⊢; exact ih _

theorem foldl_complete {S : Type} (cap : Nat) (f : ProviderFailure) (L : List ActorId)
    (hL : L.Nodup) : ∀ (w : World S) (b : ActorId),
    ((L.foldl (fun w a => llmComplete cap w a (.failed f)) w).llm b =
        if b ∈ L then none else w.llm b) ∧
    (b ∉ L → (L.foldl (fun w a => llmComplete cap w a (.failed f)) w).sys b = w.sys b) ∧
    (b ∈ L → w.llm b ≠ none → (w.sys b).length < cap →
        SysEvent.llmFailed f ∈ (L.foldl (fun w a => llmComplete cap w a (.failed f)) w).sys b) := by
  induction L with
  | nil => intro w b; simp
  | cons a rest ih =>
    intro w b
    have hnd := List.nodup_cons.mp hL
    have hih := ih hnd.2 (llmComplete cap w a (.failed f)) b
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [hih.1]
      by_cases hbr : b ∈ rest
      · simp [hbr]
      · by_cases hba : b = a
        · subst hba; simp [hbr, llmComplete_llm_self]
        · simp [hbr, hba, llmComplete_llm_other cap w hba]
    · intro hb
      have hb' : b ≠ a ∧ b ∉ rest := by simpa using hb
      rw [hih.2.1 hb'.2, llmComplete_sys_other cap w hb'.1]
    · intro hb hn hroom
      by_cases hba : b = a
      · subst hba
        have hbr : b ∉ rest := hnd.1
        obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hn
        have hev := llmComplete_queues cap w b f hq hroom
        rw [hih.2.1 hbr]; exact hev
      · have hbr : b ∈ rest := by simpa [hba] using hb
        apply hih.2.2 hbr
        · rw [llmComplete_llm_other cap w hba]; exact hn
        · rw [llmComplete_sys_other cap w hba]; exact hroom

/-- After settling, no actor below `n` has a call in flight. -/
theorem settle_clears {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap n : Nat)
    (w : World S) {a : ActorId} (ha : a < n) :
    (replay step t cap w (settleActions n w)).llm a = none := by
  unfold settleActions
  rw [replay_complete_map]
  have := (foldl_complete cap ⟨.interrupted, none⟩ (settleActors n w) (settleActors_nodup n w) w a).1
  simp only [interruptedFailure]
  rw [this]
  by_cases hm : a ∈ settleActors n w
  · simp [hm]
  · simp only [hm, ite_false]
    rcases hl : w.llm a with _ | q
    · rfl
    · exact absurd (mem_settleActors.mpr ⟨ha, by simp [hl]⟩) hm

/-- Settling preserves all invariants (sound channels, bounded queues, no lost wakeup). -/
theorem settle_good (c : Payload → Bool) {t : Topology} {cap : Nat} (hcap : 0 < cap) (n : Nat)
    {w : World Agent} (hg : Good t cap w) :
    Good t cap (replay (agentStep c) t cap w (settleActions n w)) :=
  replay_good c hcap hg _

/-- Every call that was in flight now has its `interrupted` failure queued for its agent: nothing
is left waiting forever and nothing is dropped silently. -/
theorem settle_notifies (c : Payload → Bool) {t : Topology} {cap : Nat} (n : Nat)
    {w : World Agent} (hl : Live cap w) {a : ActorId} (ha : a < n) {q : LlmReq}
    (hq : w.llm a = some q) :
    SysEvent.llmFailed ⟨.interrupted, none⟩ ∈
      (replay (agentStep c) t cap w (settleActions n w)).sys a := by
  unfold settleActions
  rw [replay_complete_map]
  simp only [interruptedFailure]
  have hmem : a ∈ settleActors n w := mem_settleActors.mpr ⟨ha, by simp [hq]⟩
  have hroom : (w.sys a).length < cap := by
    rcases hl a with ⟨_, hn, _⟩ | ⟨_, _, _, hlen⟩ | ⟨_, hn, _⟩
    · rw [hq] at hn; cases hn
    · exact hlen
    · rw [hq] at hn; cases hn
  exact (foldl_complete cap ⟨.interrupted, none⟩ (settleActors n w) (settleActors_nodup n w) w a).2.2
    hmem (by simp [hq]) hroom

/-- **Recovery is idempotent**: recovering an already recovered journal settles nothing more. A
crash during recovery, or recovering twice, is harmless. -/
theorem recover_idempotent {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap n : Nat)
    (w0 : World S) (log : List Action) :
    settleActions n (replay step t cap w0 (recover step t cap n w0 log)) = [] := by
  unfold recover
  rw [replay_append]
  generalize replay step t cap w0 log = w
  have hs : settleActors n (replay step t cap w (settleActions n w)) = [] := by
    unfold settleActors
    rw [List.filter_eq_nil_iff]
    intro a ha
    have := settle_clears step t cap n w (List.mem_range.mp ha)
    simp [this]
  show (settleActors n (replay step t cap w (settleActions n w))).map
    (fun a => Action.complete a interruptedFailure) = []
  rw [hs]; rfl

end LungSpec
