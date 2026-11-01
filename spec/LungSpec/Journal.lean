import LungSpec.Live
/-! # The journal (docs/decisions/0001-direction.md)

The world is a deterministic function of its initial value and the sequence of *inputs and
scheduling decisions* applied to it. The journal records exactly those: which actor ran, which
external completions arrived, which external messages were injected. Agent steps are pure, so
their effects need not be recorded: replaying the journal rebuilds the world. Recovery from a
checkpoint plus a journal suffix equals recovery from scratch, and every world a journal can
reach satisfies the invariants. Locked specification.
-/
namespace LungSpec

inductive Action where
  | run (a : ActorId)
  | complete (a : ActorId) (r : Completion)
  | inject (a : ActorId) (e : Envelope)
  | cancel (a : ActorId)

/-- The actor an action concerns. -/
def Action.actor : Action → ActorId
  | .run a => a
  | .complete a _ => a
  | .inject a _ => a
  | .cancel a => a

/-- An external message (e.g. a principal's commission) entering `a`'s mailbox. It obeys the same
channel rule and capacity as any send. The caller vouches for `e.sender` (trust boundary). -/
def inject {S : Type} (t : Topology) (cap : Nat) (w : World S) (a : ActorId) (e : Envelope) :
    World S :=
  if MayTalk t e.sender a ∧ (w.mail a).length < cap then
    { w with mail := upd w.mail a (w.mail a ++ [e]) }
  else w

/-- The typed outcome of an injection: `none` = delivered; otherwise why it was refused. The caller
(principal, host) sees it immediately; a refused injection leaves no trace, so retrying it cannot
duplicate (`inject_refused_unchanged`). -/
def injectOutcome {S : Type} (t : Topology) (cap : Nat) (w : World S) (a : ActorId) (e : Envelope) :
    Option RefuseReason :=
  if MayTalk t e.sender a then (if (w.mail a).length < cap then none else some .full)
  else some .noChannel

theorem inject_refused_unchanged {S : Type} {t : Topology} {cap : Nat} {w : World S} {a : ActorId}
    {e : Envelope} {r : RefuseReason} (h : injectOutcome t cap w a e = some r) :
    inject t cap w a e = w := by
  unfold injectOutcome at h
  unfold inject
  by_cases hm : MayTalk t e.sender a
  · by_cases hl : (w.mail a).length < cap
    · simp [hm, hl] at h
    · simp [hm, hl]
  · simp [hm]

theorem inject_delivered {S : Type} {t : Topology} {cap : Nat} {w : World S} {a : ActorId}
    {e : Envelope} (h : injectOutcome t cap w a e = none) :
    (inject t cap w a e).mail a = w.mail a ++ [e] := by
  unfold injectOutcome at h
  unfold inject
  by_cases hm : MayTalk t e.sender a
  · by_cases hl : (w.mail a).length < cap
    · simp [hm, hl, upd]
    · simp [hm, hl] at h
  · simp [hm] at h

def applyAction {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap : Nat)
    (w : World S) : Action → World S
  | .run a => runOne step t cap w a
  | .complete a r => llmComplete cap w a r
  | .inject a e => inject t cap w a e
  | .cancel a => requestCancel w a

def replay {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap : Nat)
    (w : World S) (log : List Action) : World S :=
  log.foldl (applyAction step t cap) w

/-- Checkpoint + suffix equals full replay (passivation and crash recovery are invisible). -/
theorem replay_append {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap : Nat)
    (w : World S) (l1 l2 : List Action) :
    replay step t cap w (l1 ++ l2) = replay step t cap (replay step t cap w l1) l2 := by
  simp [replay, List.foldl_append]

theorem inject_sound {S : Type} {t : Topology} {cap : Nat} {w : World S} (hs : Sound t w)
    (a : ActorId) (e : Envelope) : Sound t (inject t cap w a e) := by
  unfold inject
  split
  · rename_i h
    intro b e' hb
    simp only [upd] at hb
    by_cases hba : b = a
    · subst hba
      simp only [ite_true, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact hs b e' hb
      · exact h.1
    · simp only [hba, ite_false] at hb; exact hs b e' hb
  · exact hs

theorem inject_bounded {S : Type} {t : Topology} {cap : Nat} {w : World S} (hb : Bounded cap w)
    (a : ActorId) (e : Envelope) : Bounded cap (inject t cap w a e) := by
  unfold inject
  split
  · rename_i h
    refine ⟨fun b => ?_, hb.2⟩
    simp only [upd]
    by_cases hba : b = a
    · subst hba; simp only [ite_true, List.length_append, List.length_singleton]; omega
    · simpa [hba] using hb.1 b
  · exact hb

theorem inject_live {cap : Nat} {t : Topology} {w : World Agent} (hl : Live cap w)
    (a : ActorId) (e : Envelope) : Live cap (inject t cap w a e) := by
  intro b
  have h : Shape cap w b := hl b
  unfold inject
  split
  · exact shape_congr rfl rfl rfl h
  · exact h

/-- The three invariants together. -/
structure Good (t : Topology) (cap : Nat) (w : World Agent) : Prop where
  sound   : Sound t w
  bounded : Bounded cap w
  live    : Live cap w

theorem apply_good (c : Payload → Bool) {t : Topology} {cap : Nat} (hcap : 0 < cap)
    {w : World Agent} (hg : Good t cap w) (x : Action) :
    Good t cap (applyAction (agentStep c) t cap w x) := by
  cases x with
  | run a =>
    exact ⟨runOne_sound _ hg.sound a, runOne_bounded _ hg.bounded a,
      live_runOne c hcap hg.live hg.bounded a⟩
  | complete a r =>
    exact ⟨llmComplete_sound hg.sound a r, llmComplete_bounded hg.bounded a r,
      live_llmComplete hg.live a r⟩
  | inject a e =>
    exact ⟨inject_sound hg.sound a e, inject_bounded hg.bounded a e, inject_live hg.live a e⟩
  | cancel a =>
    refine ⟨hg.sound, hg.bounded, fun b => ?_⟩
    exact shape_congr (w := w) rfl rfl rfl (hg.live b)

/-- Every world reachable by replaying any journal from a good world is good: sound channels,
bounded queues, and no lost wakeup. -/
theorem replay_good (c : Payload → Bool) {t : Topology} {cap : Nat} (hcap : 0 < cap)
    {w : World Agent} (hg : Good t cap w) (log : List Action) :
    Good t cap (replay (agentStep c) t cap w log) := by
  unfold replay
  induction log generalizing w with
  | nil => exact hg
  | cons x rest ih => exact ih (apply_good c hcap hg x)


/-- **Durable prefixes are valid.** Whatever prefix of a journal survives a crash (a torn tail
just removes the last record), replaying it yields a good world. -/
theorem replay_prefix_good (c : Payload → Bool) {t : Topology} {cap : Nat} (hcap : 0 < cap)
    {w : World Agent} (hg : Good t cap w) (log : List Action) (k : Nat) :
    Good t cap (replay (agentStep c) t cap w (log.take k)) :=
  replay_good c hcap hg _

/-! Sanity on the skeleton tree: a chief cannot inject into a crew member; a steward can. -/
private def emptyWorld : World Unit := ⟨fun _ => (), fun _ => [], fun _ => [], fun _ => none, fun _ => false⟩
example : injectOutcome skeleton 8 emptyWorld 4 ⟨1, .ref 0 1⟩ = some .noChannel := by decide
example : injectOutcome skeleton 8 emptyWorld 4 ⟨2, .ref 0 1⟩ = none := by decide
example : injectOutcome skeleton 0 emptyWorld 4 ⟨2, .ref 0 1⟩ = some .full := by decide

end LungSpec
