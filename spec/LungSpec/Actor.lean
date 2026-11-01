import LungSpec.Topology
/-! # The actor core and runtime routing (docs/decisions/0001-direction.md)

An actor is a pure `step : S → Event → S × List Effect`. It *requests* effects; the runtime
performs them. A `send` effect names only the destination and payload: the sender is stamped
by the runtime from the true origin, and delivery is gated by the channel rule.
Locked specification.
-/
namespace LungSpec

/-- Opaque message payload (refined by later specs). -/
abbrev Payload := Nat

/-- What an agent may request. Note: no sender field. -/
inductive Effect where
  | send (to : ActorId) (payload : Payload)

/-- What the runtime hands to an actor. `sender` is stamped by the runtime. -/
structure Envelope where
  sender  : ActorId
  payload : Payload

inductive Event where
  | deliver (e : Envelope)

/-- Total update of a function at one point. -/
def upd {β : Type} (f : ActorId → β) (k : ActorId) (v : β) : ActorId → β :=
  fun x => if x = k then v else f x

/-- All actors' private state and mailboxes. -/
structure World (S : Type) where
  state : ActorId → S
  mail  : ActorId → List Envelope

/-- Soundness: every queued envelope came over a channel the rule allows. -/
def Sound {S : Type} (t : Topology) (w : World S) : Prop :=
  ∀ a e, e ∈ w.mail a → MayTalk t e.sender a

/-- Boundedness: no mailbox holds more than `cap` envelopes. -/
def Bounded {S : Type} (cap : Nat) (w : World S) : Prop :=
  ∀ a, (w.mail a).length ≤ cap

/-- The runtime performs one effect requested by `origin`. A send is delivered, stamped with
`origin`, iff the channel rule allows it **and** the destination mailbox has room; otherwise it
is dropped (a later spec turns the drop into an explicit refusal event for the sender). -/
def perform {S : Type} (t : Topology) (cap : Nat) (origin : ActorId) (w : World S) :
    Effect → World S
  | .send to p =>
    if MayTalk t origin to ∧ (w.mail to).length < cap then
      { w with mail := upd w.mail to (w.mail to ++ [⟨origin, p⟩]) }
    else w

/-- Run one actor on the head of its mailbox (no-op if empty). -/
def runOne {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap : Nat)
    (w : World S) (a : ActorId) : World S :=
  match w.mail a with
  | [] => w
  | e :: rest =>
    let r := step (w.state a) (.deliver e)
    let w1 : World S := { state := upd w.state a r.1, mail := upd w.mail a rest }
    r.2.foldl (perform t cap a) w1

/-- A refused send changes nothing. -/
theorem perform_refused {S : Type} {t : Topology} {cap : Nat} {a to : ActorId} {p : Payload}
    (w : World S) (h : ¬ MayTalk t a to) : perform t cap a w (.send to p) = w := by
  simp [perform, h]

/-- A send to a full mailbox changes nothing. -/
theorem perform_full {S : Type} {t : Topology} {cap : Nat} {a to : ActorId} {p : Payload}
    (w : World S) (h : ¬ (w.mail to).length < cap) : perform t cap a w (.send to p) = w := by
  simp [perform, h]

/-- A delivered send is stamped with its true origin and was permitted by the rule. -/
theorem perform_delivers {S : Type} {t : Topology} {cap : Nat} {a to : ActorId} {p : Payload}
    (w : World S) (h : MayTalk t a to) (hr : (w.mail to).length < cap) :
    (perform t cap a w (.send to p)).mail to = w.mail to ++ [⟨a, p⟩] := by
  simp [perform, h, hr, upd]

theorem perform_sound {S : Type} {t : Topology} {cap : Nat} {a : ActorId} {w : World S}
    (hs : Sound t w) (eff : Effect) : Sound t (perform t cap a w eff) := by
  cases eff with
  | send to p =>
    by_cases h : MayTalk t a to ∧ (w.mail to).length < cap
    · intro b e hb
      simp only [perform, h.1, h.2, and_self, ite_true, upd] at hb
      by_cases hbt : b = to
      · subst hbt
        simp only [ite_true, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact hs b e hb
        · exact h.1
      · simp only [hbt, ite_false] at hb
        exact hs b e hb
    · simpa [perform, h] using hs

/-- Delivery never overfills a mailbox. -/
theorem perform_bounded {S : Type} {t : Topology} {cap : Nat} {a : ActorId} {w : World S}
    (hb : Bounded cap w) (eff : Effect) : Bounded cap (perform t cap a w eff) := by
  cases eff with
  | send to p =>
    by_cases h : MayTalk t a to ∧ (w.mail to).length < cap
    · intro b
      simp only [perform, h.1, h.2, and_self, ite_true, upd]
      by_cases hbt : b = to
      · subst hbt; simp only [ite_true, List.length_append, List.length_singleton]; omega
      · simpa [hbt] using hb b
    · simpa [perform, h] using hb

theorem foldl_perform_sound {S : Type} {t : Topology} {cap : Nat} {a : ActorId}
    (effs : List Effect) :
    ∀ {w : World S}, Sound t w → Sound t (effs.foldl (perform t cap a) w) := by
  induction effs with
  | nil => intro w hs; exact hs
  | cons eff rest ih => intro w hs; exact ih (perform_sound hs eff)

theorem foldl_perform_bounded {S : Type} {t : Topology} {cap : Nat} {a : ActorId}
    (effs : List Effect) :
    ∀ {w : World S}, Bounded cap w → Bounded cap (effs.foldl (perform t cap a) w) := by
  induction effs with
  | nil => intro w hb; exact hb
  | cons eff rest ih => intro w hb; exact ih (perform_bounded hb eff)

/-- The runtime preserves soundness: whatever an actor's `step` does, every message that ever
sits in a mailbox arrived over an allowed channel with its true sender stamped. -/
theorem runOne_sound {S : Type} (step : S → Event → S × List Effect) {t : Topology}
    {cap : Nat} {w : World S} (hs : Sound t w) (a : ActorId) :
    Sound t (runOne step t cap w a) := by
  unfold runOne
  split
  · exact hs
  · rename_i e rest hm
    apply foldl_perform_sound
    intro b e' hb
    simp only [upd] at hb
    by_cases hba : b = a
    · subst hba
      simp only [ite_true] at hb
      exact hs b e' (by rw [hm]; exact List.mem_cons_of_mem _ hb)
    · simp only [hba, ite_false] at hb
      exact hs b e' hb

/-- The runtime preserves boundedness: no mailbox ever exceeds `cap`, whatever `step` does. -/
theorem runOne_bounded {S : Type} (step : S → Event → S × List Effect) {t : Topology}
    {cap : Nat} {w : World S} (hb : Bounded cap w) (a : ActorId) :
    Bounded cap (runOne step t cap w a) := by
  unfold runOne
  split
  · exact hb
  · rename_i e rest hm
    apply foldl_perform_bounded
    intro b
    simp only [upd]
    by_cases hba : b = a
    · subst hba
      have := hb b
      rw [hm] at this
      simpa using Nat.le_of_succ_le this
    · simpa [hba] using hb b

end LungSpec
