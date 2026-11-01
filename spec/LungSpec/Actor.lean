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

/-- The runtime performs one effect requested by `origin`. A send is delivered, stamped with
`origin`, iff the channel rule allows it; otherwise it is dropped. -/
def perform {S : Type} (t : Topology) (origin : ActorId) (w : World S) : Effect → World S
  | .send to p =>
    if MayTalk t origin to then
      { w with mail := upd w.mail to (w.mail to ++ [⟨origin, p⟩]) }
    else w

/-- Run one actor on the head of its mailbox (no-op if empty). -/
def runOne {S : Type} (step : S → Event → S × List Effect) (t : Topology)
    (w : World S) (a : ActorId) : World S :=
  match w.mail a with
  | [] => w
  | e :: rest =>
    let r := step (w.state a) (.deliver e)
    let w1 : World S := { state := upd w.state a r.1, mail := upd w.mail a rest }
    r.2.foldl (perform t a) w1

/-- A refused send changes nothing. -/
theorem perform_refused {S : Type} {t : Topology} {a to : ActorId} {p : Payload}
    (w : World S) (h : ¬ MayTalk t a to) : perform t a w (.send to p) = w := by
  simp [perform, h]

/-- A delivered send is stamped with its true origin and was permitted by the rule. -/
theorem perform_delivers {S : Type} {t : Topology} {a to : ActorId} {p : Payload}
    (w : World S) (h : MayTalk t a to) :
    (perform t a w (.send to p)).mail to = w.mail to ++ [⟨a, p⟩] := by
  simp [perform, h, upd]

theorem perform_sound {S : Type} {t : Topology} {a : ActorId} {w : World S}
    (hs : Sound t w) (eff : Effect) : Sound t (perform t a w eff) := by
  cases eff with
  | send to p =>
    by_cases h : MayTalk t a to
    · intro b e hb
      simp only [perform, h, ite_true, upd] at hb
      by_cases hbt : b = to
      · subst hbt
        simp only [ite_true, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact hs b e hb
        · exact h
      · simp only [hbt, ite_false] at hb
        exact hs b e hb
    · simpa [perform, h] using hs

theorem foldl_perform_sound {S : Type} {t : Topology} {a : ActorId} (effs : List Effect) :
    ∀ {w : World S}, Sound t w → Sound t (effs.foldl (perform t a) w) := by
  induction effs with
  | nil => intro w hs; exact hs
  | cons eff rest ih => intro w hs; exact ih (perform_sound hs eff)

/-- The runtime preserves soundness: whatever an actor's `step` does, every message that ever
sits in a mailbox arrived over an allowed channel with its true sender stamped. -/
theorem runOne_sound {S : Type} (step : S → Event → S × List Effect) {t : Topology}
    {w : World S} (hs : Sound t w) (a : ActorId) : Sound t (runOne step t w a) := by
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

end LungSpec
