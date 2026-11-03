import LungSpec.Actor
/-! # Peer-channel grants (docs/plan.md S5-22)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

Siblings talk only through a grant a common parent issued: single-use, short-lived, and *burned before it
is checked*, so a wrong or late attempt also spends it (no guessing, no replay). Locked specification.
-/
namespace LungSpec

structure CGrant where
  id      : Nat
  a       : ActorId      -- the one who may use it
  b       : ActorId      -- the peer it opens a channel to
  expires : Nat

def burn (t : List CGrant) (id : Nat) : List CGrant := t.filter fun g => g.id != id

/-- Redeem `id` as `a` toward `b` at time `now`. The grant is removed first; then it is judged. -/
def redeem (t : List CGrant) (now id : Nat) (a b : ActorId) : List CGrant × Bool :=
  (burn t id,
   match t.find? (fun g => g.id == id) with
   | some g => g.a == a && g.b == b && decide (now < g.expires)
   | none => false)

/-- Burn-before-check: the grant is gone after any attempt, valid or not. -/
theorem redeem_burns (t : List CGrant) (now id : Nat) (a b : ActorId) :
    ∀ g ∈ (redeem t now id a b).1, g.id ≠ id := by
  intro g hg
  simp only [redeem, burn, List.mem_filter] at hg
  simpa using hg.2

/-- **Single use**: a second redemption of the same grant always fails. -/
theorem redeem_single_use (t : List CGrant) (now id : Nat) (a b a' b' : ActorId) (now' : Nat) :
    (redeem (redeem t now id a b).1 now' id a' b').2 = false := by
  have h : ((burn t id).find? (fun g => g.id == id)) = none := by
    rw [List.find?_eq_none]
    intro g hg
    have := redeem_burns t now id a b g (by simpa [redeem] using hg)
    simp [this]
  show (match (burn t id).find? (fun g => g.id == id) with
    | some g => g.a == a' && g.b == b' && decide (now' < g.expires)
    | none => false) = false
  rw [h]

/-- Success needs the right parties, in time, and a grant that existed. -/
theorem redeem_ok_valid (t : List CGrant) (now id : Nat) (a b : ActorId)
    (h : (redeem t now id a b).2 = true) :
    ∃ g ∈ t, g.id = id ∧ g.a = a ∧ g.b = b ∧ now < g.expires := by
  simp only [redeem] at h
  cases hf : t.find? (fun g => g.id == id) with
  | none => simp [hf] at h
  | some g =>
    simp [hf] at h
    have hm := List.mem_of_find?_eq_some hf
    have hid := List.find?_some hf
    exact ⟨g, hm, by simpa using hid, h.1.1, h.1.2, h.2⟩

/-- A burned grant never touches the others. -/
theorem burn_keeps_others (t : List CGrant) (id : Nat) (g : CGrant) (hg : g ∈ t) (hne : g.id ≠ id) :
    g ∈ burn t id := by
  simp [burn, hg, hne]

end LungSpec
