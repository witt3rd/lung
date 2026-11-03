import LungSpec.Actor
/-! # Leases and revival (docs/plan.md S5-21)

STATUS: standing design, not wired into System or lung-agent (as of 2026-11-03); disposition pending: wire / keep as design / retire

One owner per identity. A lease is time-bounded; a takeover is only possible once it has expired
(stale reclaim) and raises a fencing generation, so a late write from the old owner can be recognised
and refused. Revival of a dead agent is gated: it is never revived if it was stopped on purpose, if its
state is merely uncertain, or if it was revived too recently. Locked specification.
-/
namespace LungSpec

structure Lease where
  owner   : Nat      -- (pid, start id) of the holder, as one token
  expires : Nat      -- time after which the lease is stale
  gen     : Nat      -- fencing generation, raised on every takeover

abbrev LeaseTable := Nat → Option Lease

def upd' (t : LeaseTable) (id : Nat) (l : Option Lease) : LeaseTable :=
  fun i => if i = id then l else t i

/-- Acquire (or renew) the lease on `id` for `owner` until `now + ttl`. `none`: someone else holds it. -/
def acquire (t : LeaseTable) (now : Nat) (id owner ttl : Nat) : Option LeaseTable :=
  match t id with
  | none => some (upd' t id (some ⟨owner, now + ttl, 1⟩))
  | some l =>
    if l.owner = owner then some (upd' t id (some ⟨owner, now + ttl, l.gen⟩))        -- renew
    else if l.expires ≤ now then some (upd' t id (some ⟨owner, now + ttl, l.gen + 1⟩)) -- stale reclaim
    else none

/-- **One owner at a time**: a live lease held by someone else cannot be taken. -/
theorem acquire_exclusive (t : LeaseTable) (now id owner ttl : Nat) (l : Lease)
    (hl : t id = some l) (hown : l.owner ≠ owner) (hlive : now < l.expires) :
    acquire t now id owner ttl = none := by
  simp [acquire, hl, hown, Nat.not_le.mpr hlive]

/-- A successful acquire makes the caller the owner. -/
theorem acquire_owner (t t' : LeaseTable) (now id owner ttl : Nat)
    (h : acquire t now id owner ttl = some t') : ∃ l, t' id = some l ∧ l.owner = owner := by
  unfold acquire at h
  split at h
  · cases h; exact ⟨⟨owner, now + ttl, 1⟩, by simp [upd'], rfl⟩
  · rename_i l _
    split at h
    · cases h; exact ⟨⟨owner, now + ttl, l.gen⟩, by simp [upd'], rfl⟩
    · split at h
      · cases h; exact ⟨⟨owner, now + ttl, l.gen + 1⟩, by simp [upd'], rfl⟩
      · cases h

/-- Fencing: a takeover from a different owner strictly raises the generation. -/
theorem takeover_raises_gen (t t' : LeaseTable) (now id owner ttl : Nat) (l : Lease)
    (hl : t id = some l) (hown : l.owner ≠ owner)
    (h : acquire t now id owner ttl = some t') : ∃ l', t' id = some l' ∧ l.gen < l'.gen := by
  unfold acquire at h
  rw [hl] at h
  simp only [hown, ite_false] at h
  split at h
  · cases h; exact ⟨⟨owner, now + ttl, l.gen + 1⟩, by simp [upd'], by simp⟩
  · cases h

/-- Other identities are untouched. -/
theorem acquire_other (t t' : LeaseTable) (now id owner ttl j : Nat) (hj : j ≠ id)
    (h : acquire t now id owner ttl = some t') : t' j = t j := by
  unfold acquire at h
  split at h
  · cases h; simp [upd', hj]
  · split at h
    · cases h; simp [upd', hj]
    · split at h
      · cases h; simp [upd', hj]
      · cases h

/-! ### The revival gate -/

inductive Liveness | alive | dead | unknown
  deriving DecidableEq

/-- Revive only a *known-dead* agent that was not stopped on purpose, and not too soon after the last
revival (paced recovery). Uncertainty never revives. -/
def mayRevive (stoppedOnPurpose : Bool) (live : Liveness) (now lastRevive cooldown : Nat) : Bool :=
  !stoppedOnPurpose && decide (live = .dead) && decide (lastRevive + cooldown ≤ now)

theorem stopped_never_revives (live : Liveness) (now l c : Nat) :
    mayRevive true live now l c = false := by simp [mayRevive]

theorem uncertainty_never_revives (sp : Bool) (now l c : Nat) :
    mayRevive sp .unknown now l c = false := by simp [mayRevive]

theorem alive_never_revives (sp : Bool) (now l c : Nat) :
    mayRevive sp .alive now l c = false := by simp [mayRevive]

theorem revival_paced (sp : Bool) (live : Liveness) (now l c : Nat)
    (h : mayRevive sp live now l c = true) : l + c ≤ now := by
  simp [mayRevive] at h; exact h.2

end LungSpec
