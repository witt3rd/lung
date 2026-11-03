import LungSpec.Persist
/-! # One live writer per journal (rung-fleet `a-queue-has-one-writer`, decision 0007 addendum A.1)

The contract a journal backend keeps beyond `LogPort`: the writer's place is held by at most one live writer; a second asking while it is
held is refused; the place is free again when the holder lets go (or dies). The file backend takes an exclusive `flock` on `<journal>.lock`;
the conformance suite (`lung-check`) checks that a second opener is refused and an unfenced backend is rejected. This is the contract as a model. -/
namespace LungSpec.System

/-- Who holds the writer's place, if anyone. -/
abbrev Place := Option Nat

def Place.acquire (pl : Place) (w : Nat) : Place × Bool :=
  match pl with
  | none => (some w, true)
  | some h => (some h, false)

def Place.release (pl : Place) (w : Nat) : Place :=
  if pl = some w then none else pl

/-- A free place is given to whoever asks. -/
theorem acquire_free (w : Nat) : Place.acquire none w = (some w, true) := rfl

/-- **A held place is refused to everyone else**, and stays with its holder. -/
theorem acquire_held (h w : Nat) : Place.acquire (some h) w = (some h, false) := rfl

/-- **One writer**: once someone has the place, nobody else gets it. -/
theorem one_writer (pl : Place) (w1 w2 : Nat) (h1 : (Place.acquire pl w1).2 = true) : (Place.acquire (Place.acquire pl w1).1 w2).2 = false := by
  cases pl with
  | none => rfl
  | some h => simp [Place.acquire] at h1

/-- Only the holder can let go of the place. -/
theorem release_only_holder (h w : Nat) (hne : w ≠ h) : Place.release (some h) w = some h := by
  simp [Place.release, hne.symm]

/-- And once it lets go the place is free again. -/
theorem release_frees (w : Nat) : Place.release (some w) w = none := by simp [Place.release]

end LungSpec.System
