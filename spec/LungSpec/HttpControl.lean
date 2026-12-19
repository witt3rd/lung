module
namespace LungSpec.HttpControl
@[expose] public section

/-- A successful transport read, before any bytes are handed to the parser.
    The driver propagates transport exceptions instead of classifying them as EOF. -/
inductive Action where
  | finish | feed | reject
  deriving DecidableEq, Repr

/-- Compare before adding so a machine-word wrap cannot hide an oversized read. -/
def classify (remaining size : UInt64) : Action :=
  if size = 0 then .finish else if size ≤ remaining then .feed else .reject

theorem classify_spec (remaining size : UInt64) :
    (classify remaining size = .finish ↔ size.toNat = 0) ∧
    (classify remaining size = .feed ↔ 0 < size.toNat ∧ size.toNat ≤ remaining.toNat) ∧
    (classify remaining size = .reject ↔ remaining.toNat < size.toNat) := by
  unfold classify
  split
  · subst size; simp
  · rename_i nz
    have pos : 0 < size.toNat := by
      apply Nat.pos_of_ne_zero
      exact fun h => nz (UInt64.toNat_inj.mp h)
    split
    · rename_i le
      have h : size.toNat ≤ remaining.toNat := le
      simp [pos, Nat.ne_of_gt pos, h, Nat.not_lt.mpr h]
    · rename_i gt
      have h : remaining.toNat < size.toNat := Nat.lt_of_not_ge gt
      simp [pos, Nat.ne_of_gt pos, h, Nat.not_le.mpr h]

end
end LungSpec.HttpControl
