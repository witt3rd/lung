/-! Cost-weighted budget (decision 0002): a call is charged by what it costs, not by raw tokens.
Uncached prompt tokens cost 1, cached prompt tokens 1/10, completion tokens 4 (typical provider price
ratios; the constants are one place to tune). Hence cache coherence pays for itself in budget, and a
cache break is visible as a cost. The spec still charges `max 1 cost`, so termination is unaffected. -/
namespace Lung

def outputWeight : Nat := 4

/-- `cached` is clamped to `prompt`. -/
def weightedCost (prompt cached completion : Nat) : Nat :=
  let c := min cached prompt
  (prompt - c) + (c + 9) / 10 + outputWeight * completion   -- cached tokens at 1/10, rounded up

/-- More of the same prompt served from cache never costs more. -/
theorem cost_cached_mono (p c1 c2 o : Nat) (h : c1 ≤ c2) (hp : c2 ≤ p) :
    weightedCost p c2 o ≤ weightedCost p c1 o := by
  simp only [weightedCost, outputWeight]
  have := Nat.min_eq_left hp
  have h1 : min c1 p = c1 := Nat.min_eq_left (Nat.le_trans h hp)
  rw [h1, this]
  omega

/-- A call with no tokens costs nothing. -/
theorem weightedCost_zero : weightedCost 0 0 0 = 0 := by
  simp [weightedCost, outputWeight]

end Lung
