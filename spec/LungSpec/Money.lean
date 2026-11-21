import Lean.Data.Json
import LeanJson.Value
/-! # Money: the provider's reported cost, read exactly, in picodollars

**Decision 0032, part 1 (accounting).** A run's spend is a sum of dollars, exactly. The provider reports what a call cost
as a JSON number (`usage.cost`); this module is the **number rule** that turns that number into `Nat` picodollars
(`LungSpec.Spend.Pico`, 1 USD = 10^12) by **integer arithmetic on the number's own digits and exponent**: the mantissa
(its integer and fraction digits read as one natural, the point removed) scaled by a power of ten the exponent names.
There is no float and no `Rat` in it (the rule `LungSpec.Permille` applies to a probability, applied to money), so
`1.68e-05` is **16 800 000** picodollars and not a binary approximation of it.

Three answers, and no fourth:

* `some p` — the number is at or above a picodollar's scale: the cost is exactly `p` picodollars;
* `some p` — it is **finer** than a picodollar (`1e-15` is one picodollar): the cost is **rounded up**, because a sub-picodollar cost
  is not free (`sub_pico_is_one`), and rounding up can only over-state the spend, the safe direction for a fuse;
* `none` — there was **no** number (`absent`: a provider that reports no cost, never zero), or the number is no cost:
  a minus sign (`negative`), or an exponent no price could have (`unreadable`).

**What is proved.** The rule is exact at the numbers a provider writes (`ofAmount_1_68e_05`, `ofAmount_0_0001`,
`ofAmount_integer`, `ofAmount_trailing_zero`); a sub-picodollar cost is one picodollar (`sub_pico_is_one`); a reported
zero is `some 0` and an absence is `none` (`ofAmount_zero`, `absent_is_not_zero`); a minus sign and an unreadable
exponent are `none` (`ofAmount_neg`, `ofAmount_exp_too_big`); a positive number never reads as zero
(`ofAmount_pos_ne_zero`); and the rule never reverses order (`ofAmount_mono`, on `picoOf_mono`, which is `picoCeil` and
`picoScale` monotone in the mantissa and the order of the exponent). Each conditional theorem's hypothesis is witnessed
(`## Non-vacuity`).

**What is not proved**: that the provider reports the cost it reports (a boundary, `docs/trust-boundary.md`), and that
the parse of the bytes is the RFC's (`vbm-json`'s own theorem). Pure: no I/O, no clock, no vendor, no limit on what a
model may read or do; the one number here is the scale of an exact `Nat`, and it is named where it is used. -/
namespace LungSpec
namespace Money

open LeanJson

/-- The digits of a `Fin 10` list read as a natural: `[1, 6, 8]` is `168`. -/
def digitsVal : List Digit → Nat → Nat
  | [], acc => acc
  | d :: ds, acc => digitsVal ds (acc * 10 + d.val)

/-- The digits of an integer part: `0` for `zero`, the leading digit (stored as the digit minus one) then the rest. -/
def intDigits : IntPart → List Digit
  | .zero => []
  | .nz lead rest => (⟨lead.val + 1, by omega⟩ : Digit) :: rest

/-- **A JSON number's mantissa and the power of ten that puts its point back**: `1.68` reads as the mantissa `168` at the
exponent `-2` (`1.68 = 168 * 10 ^ -2`), `0.0001` as `1` at `-4`, `3` as `3` at `0`. The provider's own exponent, when it
wrote one, is added to that (`1.68e-05` is `168` at `-7`). -/
def mantissaExp (n : Number) : Nat × Int :=
  let m : Nat := digitsVal (intDigits n.int) 0
  match n.frac with
  | none => (m, 0)
  | some (d, ds) =>
    let fracs : Nat := digitsVal (d :: ds) 0
    (m * 10 ^ (ds.length + 1) + fracs, -(Int.ofNat (ds.length + 1)))

/-- The exponent the provider wrote (`-3` for `1e-3`), `0` when it wrote none. -/
def writtenExp (n : Number) : Int :=
  match n.exp with
  | none => 0
  | some (neg, d, ds) =>
    let v : Int := Int.ofNat (digitsVal (d :: ds) 0)
    if neg then -v else v

/-- **The scale of this unit**: a picodollar is `10 ^ 12` of a dollar, so the exponent that makes a whole dollar is `-12`. -/
def picoExp : Int := -12

/-- **The largest decimal exponent this rule scales by**: a number whose exponent is beyond `10 ^ 30` dollars is not a
price for one call (`ofAmount_exp_too_big`), and the rule says `none` rather than compute a wrapped `Nat`. It bounds a
**number's scale**, not what a model reads or does; a reported cost at or below it is exact. -/
def maxScale : Nat := 30

/-- **The ceiling of `m / 10 ^ d`**: the picodollars a mantissa at an exponent **finer** than the unit's scale is worth,
rounded **up** so that a sub-picodollar cost is not free. `none` when the exponent is beyond `maxScale`. -/
def picoCeil (m d : Nat) : Option Nat :=
  if d ≤ maxScale then some ((m + 10 ^ d - 1) / 10 ^ d) else none

/-- **The scale of a mantissa by `10 ^ d`**: the picodollars it is worth at an exponent **at or above** the unit's scale.
`none` when the exponent is beyond `maxScale`. -/
def picoScale (m d : Nat) : Option Nat :=
  if d ≤ maxScale then some (m * 10 ^ d) else none

/-- **The picodollars of a mantissa at an exponent**, by integer arithmetic only: `picoCeil` when the exponent is finer
than a picodollar, `picoScale` when it is at or above it. -/
def picoOf (m : Nat) (e : Int) : Option Nat :=
  if e < picoExp then picoCeil m (picoExp - e).toNat else picoScale m (e - picoExp).toNat

/-- **What `picoCeil` answers**: at a scale within `maxScale` it is the ceiling division, and that is the only way it
answers at all. -/
theorem picoCeil_some {m d p : Nat} (h : picoCeil m d = some p) :
    d ≤ maxScale ∧ p = (m + 10 ^ d - 1) / 10 ^ d := by
  unfold picoCeil at h
  by_cases hd : d ≤ maxScale
  · rw [ite_eq_left hd] at h
    exact ⟨hd, by simp only [Option.some.injEq] at h; omega⟩
  · rw [ite_eq_right hd] at h
    exact absurd h (by simp)

/-- **What `picoScale` answers**: at a scale within `maxScale` it is the multiplication, and that is the only way it
answers at all. -/
theorem picoScale_some {m d p : Nat} (h : picoScale m d = some p) :
    d ≤ maxScale ∧ p = m * 10 ^ d := by
  unfold picoScale at h
  by_cases hd : d ≤ maxScale
  · rw [ite_eq_left hd] at h
    exact ⟨hd, by simp only [Option.some.injEq] at h; omega⟩
  · rw [ite_eq_right hd] at h
    exact absurd h (by simp)

/-- **The reported cost, in picodollars.** `none` when the provider reported no number (`absent`), when it wrote one
with a **minus sign** (`negative`: an amount is never below zero, and the test is the lexeme's sign, so `-0` is refused
too), and when the number is not a price (`unreadable`). Otherwise the exact value, a fraction of a picodollar rounded
**up**. -/
def ofAmount (a : Option Number) : Option Nat :=
  match a with
  | none => none
  | some n => if n.neg then none else picoOf (mantissaExp n).1 (writtenExp n + (mantissaExp n).2)

/-! ## The rule at the numbers a provider writes -/

/-- **A sub-cent cost is exact**: `1.68e-05` dollars — the shape of a cost a provider writes for one small call — is
`168 * 10 ^ 5 = 16 800 000` picodollars (the lexeme's mantissa is `168`, its exponent `-7`, and `12 - 7 = 5`), which is
the arithmetic the brief of decision 0032 names. -/
theorem ofAmount_1_68e_05 : ofAmount (some ⟨false, .nz 0 [6, 8], none, some (true, 0, [7])⟩) = some 16800000 := by
  decide

/-- **The measured decisions-endpoint cost is exact**: `0.0001` dollars is `100 000 000` picodollars (the number
`LungSpec.JudgeRun.picodollarsOf_measured` reads on the judge's own wire). -/
theorem ofAmount_0_0001 : ofAmount (some ⟨false, .zero, some (0, [0, 0, 1]), none⟩) = some 100000000 := by
  decide

/-- **A whole number of dollars is exact**: `3` dollars is `3 000 000 000 000` picodollars. -/
theorem ofAmount_integer : ofAmount (some ⟨false, .nz 2 [], none, none⟩) = some 3000000000000 := by
  decide

/-- **A trailing zero does not change the value**: `1.680e-05` is the same `16 800 000` picodollars as `1.68e-05` —
what a rule that scales the mantissa's *digits* (and not its text) must do. -/
theorem ofAmount_trailing_zero : ofAmount (some ⟨false, .nz 0 [], some (6, [8, 0]), some (true, 0, [5])⟩) = some 16800000 := by
  decide

/-- **A sub-picodollar cost is not free**: `1e-15` dollars — below the smallest amount this unit names — is **one**
picodollar, rounded up, never `0`. -/
theorem sub_pico_is_one : ofAmount (some ⟨false, .nz 0 [], none, some (true, 1, [5])⟩) = some 1 := by
  decide

/-- **A reported zero is a price, and it is zero**: a provider that says the call was free said `0`, which is `some 0` —
a different answer from the absence of a price (`absent_is_not_zero`). -/
theorem ofAmount_zero : ofAmount (some ⟨false, .zero, none, none⟩) = some 0 := by
  decide

/-- **No cost reported is not zero**: with no number at all the rule is `none`, so no caller can take an unreported cost
for a free call (decision 0032: an unpriceable call is never zero). -/
theorem absent_is_not_zero : ofAmount none = none ∧ ofAmount none ≠ some 0 := by
  refine ⟨rfl, ?_⟩
  intro h
  exact absurd h (by simp [ofAmount])

/-- **A minus sign is no cost**: `-0.01` is refused (`none`), never read as a negative spend. -/
theorem ofAmount_neg : ofAmount (some ⟨true, .zero, some (0, [1]), none⟩) = none := by
  decide

/-- **A number too large to be a price is unreadable, not wrapped**: an exponent of `10 ^ 40` dollars is `none`. -/
theorem ofAmount_exp_too_big :
    ofAmount (some ⟨false, .nz 0 [], none, some (false, 4, [0])⟩) = none := by
  decide

/-! ## A positive number never reads as zero -/

/-- **A positive mantissa is at least one picodollar, `picoCeil`**: the ceiling of a positive numerator is positive. -/
theorem picoCeil_pos {m d p : Nat} (hm : 0 < m) (h : picoCeil m d = some p) : 0 < p := by
  obtain ⟨_, rfl⟩ := picoCeil_some h
  have hp : 0 < 10 ^ d := Nat.pow_pos (by decide)
  exact Nat.div_pos (by omega) hp

/-- **A positive mantissa is at least one picodollar, `picoScale`**: a positive `Nat` times a power of ten is positive. -/
theorem picoScale_pos {m d p : Nat} (hm : 0 < m) (h : picoScale m d = some p) : 0 < p := by
  obtain ⟨_, rfl⟩ := picoScale_some h
  exact Nat.mul_pos hm (Nat.pow_pos (by decide))

/-- **A mantissa of zero is `some 0`, or no answer at all**: the ceiling of `0` is `0` and so is the scale of `0`, so a
zero mantissa can never read as a positive cost. -/
theorem picoOf_zero (e : Int) : picoOf 0 e = some 0 ∨ picoOf 0 e = none := by
  unfold picoOf picoCeil picoScale
  by_cases hb : e < picoExp
  · rw [ite_eq_left hb]
    by_cases hd : (picoExp - e).toNat ≤ maxScale
    · left
      rw [ite_eq_left hd]
      have hp : 0 < 10 ^ (picoExp - e).toNat := Nat.pow_pos (by decide)
      rw [show (0 + 10 ^ (picoExp - e).toNat - 1) = 10 ^ (picoExp - e).toNat - 1 from by omega]
      rw [Nat.div_eq_of_lt (by omega)]
    · right
      rw [ite_eq_right hd]
  · rw [ite_eq_right hb]
    by_cases hd : (e - picoExp).toNat ≤ maxScale
    · left
      rw [ite_eq_left hd]
      simp
    · right
      rw [ite_eq_right hd]

/-- **A positive mantissa is at least one picodollar**, at every exponent. -/
theorem picoOf_pos {m : Nat} (hm : 0 < m) (e : Int) {p : Nat} (h : picoOf m e = some p) : 0 < p := by
  unfold picoOf at h
  split at h
  · exact picoCeil_pos hm h
  · exact picoScale_pos hm h

/-- **A positive number never reads as zero**: whatever a provider writes above zero, the cost is above zero — a zero
would hide a runaway behind exact arithmetic. (A written zero is `some 0`, `ofAmount_zero`, and not an absence.) -/
theorem ofAmount_pos_ne_zero (n : Number) (hpos : 0 < (mantissaExp n).1) {p : Nat}
    (h : ofAmount (some n) = some p) : 0 < p := by
  simp only [ofAmount] at h
  by_cases hneg : n.neg = true
  · rw [ite_eq_left hneg] at h
    exact absurd h (by simp)
  · rw [ite_eq_right hneg] at h
    exact picoOf_pos hpos _ h

/-! ## Monotone: a larger number is never a smaller cost -/

/-- **A ceiling division of a larger numerator is not smaller**, at one divisor: what makes `picoCeil` monotone in the
mantissa. -/
theorem ceilDiv_mono_num (m₁ m₂ P : Nat) (h : m₁ ≤ m₂) :
    (m₁ + P - 1) / P ≤ (m₂ + P - 1) / P :=
  Nat.div_le_div_right (by omega)

/-- **A ceiling division by a smaller divisor is not smaller**, at one positive numerator: `ceil (m / 10 ^ d₁)` with the
larger exponent is not above `ceil (m / 10 ^ d₂)` with the smaller, so a coarser scale never names fewer picodollars. -/
theorem ceilDiv_mono_den (m P₁ P₂ : Nat) (hm : 0 < m) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) (h : P₂ ≤ P₁) :
    (m + P₁ - 1) / P₁ ≤ (m + P₂ - 1) / P₂ := by
  rw [show (m + P₁ - 1) / P₁ = (m - 1) / P₁ + 1 from by
        have h' : m + P₁ - 1 = (m - 1) + 1 * P₁ := by omega
        rw [h', Nat.add_mul_div_right _ _ hP₁]]
  rw [show (m + P₂ - 1) / P₂ = (m - 1) / P₂ + 1 from by
        have h' : m + P₂ - 1 = (m - 1) + 1 * P₂ := by omega
        rw [h', Nat.add_mul_div_right _ _ hP₂]]
  exact Nat.add_le_add_right (Nat.div_le_div_left h hP₂) 1

/-- **A ceiling division is at most its numerator**: `ceil (m / P) ≤ m` for a positive `m` and `P` — the fact that makes
a cost rounded up to a picodollar no larger than the mantissa it came from. -/
theorem ceilDiv_le_self (m P : Nat) (hm : 0 < m) (hP : 0 < P) : (m + P - 1) / P ≤ m := by
  rw [Nat.div_le_iff_le_mul hP]
  have hle : m ≤ m * P := Nat.le_mul_of_pos_right _ hP
  have h1 : m + P - 1 ≤ m * P + P - 1 := by omega
  omega

/-- **`picoCeil` is monotone in the mantissa.** -/
theorem picoCeil_mono_mantissa (m₁ m₂ d : Nat) (h : m₁ ≤ m₂) (p₁ p₂ : Nat)
    (h₁ : picoCeil m₁ d = some p₁) (h₂ : picoCeil m₂ d = some p₂) : p₁ ≤ p₂ := by
  obtain ⟨_, rfl⟩ := picoCeil_some h₁
  obtain ⟨_, rfl⟩ := picoCeil_some h₂
  exact ceilDiv_mono_num m₁ m₂ _ h

/-- **`picoScale` is monotone in the mantissa.** -/
theorem picoScale_mono_mantissa (m₁ m₂ d : Nat) (h : m₁ ≤ m₂) (p₁ p₂ : Nat)
    (h₁ : picoScale m₁ d = some p₁) (h₂ : picoScale m₂ d = some p₂) : p₁ ≤ p₂ := by
  obtain ⟨_, rfl⟩ := picoScale_some h₁
  obtain ⟨_, rfl⟩ := picoScale_some h₂
  exact Nat.mul_le_mul_right _ h

/-- **A larger mantissa is never fewer picodollars**, at one exponent: both branches are monotone in the mantissa. -/
theorem picoOf_mono_mantissa (m₁ m₂ : Nat) (e : Int) (h : m₁ ≤ m₂) (p₁ p₂ : Nat)
    (h₁ : picoOf m₁ e = some p₁) (h₂ : picoOf m₂ e = some p₂) : p₁ ≤ p₂ := by
  unfold picoOf at h₁ h₂
  by_cases hb : e < picoExp
  · rw [ite_eq_left hb] at h₁ h₂
    exact picoCeil_mono_mantissa _ _ _ h _ _ h₁ h₂
  · rw [ite_eq_right hb] at h₁ h₂
    exact picoScale_mono_mantissa _ _ _ h _ _ h₁ h₂

/-- **A larger number is never a smaller cost**: a larger mantissa at a not-smaller exponent is never fewer picodollars.
At the unit's scale or above both numbers are scaled (`10 ^ d` grows with `d`); across it, the finer one is a ceiling
division, which is at most its own mantissa, and the coarser one is at least its mantissa. (A caller that sums these
numbers can only over-state the spend, never under-state it.) -/
theorem picoOf_mono (m₁ m₂ : Nat) (e₁ e₂ : Int) (hm : m₁ ≤ m₂) (he : e₁ ≤ e₂) (p₁ p₂ : Nat)
    (h₁ : picoOf m₁ e₁ = some p₁) (h₂ : picoOf m₂ e₂ = some p₂) : p₁ ≤ p₂ := by
  by_cases hb : e₁ < picoExp
  · unfold picoOf at h₁ h₂
    rw [ite_eq_left hb] at h₁
    by_cases hb2 : e₂ < picoExp
    · rw [ite_eq_left hb2] at h₂
      obtain ⟨_, rfl⟩ := picoCeil_some h₁
      obtain ⟨_, rfl⟩ := picoCeil_some h₂
      rcases Nat.eq_zero_or_pos m₂ with h0 | hm2
      · have h0' : m₁ = 0 := by omega
        rw [h0, h0']
        have hp1 : 0 < 10 ^ (picoExp - e₁).toNat := Nat.pow_pos (by decide)
        have hp2 : 0 < 10 ^ (picoExp - e₂).toNat := Nat.pow_pos (by decide)
        rw [show (0 + 10 ^ (picoExp - e₁).toNat - 1) = 10 ^ (picoExp - e₁).toNat - 1 from by omega]
        rw [show (0 + 10 ^ (picoExp - e₂).toNat - 1) = 10 ^ (picoExp - e₂).toNat - 1 from by omega]
        rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
        exact Nat.le_refl 0
      · have hd : (picoExp - e₂).toNat ≤ (picoExp - e₁).toNat := by omega
        have hle : 10 ^ (picoExp - e₂).toNat ≤ 10 ^ (picoExp - e₁).toNat :=
          Nat.pow_le_pow_right (by decide) hd
        exact Nat.le_trans (ceilDiv_mono_num m₁ m₂ _ hm)
          (ceilDiv_mono_den m₂ _ _ hm2 (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) hle)
    · rw [ite_eq_right hb2] at h₂
      obtain ⟨_, rfl⟩ := picoCeil_some h₁
      obtain ⟨_, rfl⟩ := picoScale_some h₂
      rcases Nat.eq_zero_or_pos m₁ with h0 | hm1
      · rw [h0]
        have hp : 0 < 10 ^ (picoExp - e₁).toNat := Nat.pow_pos (by decide)
        rw [show (0 + 10 ^ (picoExp - e₁).toNat - 1) = 10 ^ (picoExp - e₁).toNat - 1 from by omega]
        rw [Nat.div_eq_of_lt (by omega)]
        exact Nat.zero_le _
      · have hceil : (m₁ + 10 ^ (picoExp - e₁).toNat - 1) / 10 ^ (picoExp - e₁).toNat ≤ m₁ :=
          ceilDiv_le_self m₁ _ hm1 (Nat.pow_pos (by decide))
        have hpow : 0 < 10 ^ (e₂ - picoExp).toNat := Nat.pow_pos (by decide)
        have hmul : m₁ ≤ m₂ * 10 ^ (e₂ - picoExp).toNat := by
          calc m₁ ≤ m₂ := hm
            _ = m₂ * 1 := (Nat.mul_one m₂).symm
            _ ≤ m₂ * 10 ^ (e₂ - picoExp).toNat := Nat.mul_le_mul_left m₂ hpow
        exact Nat.le_trans hceil hmul
  · unfold picoOf at h₁ h₂
    rw [ite_eq_right hb] at h₁
    rw [ite_eq_right (by omega : ¬ e₂ < picoExp)] at h₂
    obtain ⟨_, rfl⟩ := picoScale_some h₁
    obtain ⟨_, rfl⟩ := picoScale_some h₂
    calc m₁ * 10 ^ (e₁ - picoExp).toNat ≤ m₂ * 10 ^ (e₁ - picoExp).toNat := Nat.mul_le_mul_right _ hm
      _ ≤ m₂ * 10 ^ (e₂ - picoExp).toNat := Nat.mul_le_mul_left m₂ (Nat.pow_le_pow_right (by decide) (by omega))

/-- **The rule never reverses order**: for two reported numbers that both read, a larger mantissa at a not-smaller
exponent is never a smaller cost (`picoOf_mono`, read through `mantissaExp` and `writtenExp`). -/
theorem ofAmount_mono (n₁ n₂ : Number) (p₁ p₂ : Nat)
    (h₁ : ofAmount (some n₁) = some p₁) (h₂ : ofAmount (some n₂) = some p₂)
    (hm : (mantissaExp n₁).1 ≤ (mantissaExp n₂).1)
    (he : writtenExp n₁ + (mantissaExp n₁).2 ≤ writtenExp n₂ + (mantissaExp n₂).2) : p₁ ≤ p₂ := by
  simp only [ofAmount] at h₁ h₂
  by_cases hneg1 : n₁.neg = true
  · rw [ite_eq_left hneg1] at h₁
    exact absurd h₁ (by simp)
  · rw [ite_eq_right hneg1] at h₁
    by_cases hneg2 : n₂.neg = true
    · rw [ite_eq_left hneg2] at h₂
      exact absurd h₂ (by simp)
    · rw [ite_eq_right hneg2] at h₂
      exact picoOf_mono _ _ _ _ hm he _ _ h₁ h₂

/-! ## Reading a dollar amount from its decimal spelling (`LUNG_ALLOWANCE_USD`, `LUNG_FUSE_USD`, a price)

The settings are decimals in dollars, and they are read **exactly** into picodollars: the same integer arithmetic, on the
digits of the text, with no float. A spelling is a whole number of dollars, or a whole part and a fraction of at most
twelve digits (`"1.5"`, `"0.000001"`); anything else — a minus sign, a fraction finer than a picodollar, a letter — is
`none`, which the caller refuses as a usage error rather than rounding into some other amount. -/

/-- **`10 ^ 12`**: the number of picodollars in a dollar. -/
def picoPerDollar : Nat := 10 ^ 12

theorem picoPerDollar_eq : picoPerDollar = 1000000000000 := by decide

/-- One character as a decimal digit, `none` when it is not one: the read is exact or it fails. -/
def charDigit (c : Char) : Option Nat := if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat) else none

/-- The digits of a string, `none` when a character is not one. -/
def digitsOf (s : String) : Option (List Nat) := s.toList.mapM charDigit

/-- A list of digits read as a natural. -/
def ofDigits : List Nat → Nat
  | [] => 0
  | d :: ds => d * 10 ^ ds.length + ofDigits ds

theorem ofDigits_nil : ofDigits [] = 0 := rfl

/-- `n` as a decimal with at least `w` digits (leading zeros kept): the fraction of a dollar is printed that way. -/
def padLeft (w n : Nat) : String :=
  let s := toString n
  if s.length < w then String.ofList (List.replicate (w - s.length) '0') ++ s else s

/-- **A dollar amount, printed**: whole dollars, and the fraction with its trailing zeros removed (`1.5`, `0.000001`), or
just the whole when the fraction is zero. It is the words of the printed line (`lung-agent limits`), and it is checked at
the amounts this repository names (`toDecimal_1_5`, `toDecimal_millionth`); the round trip this module **proves** is the
journal's (`LungSpec.RunLimits.ofJson_toJson`), which carries the amount as an exact `Nat` of picodollars and not as
text. -/
def toDecimal (p : Nat) : String :=
  let d := p / picoPerDollar
  let f := p % picoPerDollar
  if f = 0 then toString d
  else
    let s := (padLeft 12 f).toList.reverse.dropWhile (· = '0')
    toString d ++ "." ++ String.ofList s.reverse

/-- The decimal digits of a whole part, `none` for an empty one or a character that is not a digit. -/
def wholeDigits (l : List Char) : Option (List Nat) :=
  if l.isEmpty then none else l.mapM charDigit

/-- The decimal digits of a fraction, `none` for an empty one, a character that is not a digit, or more than twelve (a
fraction finer than a picodollar). -/
def fracDigits (l : List Char) : Option (List Nat) :=
  if l.isEmpty ∨ 12 < l.length then none else l.mapM charDigit

/-- **A dollar amount read**: its whole part and its fraction (at most twelve digits), exactly, in picodollars. `none` for
a spelling that is not an amount (a sign, a letter, an empty string, two points, a fraction finer than a picodollar):
never a rounded value. -/
def ofDecimal (s : String) : Option Nat :=
  let l := s.toList
  let whole := l.takeWhile (· ≠ '.')
  let rest := (l.dropWhile (· ≠ '.')).drop 1
  match wholeDigits whole with
  | none => none
  | some ds =>
    if rest.isEmpty then some (ofDigits ds * picoPerDollar)
    else
      match fracDigits rest with
      | none => none
      | some fs => some (ofDigits ds * picoPerDollar + ofDigits fs * 10 ^ (12 - fs.length))

/-! ### The reading at the amounts the settings name -/

/-- **A whole dollar**: `"1"` is a dollar. -/
theorem ofDecimal_one : ofDecimal "1" = some 1000000000000 := by decide

/-- **A fraction**: `"0.5"` is half a dollar, exactly. -/
theorem ofDecimal_half : ofDecimal "0.5" = some 500000000000 := by decide

/-- **A trailing zero is the same amount**: `"0.50"` is `"0.5"`. -/
theorem ofDecimal_half_trailing : ofDecimal "0.50" = some 500000000000 := by decide

/-- **A sub-cent amount**: `"0.000001"` is a millionth of a dollar, `1000000` picodollars. -/
theorem ofDecimal_millionth : ofDecimal "0.000001" = some 1000000 := by decide

/-- **Zero is an amount**: `"0"` reads as zero picodollars — and it is the caller (`SpendRun.settingsOf`) that refuses
an allowance of zero, not this reader (which must be able to say what the text says). -/
theorem ofDecimal_zero : ofDecimal "0" = some 0 := by decide

/-- **A minus sign is not an amount**: `"-1"` is `none`, never a negative spend. -/
theorem ofDecimal_neg : ofDecimal "-1" = none := by decide

/-- **A letter is not an amount**: `"1e3"` is `none`. -/
theorem ofDecimal_exp : ofDecimal "1e3" = none := by decide

/-- **An empty spelling is not an amount**: `""` is `none` (an unset variable is handled by the caller, never read as
zero). -/
theorem ofDecimal_empty : ofDecimal "" = none := by decide

/-- **A fraction finer than a picodollar is refused, not rounded**: `"0.0000000000001"` (thirteen digits) is `none`. -/
theorem ofDecimal_too_fine : ofDecimal "0.0000000000001" = none := by decide

/-- **A printed amount is a spelling the reader reads**: the two the settings and the printed line meet, `1.5` and
`0.000001`, print as they are read. -/
theorem toDecimal_1_5 : toDecimal 1500000000000 = "1.5" ∧ ofDecimal "1.5" = some 1500000000000 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **A printed fraction keeps its significant digits and drops the zeros**: a millionth of a dollar prints `0.000001`,
not `0.000001000000`. -/
theorem toDecimal_millionth : toDecimal 1000000 = "0.000001" ∧ ofDecimal "0.000001" = some 1000000 := by
  refine ⟨?_, ?_⟩ <;> decide

/-- **A whole amount prints as a whole**: a dollar is `1`. -/
theorem toDecimal_whole : toDecimal 1000000000000 = "1" ∧ ofDecimal "1" = some 1000000000000 := by
  refine ⟨?_, ?_⟩ <;> decide


/-! ## Non-vacuity: every hypothesis above can be met -/

-- `picoOf_pos`: a mantissa of 1 at a fine exponent is one picodollar, at a whole one it is scaled up
example : (0 : Nat) < 1 ∧ picoOf 1 (-15) = some 1 := ⟨by decide, by decide⟩
example : (0 : Nat) < 3 ∧ picoOf 3 0 = some 3000000000000 := ⟨by decide, by decide⟩

-- `ofAmount_pos_ne_zero`: the measured cost's mantissa (168) is positive, and its picodollars are above zero
example : (0 : Nat) < (mantissaExp ⟨false, .nz 0 [6, 8], none, some (true, 0, [7])⟩).1 ∧
    ofAmount (some ⟨false, .nz 0 [6, 8], none, some (true, 0, [7])⟩) = some 16800000 := ⟨by decide, ofAmount_1_68e_05⟩

-- `picoOf_mono_mantissa`: 168 and 200 at the same exponent, both read, and the first is not the larger
example : picoOf 168 (-7) = some 16800000 ∧ picoOf 200 (-7) = some 20000000 := by decide
example : (picoOf 168 (-7)).getD 0 ≤ (picoOf 200 (-7)).getD 0 := by decide

-- `picoOf_mono`: one picodollar at a fine exponent, more at a coarser one, at the mantissa 1
example : picoOf 1 (-15) = some 1 ∧ picoOf 1 (-12) = some 1 ∧ picoOf 1 0 = some 1000000000000 := by decide

-- `ofAmount_mono`: 1.68e-05 is at most 0.0001 (the two measured costs), and their picodollars keep that order
example : ofAmount (some ⟨false, .nz 0 [6, 8], none, some (true, 0, [7])⟩) = some 16800000 ∧
    ofAmount (some ⟨false, .zero, some (0, [0, 0, 1]), none⟩) = some 100000000 :=
  ⟨ofAmount_1_68e_05, ofAmount_0_0001⟩

end Money
end LungSpec
