module

public import LeanJson.Compat

/-! # Permille: the NUMBER RULE of the Judge wire

Decision 0026: a Judge is a model asked one typed question, and the code turns its answer into the decision. The
answer is a JSON number; this module is the **number rule** and nothing else — how that number becomes a permille.

A `Lean.JsonNumber` is a mantissa (an `Int`) and an exponent (a `Nat`), and its value is `mantissa / 10 ^ exponent`.
`permilleOf` reads that value as **millionths** in integer arithmetic only and returns the **nearest permille**, a
**tie rounding up**: `v = m.toNat * 10 ^ (6 - e)` at an exponent of at most 6 (exact), `v = m.toNat / 10 ^ (e - 6)`
at an exponent above 6 (rounding down), then `v / 1000`, plus one when `v % 1000 ≥ 500`. No float and no `Rat`
(its arithmetic does not reduce well in this Lean), because a probability here is a count and not a real.

A number that is not a probability is `none`: a NEGATIVE mantissa, or a value above 1 (more than 1000 permille).
**Never clamped, never repaired** — the rule refuses, and the caller sees `none`.

The spec is not the code restated. `Reads j v` says, with no division and no rounding in it, what it means for `v`
millionths to be the value of `j`; the theorems bridge spec and code both ways (`millionths_eq_of_reads`,
`reads_of_millionths`, `reads_bounds`, `reads_eq_div`). On that bridge the rule is proved exact at 0 and 1 in every
spelling whose exponent is at most 6 (`(e)`), monotone at **every** exponent (`(d)`), never above 1000 (`(c)`), and
the tie rounds up (`(a)`).
Every theorem with a hypothesis comes with a named witness that the hypothesis can hold.

Pure: no I/O. -/
@[expose] public section

namespace LungSpec
namespace Permille

open LeanJson.Compat (JsonNumber)

/-! ## Scale: the millionth, and the powers of ten it is read with -/

/-- A whole, in millionths: the scale a JSON number is read at. -/
def million : Nat := 1000000

/-- **The two scales multiply out**: `10 ^ e * 10 ^ (6 - e)` is `10 ^ 6` (used to show a spelling at an exponent of
at most 6 reads exactly). -/
theorem pow_six {e : Nat} (he : e ≤ 6) : 10 ^ e * 10 ^ (6 - e) = 10 ^ 6 := by
  rw [← Nat.pow_add, Nat.add_sub_of_le he]

/-- **The scale above 6 splits**: `10 ^ e` is `10 ^ (e - 6) * 10 ^ 6` (used to bring a spelling at an exponent
above 6 back to millionths with one division). -/
theorem pow_split {e : Nat} (he : 6 ≤ e) : 10 ^ e = 10 ^ (e - 6) * 10 ^ 6 := by
  calc 10 ^ e = 10 ^ ((e - 6) + 6) := by rw [Nat.sub_add_cancel he]
    _ = 10 ^ (e - 6) * 10 ^ 6 := Nat.pow_add _ _ _

/-- `10 ^ 6` is a million. -/
theorem pow_six_million : 10 ^ 6 = million := by decide

/-- **A power of ten is a natural**: the mantissa `10 ^ e` — one spelled at an exponent of `e` — has `toNat`
`10 ^ e`. -/
theorem toNat_pow_ten (e : Nat) : ((10 : Int) ^ e).toNat = 10 ^ e := by
  rw [Int.toNat_pow_of_nonneg (by decide)]
  rfl

/-- **A floored quotient is below the next multiple**: `n < (n / d + 1) * d`. -/
theorem lt_div_add_one_mul (n : Nat) {d : Nat} (hd : 0 < d) : n < (n / d + 1) * d := by
  have h1 := Nat.div_add_mod n d
  have h2 := Nat.mod_lt n hd
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d)]
  omega

/-- **A witness that `pow_six`'s hypothesis can hold**: at an exponent of 2, `100 * 10000` is `10 ^ 6`. -/
theorem pow_six_witness : 10 ^ 2 * 10 ^ (6 - 2) = 10 ^ 6 := pow_six (by decide)

/-- **A witness that `pow_split`'s hypothesis can hold**: at an exponent of 9 the scale splits into
`10 ^ 3 * 10 ^ 6`. -/
theorem pow_split_witness : 10 ^ 9 = 10 ^ (9 - 6) * 10 ^ 6 := pow_split (by decide)

/-- **A witness that `lt_div_add_one_mul`'s hypothesis can hold**: the divisor 4 is positive, and 13 is below
`(13 / 4 + 1) * 4`. -/
theorem lt_div_add_one_mul_witness : (0 : Nat) < 4 ∧ 13 < (13 / 4 + 1) * 4 :=
  ⟨by decide, lt_div_add_one_mul 13 (by decide)⟩

/-! ## The rule -/

/-- **The value in millionths**, integer arithmetic only: `m * 10 ^ (6 - e)` when `e ≤ 6` (exact), and a division by
`10 ^ (e - 6)` — rounding **down** — when `e > 6`. A NEGATIVE mantissa gives `none` before any of that. -/
def millionths (mantissa : Int) (exponent : Nat) : Option Nat :=
  if mantissa < 0 then none
  else if exponent ≤ 6 then some (mantissa.toNat * 10 ^ (6 - exponent))
  else some (mantissa.toNat / 10 ^ (exponent - 6))

/-- **The nearest permille of a count in millionths**, a TIE ROUNDING UP: `v / 1000`, plus one when
`v % 1000 ≥ 500`. -/
def roundPermille (v : Nat) : Nat :=
  if v % 1000 ≥ 500 then v / 1000 + 1 else v / 1000

/-- **The NUMBER RULE of the Judge wire**: the nearest permille of a JSON number, ties rounding up. A negative
mantissa, or a value above 1 (more than 1000 permille), is `none`: never clamped, never repaired. -/
def permilleOf (j : JsonNumber) : Option Nat :=
  match millionths j.mantissa j.exponent with
  | none => none
  | some v => if v > million then none else some (roundPermille v)

/-! ## The rounding -/

/-- **Rounding is one division**: the nearest permille, ties up, is `v + 500` divided by 1000. -/
theorem roundPermille_eq_add_div (v : Nat) : roundPermille v = (v + 500) / 1000 := by
  unfold roundPermille
  split <;> omega

/-- **Rounding never reverses order**: a larger count in millionths is never a smaller permille. -/
theorem roundPermille_mono {v₁ v₂ : Nat} (h : v₁ ≤ v₂) : roundPermille v₁ ≤ roundPermille v₂ := by
  rw [roundPermille_eq_add_div, roundPermille_eq_add_div]
  exact Nat.div_le_div_right (by omega)

/-- **A count of at most a million rounds to at most 1000**: a value of at most 1 (a whole) is at most 1000 permille
(a whole). This is why the ceiling of `permilleOf` needs no clamp. -/
theorem roundPermille_le_1000 {v : Nat} (h : v ≤ million) : roundPermille v ≤ 1000 := by
  have hv : v + 500 ≤ 1000000 + 500 := by unfold million at *; omega
  have h3 : (1000000 + 500) / 1000 = 1000 := by decide
  rw [roundPermille_eq_add_div, ← h3]
  exact Nat.div_le_div_right hv

/-- **A witness that `roundPermille_mono`'s hypothesis can hold**: 960000 millionths is at most a million, and at
those two counts the rounding gives 960 and 1000 permille, in that order. -/
theorem roundPermille_mono_witness :
    (960000 : Nat) ≤ million ∧ roundPermille 960000 = 960 ∧ roundPermille million = 1000 :=
  ⟨by decide, by decide, by decide⟩

/-- **A witness that `roundPermille_le_1000`'s hypothesis can hold**: a million millionths — the value 1 — rounds to
1000 permille, which is at most 1000. -/
theorem roundPermille_le_1000_witness : roundPermille million = 1000 ∧ roundPermille million ≤ 1000 :=
  ⟨by decide, roundPermille_le_1000 (Nat.le_refl _)⟩

/-- **The tie, counted**: half a permille in millionths — 500 of them — is 1 permille, not 0. -/
theorem roundPermille_tie_up : roundPermille 500 = 1 := by decide

/-! ## What a permille of a JSON number IS -/

/-- **The reading**: `j` is not negative, and `v` millionths is its value — exactly at an exponent of at most 6, and
in `[v, v + 1)` at an exponent above 6. Stated with no division and no rounding, so it is about the NUMBER, not
about the code that computes it. -/
def Reads (j : JsonNumber) (v : Nat) : Prop :=
  0 ≤ j.mantissa ∧
    ((j.exponent ≤ 6 ∧ j.mantissa.toNat * 10 ^ (6 - j.exponent) = v) ∨
     (6 < j.exponent ∧ v * 10 ^ (j.exponent - 6) ≤ j.mantissa.toNat ∧
       j.mantissa.toNat < (v + 1) * 10 ^ (j.exponent - 6)))

/-- **The order of two numbers, by cross-multiplication**: `j₁`'s value is at most `j₂`'s. No common exponent is
assumed, so this is the general order and not one fixed scale (see `permilleOf_mono`). -/
def ValueLE (j₁ j₂ : JsonNumber) : Prop :=
  j₁.mantissa.toNat * 10 ^ j₂.exponent ≤ j₂.mantissa.toNat * 10 ^ j₁.exponent

/-- **A witness that `Reads`' exact case can be met**: 96 hundredths is 960000 millionths. -/
theorem reads_witness_below : Reads ⟨96, 2⟩ 960000 := by unfold Reads; decide

/-- **A witness that `Reads`' floored case can be met**: 12345678 at an exponent of 9 reads 12345 millionths (the
value is strictly between 12345 and 12346 millionths). -/
theorem reads_witness_above : Reads ⟨12345678, 9⟩ 12345 := by unfold Reads; decide

/-- **A witness that `ValueLE` can be met**: 0.96 is at most 1. -/
theorem valueLE_witness : ValueLE ⟨96, 2⟩ ⟨1, 0⟩ := by unfold ValueLE; decide

/-- **Below the scale**: for a mantissa that is not negative, an exponent of at most 6 gives the exact
multiplication. -/
theorem millionths_below {m : Int} {e : Nat} (hm : 0 ≤ m) (he : e ≤ 6) :
    millionths m e = some (m.toNat * 10 ^ (6 - e)) := by
  have h1 : ¬ m < 0 := by omega
  simp [millionths, h1, he]

/-- **Above the scale**: for a mantissa that is not negative, an exponent above 6 gives the floored
division. -/
theorem millionths_above {m : Int} {e : Nat} (hm : 0 ≤ m) (he : 6 < e) :
    millionths m e = some (m.toNat / 10 ^ (e - 6)) := by
  have h1 : ¬ m < 0 := by omega
  have h2 : ¬ e ≤ 6 := by omega
  simp [millionths, h1, h2]

/-- **A reading below the scale is the exact product.** -/
theorem reads_at_below {j : JsonNumber} {v : Nat} (he : j.exponent ≤ 6) (h : Reads j v) :
    j.mantissa.toNat * 10 ^ (6 - j.exponent) = v := by
  rcases h with ⟨_, h | ⟨h6, _⟩⟩
  · exact h.2
  · omega

/-- **A reading above the scale is bracketed by two consecutive millionths.** -/
theorem reads_at_above {j : JsonNumber} {v : Nat} (he : 6 < j.exponent) (h : Reads j v) :
    v * 10 ^ (j.exponent - 6) ≤ j.mantissa.toNat ∧
      j.mantissa.toNat < (v + 1) * 10 ^ (j.exponent - 6) := by
  rcases h with ⟨_, h | ⟨_, h1, h2⟩⟩
  · omega
  · exact ⟨h1, h2⟩

/-- **The code reads what the spec says**: the millionths of a reading are what `millionths` returns. -/
theorem millionths_eq_of_reads {j : JsonNumber} {v : Nat} (h : Reads j v) :
    millionths j.mantissa j.exponent = some v := by
  have hnn : 0 ≤ j.mantissa := h.1
  by_cases he : j.exponent ≤ 6
  · rw [millionths_below hnn he, reads_at_below he h]
  · have h6 : 6 < j.exponent := by omega
    rw [millionths_above hnn h6, Nat.div_eq_of_lt_le (reads_at_above h6 h).1 (reads_at_above h6 h).2]

/-- **What the code reads is a reading**: every `some v` that `millionths` returns is the value of the number. -/
theorem reads_of_millionths {m : Int} {e v : Nat} (h : millionths m e = some v) :
    Reads ⟨m, e⟩ v := by
  by_cases hneg : m < 0
  · exact absurd h (by simp [millionths, hneg])
  · have hnn : 0 ≤ m := by omega
    by_cases he : e ≤ 6
    · rw [millionths_below hnn he] at h
      refine ⟨hnn, Or.inl ⟨he, ?_⟩⟩
      rw [Option.some.injEq] at h
      rw [← h]
    · have h6 : 6 < e := by omega
      rw [millionths_above hnn h6] at h
      rw [Option.some.injEq] at h
      refine ⟨hnn, Or.inr ⟨h6, ?_, ?_⟩⟩
      · rw [← h]; exact Nat.div_mul_le_self _ _
      · rw [← h]; exact lt_div_add_one_mul _ (Nat.pow_pos (by decide))

/-- **A witness that `millionths_below`'s hypotheses can hold**: the mantissa 96 is not negative and 2 is at most 6,
and at that exponent it reads 960000 millionths. -/
theorem millionths_below_witness : (0 : Int) ≤ 96 ∧ millionths 96 2 = some 960000 :=
  ⟨by decide, millionths_below (by decide) (by decide)⟩

/-- **A witness that `millionths_above`'s hypotheses can hold**: the mantissa 12345678 is not negative and 9 is above
6, and at that exponent it reads 12345 millionths. -/
theorem millionths_above_witness : (0 : Int) ≤ 12345678 ∧ millionths 12345678 9 = some 12345 :=
  ⟨by decide, millionths_above (by decide) (by decide)⟩

/-- **A witness that `reads_at_below`'s hypotheses can hold**: the reading of 96 hundredths at an exponent of 2 is
exactly 960000 millionths. -/
theorem reads_at_below_witness : Reads ⟨96, 2⟩ 960000 ∧
    (⟨96, 2⟩ : JsonNumber).mantissa.toNat * 10 ^ (6 - 2) = 960000 :=
  ⟨reads_witness_below, reads_at_below (by decide) reads_witness_below⟩

/-- **A witness that `reads_at_above`'s hypotheses can hold**: the reading of 12345678 at an exponent of 9 is
bracketed by 12345 and 12346 millionths. -/
theorem reads_at_above_witness :
    Reads ⟨12345678, 9⟩ 12345 ∧ 12345 * 10 ^ (9 - 6) ≤ (⟨12345678, 9⟩ : JsonNumber).mantissa.toNat :=
  ⟨reads_witness_above, (reads_at_above (by decide) reads_witness_above).1⟩

/-- **The reading in cross-multiplied form**: `v * 10^e ≤ M * 10^6 < (v + 1) * 10^e`. This is the form the ceiling
and monotonicity use, because it names no division. -/
theorem reads_bounds {j : JsonNumber} {v : Nat} (h : Reads j v) :
    v * 10 ^ j.exponent ≤ j.mantissa.toNat * 10 ^ 6 ∧
      j.mantissa.toNat * 10 ^ 6 < (v + 1) * 10 ^ j.exponent := by
  by_cases he : j.exponent ≤ 6
  · have hv := reads_at_below he h
    have heq : j.mantissa.toNat * 10 ^ 6 = v * 10 ^ j.exponent := by
      calc j.mantissa.toNat * 10 ^ 6
          = j.mantissa.toNat * (10 ^ (6 - j.exponent) * 10 ^ j.exponent) := by
              rw [Nat.mul_comm (10 ^ (6 - j.exponent)), pow_six he]
        _ = (j.mantissa.toNat * 10 ^ (6 - j.exponent)) * 10 ^ j.exponent :=
              (Nat.mul_assoc _ _ _).symm
        _ = v * 10 ^ j.exponent := by rw [hv]
    constructor
    · rw [heq]
      exact Nat.le_refl _
    · rw [heq]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self v) (Nat.pow_pos (by decide))
  · have h6 : 6 < j.exponent := by omega
    have hb := reads_at_above h6 h
    constructor
    · calc v * 10 ^ j.exponent
          = v * (10 ^ (j.exponent - 6) * 10 ^ 6) := by rw [pow_split (by omega)]
        _ = (v * 10 ^ (j.exponent - 6)) * 10 ^ 6 := (Nat.mul_assoc _ _ _).symm
        _ ≤ j.mantissa.toNat * 10 ^ 6 := Nat.mul_le_mul_right _ hb.1
    · calc j.mantissa.toNat * 10 ^ 6
          < ((v + 1) * 10 ^ (j.exponent - 6)) * 10 ^ 6 :=
            Nat.mul_lt_mul_of_pos_right hb.2 (by decide)
        _ = (v + 1) * (10 ^ (j.exponent - 6) * 10 ^ 6) := Nat.mul_assoc _ _ _
        _ = (v + 1) * 10 ^ j.exponent := by rw [← pow_split (by omega)]

/-- **A reading is unique**: one number has one value at millionths, so two readings of it are the same `v`. -/
theorem reads_unique {j : JsonNumber} {v w : Nat} (h : Reads j v) (h' : Reads j w) : v = w := by
  have hb := reads_bounds h
  have hb' := reads_bounds h'
  rcases Nat.lt_trichotomy v w with hlt | heq | hgt
  · have h2 : (v + 1) * 10 ^ j.exponent ≤ w * 10 ^ j.exponent :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt)
    exact absurd (Nat.lt_of_lt_of_le hb.2 (Nat.le_trans h2 hb'.1)) (Nat.lt_irrefl _)
  · exact heq
  · have h2 : (w + 1) * 10 ^ j.exponent ≤ v * 10 ^ j.exponent :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt)
    exact absurd (Nat.lt_of_lt_of_le hb'.2 (Nat.le_trans h2 hb.1)) (Nat.lt_irrefl _)

/-! ## The rule applied: a reading, and only a reading, gets a permille -/

/-- **A reading at most a million gets its nearest permille**: for a reading `v` of at most a million millionths —
a value of at most 1 — the rule returns exactly the rounding of `v`. -/
theorem permilleOf_of_reads_le {j : JsonNumber} {v : Nat} (h : Reads j v) (hv : v ≤ million) :
    permilleOf j = some (roundPermille v) := by
  have hm := millionths_eq_of_reads h
  have hnot : ¬ v > million := by omega
  unfold permilleOf
  rw [hm]
  simp [hnot]

/-- **A reading above a million is `none`**: for a reading `v` above a million millionths — a value above 1 — the
rule refuses, and does not clamp. -/
theorem permilleOf_of_reads_gt {j : JsonNumber} {v : Nat} (h : Reads j v) (hv : million < v) :
    permilleOf j = none := by
  have hm := millionths_eq_of_reads h
  unfold permilleOf
  rw [hm]
  simp [hv]

/-- **Every permille the rule gives is the rounding of a reading at most a million** — the shape theorem (c) and
(d) both consume. -/
theorem permilleOf_some {j : JsonNumber} {p : Nat} (h : permilleOf j = some p) :
    ∃ v : Nat, Reads j v ∧ v ≤ million ∧ p = roundPermille v := by
  unfold permilleOf at h
  split at h
  · exact absurd h (by simp)
  · rename_i v hm
    split at h
    · exact absurd h (by simp)
    · rename_i hv
      refine ⟨v, reads_of_millionths hm, by omega, ?_⟩
      rw [Option.some.injEq] at h
      exact h.symm

/-- **A negative mantissa gives `none`**, whatever the exponent: the rule refuses before it reads. -/
theorem permilleOf_none_neg {j : JsonNumber} (h : j.mantissa < 0) : permilleOf j = none := by
  have hm : millionths j.mantissa j.exponent = none := by simp [millionths, h]
  unfold permilleOf
  rw [hm]

/-- **The reading is a quotient**: a reading is exactly `M * 10 ^ 6 / 10 ^ e` — the cross-multiplied bounds are what
pin a division down. -/
theorem reads_eq_div {j : JsonNumber} {v : Nat} (h : Reads j v) :
    j.mantissa.toNat * 10 ^ 6 / 10 ^ j.exponent = v := by
  have hb := reads_bounds h
  exact Nat.div_eq_of_lt_le hb.1 hb.2

/-- **Dividing by positive scales keeps the order**: from `a * d ≤ b * c` and positive `c`, `d`, the quotients keep
it. (This is the arithmetic step `permilleOf_mono` takes: the two readings are quotients at the two scales, and their
cross product is the comparison of the values.) -/
theorem le_div_of_mul_le {a b c d : Nat} (hc : 0 < c) (hd : 0 < d) (h : a * d ≤ b * c) :
    a / c ≤ b / d := by
  have h1 : a / c = a * d / (c * d) := by
    rw [Nat.mul_comm a d, Nat.mul_comm c d, Nat.mul_div_mul_left a c hd]
  have h2 : b / d = b * c / (c * d) := by
    rw [Nat.mul_comm b c, Nat.mul_div_mul_left b d hc]
  rw [h1, h2]
  exact Nat.div_le_div_right h

/-- **A witness that `le_div_of_mul_le`'s hypothesis can hold**: with `a = 100`, `b = 40`, `c = 100`, `d = 10` the
hypothesis `a * d ≤ b * c` holds, and the lemma's conclusion follows at those numbers. -/
theorem le_div_of_mul_le_witness : 100 * 10 ≤ 40 * 100 ∧ 100 / 100 ≤ 40 / 10 :=
  ⟨by decide, le_div_of_mul_le (by decide) (by decide) (by decide)⟩

/-- **The value comparison scales**: `ValueLE` at the mantissas is the comparison of the two `M * 10 ^ 6` products. -/
theorem valueLE_scaled {j₁ j₂ : JsonNumber} (h : ValueLE j₁ j₂) :
    j₁.mantissa.toNat * 10 ^ 6 * 10 ^ j₂.exponent ≤ j₂.mantissa.toNat * 10 ^ 6 * 10 ^ j₁.exponent := by
  have h' := Nat.mul_le_mul_right (10 ^ 6) h
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h'

/-! ## Non-vacuity: every hypothesis above can be met

Each `…_witness` below pairs the hypothesis of the theorem it names with that theorem applied at concrete numbers,
so no theorem in this section has a hypothesis nothing satisfies. (The two conditional theorems of `(e)` get their
witnesses in `(e)`, beside them.) -/

/-- **A witness that `millionths_eq_of_reads`'s hypothesis can hold**: 96 hundredths reads 960000 millionths, and the
code returns exactly that. -/
theorem millionths_eq_of_reads_witness :
    Reads ⟨96, 2⟩ 960000 ∧ millionths 96 2 = some 960000 :=
  ⟨reads_witness_below, millionths_eq_of_reads reads_witness_below⟩

/-- **A witness that `reads_of_millionths`'s hypothesis can hold**: the code reading 960000 millionths is a reading of
96 hundredths. -/
theorem reads_of_millionths_witness :
    millionths 96 2 = some 960000 ∧ Reads ⟨96, 2⟩ 960000 :=
  ⟨millionths_below (by decide) (by decide), reads_of_millionths (millionths_below (by decide) (by decide))⟩

/-- **A witness that `reads_bounds`'s hypothesis can hold**: the reading of 96 hundredths is bracketed below by
960000 millionths and above by 960001 of them. -/
theorem reads_bounds_witness :
    Reads ⟨96, 2⟩ 960000 ∧ 960000 * 10 ^ 2 ≤ (⟨96, 2⟩ : JsonNumber).mantissa.toNat * 10 ^ 6 ∧
      (⟨96, 2⟩ : JsonNumber).mantissa.toNat * 10 ^ 6 < (960000 + 1) * 10 ^ 2 := by
  refine ⟨reads_witness_below, (reads_bounds reads_witness_below).1, (reads_bounds reads_witness_below).2⟩

/-- **A witness that `reads_unique`'s hypotheses can hold**: 96 hundredths reads 960000 millionths twice, and the two
readings are equal. -/
theorem reads_unique_witness :
    Reads ⟨96, 2⟩ 960000 ∧ Reads ⟨96, 2⟩ 960000 ∧ 960000 = 960000 :=
  ⟨reads_witness_below, reads_witness_below, by decide⟩

/-- **A witness that `reads_eq_div`'s hypothesis can hold**: the reading of 96 hundredths is the quotient
`96 * 10 ^ 6 / 100`. -/
theorem reads_eq_div_witness :
    Reads ⟨96, 2⟩ 960000 ∧ (⟨96, 2⟩ : JsonNumber).mantissa.toNat * 10 ^ 6 / 10 ^ 2 = 960000 :=
  ⟨reads_witness_below, reads_eq_div reads_witness_below⟩

/-- **A witness that `valueLE_scaled`'s hypothesis can hold**: 0.96 is at most 1, and the two `M * 10 ^ 6` products
keep that order. -/
theorem valueLE_scaled_witness :
    ValueLE ⟨96, 2⟩ ⟨1, 0⟩ ∧
      (⟨96, 2⟩ : JsonNumber).mantissa.toNat * 10 ^ 6 * 10 ^ 0 ≤
        (⟨1, 0⟩ : JsonNumber).mantissa.toNat * 10 ^ 6 * 10 ^ 2 :=
  ⟨valueLE_witness, valueLE_scaled valueLE_witness⟩

/-- **A witness that `permilleOf_of_reads_le`'s hypotheses can hold**: 0.96 reads 960000 millionths, at most a
million, and the rule gives 960 permille. -/
theorem permilleOf_of_reads_le_witness :
    Reads (⟨96, 2⟩ : JsonNumber) 960000 ∧ 960000 ≤ million ∧ permilleOf (⟨96, 2⟩ : JsonNumber) = some 960 :=
  ⟨reads_witness_below, by decide, permilleOf_of_reads_le reads_witness_below (by decide)⟩

/-- **A witness that `permilleOf_of_reads_gt`'s hypotheses can hold**: 1.5 reads 1500000 millionths, above a million,
and the rule gives `none`. -/
theorem permilleOf_of_reads_gt_witness :
    Reads (⟨15, 1⟩ : JsonNumber) 1500000 ∧ million < 1500000 ∧ permilleOf (⟨15, 1⟩ : JsonNumber) = none :=
  ⟨by unfold Reads; decide,
   by decide,
   permilleOf_of_reads_gt (show Reads (⟨15, 1⟩ : JsonNumber) 1500000 from by unfold Reads; decide) (by decide)⟩

/-- **A witness that `permilleOf_some`'s hypothesis can hold**: 1 reads, and its 1000 permille is the rounding of a
reading of at most a million millionths. -/
theorem permilleOf_some_witness :
    permilleOf (1 : JsonNumber) = some 1000 ∧ ∃ v : Nat, Reads (1 : JsonNumber) v ∧ v ≤ million ∧ 1000 = roundPermille v :=
  ⟨by decide, permilleOf_some (by decide)⟩

/-- **A witness that `permilleOf_none_neg`'s hypothesis can hold**: the mantissa -1 is negative and that number reads
`none`. -/
theorem permilleOf_none_neg_witness : (-1 : Int) < 0 ∧ permilleOf (⟨-1, 2⟩ : JsonNumber) = none :=
  ⟨by decide, permilleOf_none_neg (by decide)⟩

/-! ## (a) The concrete cases -/

/-- **(a)** The number 0 reads as 0 permille. -/
theorem permilleOf_zero : permilleOf (0 : JsonNumber) = some 0 := by decide

/-- **(a)** The number 1 reads as 1000 permille: a whole. -/
theorem permilleOf_one : permilleOf (1 : JsonNumber) = some 1000 := by decide

/-- **(a)** The number 0.96 (96 hundredths) reads as 960 permille. -/
theorem permilleOf_96_hundredths : permilleOf (⟨96, 2⟩ : JsonNumber) = some 960 := by decide

/-- **(a)** The number 0.0005 reads as **1** permille: the TIE ROUNDS UP. -/
theorem permilleOf_tie_up : permilleOf (⟨5, 4⟩ : JsonNumber) = some 1 := by decide

/-- **(a)** The number 0.0004 reads as 0 permille: below the tie, it rounds down. -/
theorem permilleOf_tie_down : permilleOf (⟨4, 4⟩ : JsonNumber) = some 0 := by decide

/-! ## (b) What is not a probability is `none` -/

/-- **(b)** The negative number -1 gives `none`: never clamped, never repaired. -/
theorem permilleOf_neg_one : permilleOf (⟨-1, 0⟩ : JsonNumber) = none := by decide

/-- **(b)** The number 2 is above 1 and gives `none`: it is neither clamped to 1000 nor repaired. -/
theorem permilleOf_two : permilleOf (2 : JsonNumber) = none := by decide

/-- **(b)** The number 2.5 is above 1 with a fraction, and gives `none`. -/
theorem permilleOf_two_point_five : permilleOf (⟨25, 1⟩ : JsonNumber) = none := by decide

/-- **(b)**, in general: a negative mantissa is `none` at every exponent. -/
theorem permilleOf_neg {m : Int} {e : Nat} (h : m < 0) : permilleOf (⟨m, e⟩ : JsonNumber) = none :=
  permilleOf_none_neg h

/-- **A witness that `permilleOf_neg`'s hypothesis can hold**: the mantissa -1 is negative and, at an exponent of 2,
reads `none`. -/
theorem permilleOf_neg_witness : (-1 : Int) < 0 ∧ permilleOf (⟨-1, 2⟩ : JsonNumber) = none :=
  ⟨by decide, permilleOf_neg (by decide)⟩

/-- **(b)**, in general: a number with a reading `v` above a million millionths — a value above 1 — is `none`,
whatever its exponent. -/
theorem permilleOf_above_one_of_reads {j : JsonNumber} {v : Nat} (h : Reads j v) (hv : million < v) :
    permilleOf j = none :=
  permilleOf_of_reads_gt h hv

/-- **A witness that `permilleOf_above_one_of_reads`'s hypothesis can hold**: 1.5 (a mantissa of 15 at an exponent of
1) reads 1500000 millionths, above a million, and is `none`. -/
theorem permilleOf_above_one_witness :
    permilleOf (⟨15, 1⟩ : JsonNumber) = none ∧ Reads (⟨15, 1⟩ : JsonNumber) 1500000 ∧ million < 1500000 := by
  refine ⟨by decide, by unfold Reads; decide, by decide⟩

/-! ## (c) Never above a whole -/

/-- **(c)** Whenever the result is `some p`, `p ≤ 1000`. There is no clamp in `permilleOf`: the ceiling comes from
`permilleOf_some` (every `some` is the rounding of a reading of at most a million). -/
theorem permilleOf_le_1000 {j : JsonNumber} {p : Nat} (h : permilleOf j = some p) : p ≤ 1000 := by
  obtain ⟨v, _, hv, hp⟩ := permilleOf_some h
  rw [hp]
  exact roundPermille_le_1000 hv

/-- **A witness that `permilleOf_le_1000`'s hypothesis can hold**: 1 reads as 1000 permille. -/
theorem permilleOf_le_1000_witness : ∃ p : Nat, permilleOf (1 : JsonNumber) = some p ∧ p ≤ 1000 :=
  ⟨1000, permilleOf_one, by decide⟩

/-! ## (d) Monotone -/

/-- **(d)** Monotone at **every** exponent, not only a fixed one: for two numbers that both read, the smaller value
never gives the larger permille. `ValueLE` compares the values by cross-multiplication, so no common exponent is
assumed; the two `some` hypotheses are what make the mantissas non-negative, hence `ValueLE` a comparison of values
rather than of `toNat`s. -/
theorem permilleOf_mono {j₁ j₂ : JsonNumber} {p₁ p₂ : Nat}
    (h₁ : permilleOf j₁ = some p₁) (h₂ : permilleOf j₂ = some p₂) (hle : ValueLE j₁ j₂) : p₁ ≤ p₂ := by
  obtain ⟨v₁, r₁, _, hp₁⟩ := permilleOf_some h₁
  obtain ⟨v₂, r₂, _, hp₂⟩ := permilleOf_some h₂
  have e₁ := reads_eq_div r₁
  have e₂ := reads_eq_div r₂
  have hv : v₁ ≤ v₂ := by
    rw [← e₁, ← e₂]
    exact le_div_of_mul_le (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) (valueLE_scaled hle)
  rw [hp₁, hp₂]
  exact roundPermille_mono hv

/-- **A witness that `permilleOf_mono`'s hypotheses can hold together**: 0.96 and 1 both read, 0.96 is the smaller
value, and 960 is at most 1000. -/
theorem permilleOf_mono_witness :
    permilleOf (0.96 : JsonNumber) = some 960 ∧ permilleOf (1 : JsonNumber) = some 1000 ∧
      ValueLE (0.96 : JsonNumber) (1 : JsonNumber) ∧ (960 : Nat) ≤ 1000 := by
  refine ⟨permilleOf_96_hundredths, permilleOf_one, ?_, by decide⟩
  unfold ValueLE
  decide

/-! ## (e) Zero and one are exact in every spelling -/

/-- **(e)** Zero, at any exponent of at most 6, is exactly `some 0`: 0.0 and 0.000000 alike. -/
theorem permilleOf_zero_spelled (e : Nat) (he : e ≤ 6) : permilleOf (⟨0, e⟩ : JsonNumber) = some 0 := by
  have hm : millionths 0 e = some 0 := by
    rw [millionths_below (by decide) he]
    congr 1
    simp
  unfold permilleOf
  rw [hm]
  decide

/-- **(e)** One, at any exponent of at most 6, is exactly `some 1000`: 1.0 and 1.000000 alike, because the mantissa
`10 ^ e` reads exactly a million millionths, and a million is a whole. -/
theorem permilleOf_one_spelled (e : Nat) (he : e ≤ 6) :
    permilleOf (⟨(10 : Int) ^ e, e⟩ : JsonNumber) = some 1000 := by
  have hpos : (0 : Int) ≤ (10 : Int) ^ e := Int.le_of_lt (Int.pow_pos (by decide))
  have htoNat := toNat_pow_ten e
  have hm : millionths ((10 : Int) ^ e) e = some million := by
    rw [millionths_below hpos he, htoNat, pow_six he, pow_six_million]
  unfold permilleOf
  rw [hm]
  decide

/-- **A witness that `permilleOf_zero_spelled`'s hypothesis can hold**: 3 is an exponent of at most 6, and zero
spelled at it is `some 0`. -/
theorem permilleOf_zero_spelled_witness : 3 ≤ 6 ∧ permilleOf (⟨0, 3⟩ : JsonNumber) = some 0 :=
  ⟨by decide, permilleOf_zero_spelled 3 (by decide)⟩

/-- **A witness that `permilleOf_one_spelled`'s hypothesis can hold**: 3 is an exponent of at most 6, and one spelled
at it (a mantissa of 1000) is `some 1000`. -/
theorem permilleOf_one_spelled_witness : 3 ≤ 6 ∧ permilleOf (⟨(10 : Int) ^ 3, 3⟩ : JsonNumber) = some 1000 :=
  ⟨by decide, permilleOf_one_spelled 3 (by decide)⟩

/-- **(e)** One spelled 1.0 (a mantissa of 10 at an exponent of 1) is `some 1000`. -/
theorem permilleOf_one_point_zero : permilleOf (⟨10, 1⟩ : JsonNumber) = some 1000 := by decide

/-- **(e)** One spelled 1.000 is `some 1000`. -/
theorem permilleOf_one_point_three_zeros : permilleOf (⟨1000, 3⟩ : JsonNumber) = some 1000 := by decide

/-- **(e)** Zero spelled 0.0 is `some 0`. -/
theorem permilleOf_zero_point_zero : permilleOf (⟨0, 1⟩ : JsonNumber) = some 0 := by decide

/-- **(e)** Zero spelled 0.000000 is `some 0`, the widest spelling the rule reads exactly. -/
theorem permilleOf_zero_six_zeros : permilleOf (⟨0, 6⟩ : JsonNumber) = some 0 := by decide

/-- **(a)** An exponent above 6 (12345678 at exponent 9, i.e. 12345 millionths) rounds to 12 permille. -/
theorem permilleOf_above_six_witness : permilleOf (⟨12345678, 9⟩ : JsonNumber) = some 12 := by decide

end Permille
end LungSpec

end
