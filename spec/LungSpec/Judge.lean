module

/-! # Judge: the model judges, the code decides
Decision 0026: a Judge is a fast, cheap model asked one typed question, and a **truth table in `spec/`** turns its
answer into the decision. `Thresholds` is the band in permille naturals (0 to 1000, never floats), `tri p` the band `p`
falls in, `Judgment` what came back — `answer p`, or `failed`, an ERROR and never an answer — and `decide1`/`decide2`
apply a total table and **fail closed**: a failed call gives `unjudged`, never a table row and never an accept. -/

@[expose] public section

namespace LungSpec
namespace Judge
/-- A verdict's band: `no` below, `yes` above, `unsettled` between. Ordered `no < unsettled < yes`. -/
inductive Tri where
  | no
  | unsettled
  | yes
  deriving Repr, DecidableEq
namespace Tri
/-- The order as a number: `no` is 0, `unsettled` 1, `yes` 2. -/
def rank (v : Tri) : Nat := match v with | no => 0 | unsettled => 1 | yes => 2
instance : LE Tri := ⟨fun a b => a.rank ≤ b.rank⟩
instance : LT Tri := ⟨fun a b => a.rank < b.rank⟩
end Tri
/-- The ends of the band in permille (0 to 1000): `hi` or more is `yes`, `lo` or less `no`, between them the band. -/
structure Thresholds where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq
namespace Thresholds
/-- **Well formed**: there is a band between the two ends (`lo < hi`) and `hi` is no more than a whole. -/
def WellFormed (t : Thresholds) : Prop := t.lo < t.hi ∧ t.hi ≤ 1000
/-- The captain's thresholds (decision 0026): 0.3 and 0.7, held as permille naturals. -/
def default : Thresholds := ⟨300, 700⟩
/-- The defaults are well formed: a band from 300 to 700 permille. -/
theorem default_wellFormed : default.WellFormed := ⟨by decide, by decide⟩
/-- `p`'s band, **decided in this order**: `yes` when `hi ≤ p` first, else `no` when `p ≤ lo`, else `unsettled`
(only a misconfigured pair, one with no band, could make the order matter). -/
def tri (t : Thresholds) (p : Nat) : Tri :=
  if t.hi ≤ p then .yes else if p ≤ t.lo then .no else .unsettled
/-- **`yes` at or above `hi`**: a probability high enough needs no band. -/
theorem tri_yes (t : Thresholds) {p : Nat} (h : t.hi ≤ p) : t.tri p = .yes := by simp [tri, h]
/-- **`no` below the `yes` band**: at or below `lo` and out of the `yes` band is `no`. -/
theorem tri_no_of (t : Thresholds) {p : Nat} (hp : p ≤ t.lo) (hhi : ¬ t.hi ≤ p) : t.tri p = .no := by
  simp [tri, hp, hhi]
/-- **`no` at or below `lo`**: given well-formed thresholds, a probability at or below `lo` is `no`. -/
theorem tri_no (t : Thresholds) (hwf : t.WellFormed) {p : Nat} (hp : p ≤ t.lo) : t.tri p = .no :=
  tri_no_of t hp (by obtain ⟨hlo, _⟩ := hwf; omega)
/-- **`unsettled` in the open band**: strictly between the ends is the band between the verdicts. -/
theorem tri_unsettled (t : Thresholds) {p : Nat} (hlo : t.lo < p) (hhi : p < t.hi) : t.tri p = .unsettled := by
  have h1 : ¬ t.hi ≤ p := by omega
  have h2 : ¬ p ≤ t.lo := by omega
  simp [tri, h1, h2]
/-- **Exactly one band**: every `p` falls in one of the three and in no other. -/
theorem tri_exactly_one (t : Thresholds) (p : Nat) :
    (t.tri p = .yes ∧ t.tri p ≠ .unsettled ∧ t.tri p ≠ .no) ∨
    (t.tri p = .unsettled ∧ t.tri p ≠ .yes ∧ t.tri p ≠ .no) ∨
    (t.tri p = .no ∧ t.tri p ≠ .yes ∧ t.tri p ≠ .unsettled) := by
  by_cases h1 : t.hi ≤ p
  · left; rw [tri_yes t h1]; decide
  · by_cases h2 : p ≤ t.lo
    · right; right; rw [tri_no_of t h2 h1]; decide
    · right; left; rw [tri_unsettled t (by omega) (by omega)]; decide
/-- **Monotone**: a larger `p` is never a smaller band under `no < unsettled < yes`. -/
theorem tri_mono (t : Thresholds) {p q : Nat} (h : p ≤ q) : (t.tri p).rank ≤ (t.tri q).rank := by
  by_cases h1 : t.hi ≤ p
  · rw [tri_yes t h1, tri_yes t (Nat.le_trans h1 h)]; exact Nat.le_refl _
  · by_cases h2 : p ≤ t.lo
    · rw [tri_no_of t h2 h1]; exact Nat.zero_le _
    · rw [tri_unsettled t (by omega) (by omega)]
      by_cases h3 : t.hi ≤ q
      · rw [tri_yes t h3]; decide
      · by_cases h4 : q ≤ t.lo
        · omega
        · rw [tri_unsettled t (by omega) (by omega)]; exact Nat.le_refl _
end Thresholds

/-- What a Judge returned: `answer p`, a probability in permille; `failed`, a call that did not answer (an ERROR). -/
inductive Judgment where
  | answer (p : Nat)
  | failed
  deriving Repr, DecidableEq
/-- **One question's row**, for every type `a`, table and `unjudged`. -/
def decide1 {a : Type} (t : Thresholds) (unjudged : a) (table : Tri → a) : Judgment → a
  | .answer p => table (t.tri p)
  | .failed => unjudged
/-- **Two questions' row**, total over the nine pairs of bands; **fail closed** on either side (see `decide2_failed_left`/`_right`). -/
def decide2 {a : Type} (t : Thresholds) (unjudged : a) (table : Tri → Tri → a) : Judgment → Judgment → a
  | .answer p, .answer q => table (t.tri p) (t.tri q)
  | _, _ => unjudged
/-- **FAIL CLOSED**: a failed call never produces a table row — it is `unjudged`, never an accept (decision 0026). -/
theorem decide1_failed {a : Type} (t : Thresholds) (u : a) (table : Tri → a) : decide1 t u table .failed = u := rfl
/-- **The answer is the table at its band**: one question's row is the row `tri` names. -/
theorem decide1_answer {a : Type} (t : Thresholds) (u : a) (table : Tri → a) (p : Nat) :
    decide1 t u table (.answer p) = table (t.tri p) := rfl
/-- **FAIL CLOSED on the left**: a failed call on either side is `unjudged`, never a row. -/
theorem decide2_failed_left {a : Type} (t : Thresholds) (u : a) (table : Tri → Tri → a) (j : Judgment) :
    decide2 t u table .failed j = u := by cases j <;> rfl
/-- **FAIL CLOSED on the right**: a failed call on either side is `unjudged`, never a row. -/
theorem decide2_failed_right {a : Type} (t : Thresholds) (u : a) (table : Tri → Tri → a) (j : Judgment) :
    decide2 t u table j .failed = u := by cases j <;> rfl

/-! ## Non-vacuity witnesses -/

example : Thresholds.default.WellFormed := Thresholds.default_wellFormed
example : Thresholds.default.tri 700 = .yes := Thresholds.tri_yes Thresholds.default (by decide)
example : Thresholds.default.tri 300 = .no := Thresholds.tri_no_of Thresholds.default (by decide) (by decide)
example : Thresholds.default.tri 200 = .no := Thresholds.tri_no Thresholds.default Thresholds.default_wellFormed (by decide)
example : Thresholds.default.tri 500 = .unsettled := Thresholds.tri_unsettled Thresholds.default (by decide) (by decide)
example : (Thresholds.default.tri 500 = .yes ∧ Thresholds.default.tri 500 ≠ .unsettled ∧ Thresholds.default.tri 500 ≠ .no) ∨
    (Thresholds.default.tri 500 = .unsettled ∧ Thresholds.default.tri 500 ≠ .yes ∧ Thresholds.default.tri 500 ≠ .no) ∨
    (Thresholds.default.tri 500 = .no ∧ Thresholds.default.tri 500 ≠ .yes ∧ Thresholds.default.tri 500 ≠ .unsettled) :=
  Thresholds.tri_exactly_one Thresholds.default 500
example : (Thresholds.default.tri 200).rank ≤ (Thresholds.default.tri 800).rank :=
  Thresholds.tri_mono Thresholds.default (by decide)
example : decide1 Thresholds.default 0 Tri.rank .failed = 0 := decide1_failed Thresholds.default 0 Tri.rank
example : decide1 Thresholds.default 0 Tri.rank (.answer 800) = 2 := by decide
example : decide2 Thresholds.default 0 (fun a b => a.rank + b.rank) .failed (.answer 800) = 0 :=
  decide2_failed_left Thresholds.default 0 (fun a b => a.rank + b.rank) (.answer 800)
example : decide2 Thresholds.default 0 (fun a b => a.rank + b.rank) (.answer 800) .failed = 0 :=
  decide2_failed_right Thresholds.default 0 (fun a b => a.rank + b.rank) (.answer 800)

end Judge
end LungSpec

end
