import Init
/-! # Deadline: when a run must wrap up and when it must stop
`Limit` is a budget in the units a run spends (seconds, calls, tokens) and `soft`, the percent of it at which the
run wraps up: report what it did and what remains while it still can, before `stop` kills it. `Deadline.Limit.phase used` is
`stop` once `used` reaches `budget` (a zero budget at once), else `wrapUp` once `used` is `soft` percent of it, else
`run`. `Phase` is ordered `run < wrapUp < stop`; `Phase.join` is the worse of two and `Deadline.Limit.both` joins one limit
over seconds with another over calls, so the two decide together. Unwired: no `impl/` file imports this. -/
namespace LungSpec
namespace Deadline

/-- A limit: what a run may spend (`budget`) and the percentage of it (`soft`, 1 to 99) at which to wrap up. -/
structure Limit where
  budget : Nat
  soft : Nat
  deriving Repr, DecidableEq

/-- What a run should do next: go on, report and wrap up, or stop. Ordered `run < wrapUp < stop`. -/
inductive Phase where
  | run
  | wrapUp
  | stop
  deriving Repr, DecidableEq
namespace Phase

/-- The order as a number: worse is larger. -/
def rank : Phase → Nat
  | run => 0
  | wrapUp => 1
  | stop => 2
instance : LE Phase := ⟨fun a b => a.rank ≤ b.rank⟩
instance : LT Phase := ⟨fun a b => a.rank < b.rank⟩
/-- **The worse of two phases**: one limit over seconds joined with another over calls. -/
def join (a b : Phase) : Phase := if a.rank ≤ b.rank then b else a
theorem run_lt_wrapUp : Phase.run < Phase.wrapUp := (show (0 : Nat) < 1 from by decide)
theorem wrapUp_lt_stop : Phase.wrapUp < Phase.stop := (show (1 : Nat) < 2 from by decide)
/-- `join` is commutative: the two limits decide in either order. -/
theorem join_comm (a b : Phase) : a.join b = b.join a := by cases a <;> cases b <;> decide
/-- `join` is associative: three limits (seconds, calls, tokens) join in any grouping. -/
theorem join_assoc (a b c : Phase) : (a.join b).join c = a.join (b.join c) := by cases a <;> cases b <;> cases c <;> decide
theorem join_idem (a : Phase) : a.join a = a := by cases a <;> rfl
/-- **`run` is the identity of `join`**: a limit that is nowhere near never worsens the other's phase. -/
theorem join_run (a : Phase) : a.join Phase.run = a := by cases a <;> rfl
end Phase
namespace Limit

/-- A well-formed limit: `soft` is a percentage strictly between 0 and 100. -/
def Valid (l : Limit) : Prop := 1 ≤ l.soft ∧ l.soft ≤ 99
/-- **The phase** of a run that spent `used`: `stop` at the budget (a zero budget at once), `wrapUp` at `soft` percent of it, else `run`. -/
def phase (l : Limit) (used : Nat) : Phase :=
  if l.budget ≤ used then .stop
  else if l.soft * l.budget ≤ used * 100 then .wrapUp
  else .run
/-- The decisions of two limits at once: seconds against one, calls against the other, the worse phase. -/
def both (l₁ l₂ : Limit) (u₁ u₂ : Nat) : Phase := (l₁.phase u₁).join (l₂.phase u₂)
/-- **The two limits decide together**: joined by seconds and calls, or by calls and seconds, the phase is one. -/
theorem both_comm (l₁ l₂ : Limit) (u₁ u₂ : Nat) : l₁.both l₂ u₁ u₂ = l₂.both l₁ u₂ u₁ := by
  unfold both; rw [Phase.join_comm]
/-- **stop is exactly `used ≥ budget`**: the budget is spent and the run is over, whatever `soft` says. -/
theorem phase_stop_iff (l : Limit) (used : Nat) : l.phase used = .stop ↔ l.budget ≤ used := by
  unfold phase; split <;> simp_all <;> split <;> simp_all
/-- **Monotone in `used`**: more of the budget spent is never a better phase. -/
theorem phase_mono (l : Limit) {u v : Nat} (h : u ≤ v) : (l.phase u).rank ≤ (l.phase v).rank := by
  unfold phase
  split <;> split <;> (try split) <;> (try split) <;> simp only [Phase.rank] <;> omega
/-- **A fresh run is `run`**: nothing spent and a budget to spend is `run`, not `wrapUp` and not `stop`. -/
theorem phase_zero (l : Limit) (hv : l.Valid) (hb : 0 < l.budget) : l.phase 0 = .run := by
  have h2 : ¬ l.soft * l.budget ≤ 0 * 100 := by
    have hp : 0 < l.soft * l.budget := Nat.mul_pos (by have := hv.1; omega) hb
    omega
  simp [phase, show ¬ l.budget ≤ 0 by omega, h2]
/-- **`wrapUp` is reachable before `stop`**: while the soft threshold is under the budget, the rounded-up percent `⌈soft * budget / 100⌉` is `wrapUp` and not yet `stop`. -/
theorem wrapUp_reachable (l : Limit) (h : l.soft * l.budget + 100 ≤ 100 * l.budget) :
    ∃ used, l.phase used = .wrapUp := by
  refine ⟨(l.soft * l.budget + 99) / 100, ?_⟩
  have hnot : ¬ l.budget ≤ (l.soft * l.budget + 99) / 100 := by omega
  have hge : l.soft * l.budget ≤ (l.soft * l.budget + 99) / 100 * 100 := by omega
  simp [phase, hnot, hge]
/-- The same from readings that make it so: `soft ≤ 98` and a budget of at least `100` (one percent of it). -/
theorem wrapUp_reachable_of (l : Limit) (hs : l.soft ≤ 98) (hb : 100 ≤ l.budget) :
    ∃ used, l.phase used = .wrapUp := by
  refine wrapUp_reachable l ?_
  have hm : 2 * 100 ≤ (100 - l.soft) * l.budget := Nat.mul_le_mul (by omega) hb
  rw [Nat.sub_mul] at hm
  have hle : l.soft * l.budget ≤ 100 * l.budget := Nat.mul_le_mul_right _ (by omega)
  omega
end Limit

namespace Phase

/-- **`join` is monotone in both arguments**: a worse phase on either side never gives a worse join. -/
theorem join_le_join {a b c d : Phase} (h₁ : a.rank ≤ c.rank) (h₂ : b.rank ≤ d.rank) :
    (a.join b).rank ≤ (c.join d).rank := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [join, rank]
end Phase

/-- A budget on a run in the two units it spends: wall `seconds` and model `calls`. A wall alone is the wrong
budget for model-bound work (a call costs about 8 s, 98 percent of the wall is inference), so the call count is
counted beside the clock and the worse of the two phases decides. -/
structure Budget where
  seconds : Limit
  calls : Limit
  deriving Repr, DecidableEq
namespace Budget

/-- **The phase** after `elapsed` seconds and `used` calls: the worse of the two limits. -/
def phase (b : Budget) (elapsed used : Nat) : Phase := Phase.join (b.seconds.phase elapsed) (b.calls.phase used)

/-- **Monotone in both arguments**: more elapsed or more calls is never a better phase. -/
theorem phase_mono (b : Budget) {e e' u u' : Nat} (he : e ≤ e') (hu : u ≤ u') :
    (b.phase e u).rank ≤ (b.phase e' u').rank :=
  Phase.join_le_join (Limit.phase_mono b.seconds he) (Limit.phase_mono b.calls hu)

/-- **stop when either limit is stop**: a spent wall or a spent call count ends the run. -/
theorem phase_stop_iff (b : Budget) (elapsed used : Nat) :
    b.phase elapsed used = .stop ↔ b.seconds.phase elapsed = .stop ∨ b.calls.phase used = .stop := by
  unfold phase
  generalize b.seconds.phase elapsed = s
  generalize b.calls.phase used = c
  cases s <;> cases c <;> decide

/-- **run only when both are run**: anything but two fresh limits is a wrap-up or a stop. -/
theorem phase_run_iff (b : Budget) (elapsed used : Nat) :
    b.phase elapsed used = .run ↔ b.seconds.phase elapsed = .run ∧ b.calls.phase used = .run := by
  unfold phase
  generalize b.seconds.phase elapsed = s
  generalize b.calls.phase used = c
  cases s <;> cases c <;> decide

/-- **`wrapUp` is reachable before `stop` on the calls axis alone**: a calls budget that wraps up below 100
percent gives a call count that is `wrapUp`; the wall, still under its budget at zero, plays no part. -/
theorem wrapUp_reachable_calls (b : Budget) (hbs : 0 < b.seconds.budget)
    (h : b.calls.soft * b.calls.budget + 100 ≤ 100 * b.calls.budget) :
    ∃ used, b.phase 0 used = .wrapUp := by
  obtain ⟨used, hu⟩ := Limit.wrapUp_reachable b.calls h
  have hns : b.seconds.phase 0 ≠ .stop := by
    intro hst
    have := (Limit.phase_stop_iff b.seconds 0).1 hst
    omega
  refine ⟨used, ?_⟩
  unfold phase; rw [hu]
  cases hs : b.seconds.phase 0 <;> first | exact absurd hs hns | decide

/-- **A fresh run is `run`** when both budgets are positive and well-formed. -/
theorem phase_zero (b : Budget) (hs : b.seconds.Valid) (hc : b.calls.Valid)
    (hbs : 0 < b.seconds.budget) (hbc : 0 < b.calls.budget) : b.phase 0 0 = .run :=
  (phase_run_iff b 0 0).2 ⟨Limit.phase_zero b.seconds hs hbs, Limit.phase_zero b.calls hc hbc⟩
end Budget
end Deadline
end LungSpec
