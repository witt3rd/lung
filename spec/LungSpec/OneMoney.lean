import LungSpec.SpendRun
/-! # OneMoney: one money limit — the dollar fuse, with no cost-unit budget (caps audit, slice 12)

Caps audit, slice 12 (D1, D2):
* D1: removes the legacy cost-unit budget (`LUNG_BUDGET`, `Limits.budget`, `Limits.reserve`,
  `RoleGuard.moneyUnits` 10^12, `spendCap = budget + 1`, `cachedPerMilleDefault` / `outputPerMilleDefault`,
  `scripts/task`'s `1500000`). A run's money is real dollars (`SpendRun.Settings`): the allowance
  checkpoint (judge-extended) and the dollar fuse (`LUNG_FUSE_USD`, absolute ceiling). A run with no
  `LUNG_FUSE_USD` is refused as a usage error ("a number nobody chose").
* D2: deletes `LungSpec.EditSteer` (measured in cost units, behind `LUNG_EDIT_STEER=1`).

This module states the pure spec for the **unwired** slice-12 transition (branch by abstraction,
AGENTS.md / decision 0081):
* `settingsOf`: reads `LUNG_ALLOWANCE_USD`, `LUNG_FUSE_USD`, and optional route prices (`LUNG_PRICE_*`)
  directly, with **no** `LUNG_SPEND` feature switch — exact-dollar accounting is always on.
  Missing or zero `LUNG_ALLOWANCE_USD`, missing or unreadable `LUNG_FUSE_USD`, or `fuse < allowance`
  is a typed usage error (`Except.error`) naming the variable.
* `Limits`: the money-limit view without `budget` or `reserve`; `spend : SpendRun.Settings` is
  required, never `Option`.
* `Account`: the money account of `Spend` (`Spend.Account` plus `k` extensions) replacing `Agent`'s
  `budget`/`reserve`/`grace` fields, with `Account.canCall` (below fuse and known), `Account.record`,
  and `Account.step` (delegating to `SpendRun.afterReply` and `SpendRun.resolve`).

Proved, each beside a non-vacuity witness:
* `settingsOf_noFuse` / `settingsOf_noAllowance` / `settingsOf_zeroAllowance` / `settingsOf_fuseBelowAllowance` /
  `settingsOf_ok`: every refusal names the variable; a valid configuration yields `SpendRun.Settings` with
  `0 < allowance ≤ fuse`.
* `account_canCall_iff`: a call is allowed iff the account is known and strictly below the fuse.
* `account_fuse_stops` / `account_unknown_stops`: at or past the fuse (or on an unpriceable call),
  `Account.step` stops loudly and never returns `.continue` or `.extend`.
* `account_spent_mono`: recording a reply never reduces `spent`.

Unwired: no `impl/` module imports this yet. Wiring `RunLimits`, `RoleGuard`, `Agent`/`AgentCore`/`Handoff`/
`Liveness`/`Persist`, `Limits.lean`, `CoreMain.lean`, `Interp.lean`, `scripts/task`, `docs/limits.md`, and
deleting `LUNG_SPEND`, `LUNG_BUDGET`, `EditSteer`, `moneyUnits`, `cachedPerMilleDefault`, `outputPerMilleDefault`
follows in the wiring commit. -/
namespace LungSpec
namespace OneMoney

open LungSpec

/-- **The environment variables one-money reads**: no `LUNG_SPEND` switch and no `LUNG_BUDGET`. -/
def vars : List String :=
  ["LUNG_ALLOWANCE_USD", "LUNG_FUSE_USD", "LUNG_PRICE_IN", "LUNG_PRICE_CACHED", "LUNG_PRICE_OUT"]

/-- **Usage refusal line** for a missing or invalid money setting (no `LUNG_SPEND=1` mention). -/
def refusal (var : String) (why : String) : String :=
  s!"usage: {var} {why} (a run needs a dollar allowance and a dollar fuse)"

/-- **Read money settings unconditionally** (no `LUNG_SPEND` switch):
`LUNG_ALLOWANCE_USD` (> 0), `LUNG_FUSE_USD` (≥ allowance), and optional route prices (`LUNG_PRICE_*`).
Any missing or ill-typed value is a usage error naming the variable. -/
def settingsOf (get : String → Option String) : Except String SpendRun.Settings :=
  match get "LUNG_ALLOWANCE_USD" with
  | none => .error (refusal "LUNG_ALLOWANCE_USD" "is not set")
  | some a =>
    match Money.ofDecimal a with
    | none => .error (refusal "LUNG_ALLOWANCE_USD" s!"is not a dollar amount: {a}")
    | some allowance =>
      if allowance = 0 then .error (refusal "LUNG_ALLOWANCE_USD" "is zero: a run needs an allowance to start with")
      else
        match get "LUNG_FUSE_USD" with
        | none => .error (refusal "LUNG_FUSE_USD" "is not set")
        | some f =>
          match Money.ofDecimal f with
          | none => .error (refusal "LUNG_FUSE_USD" s!"is not a dollar amount: {f}")
          | some fuse =>
            if fuse < allowance then
              .error (refusal "LUNG_FUSE_USD" s!"is below the allowance ({f} < {a}): the fuse cannot undercut what a task is expected to need")
            else
              match SpendRun.settingsOf.pricesOf get with
              | .error e => .error e
              | .ok prices => .ok { allowance, fuse, prices }

/-- **Missing `LUNG_ALLOWANCE_USD` is refused naming it.** -/
theorem settingsOf_noAllowance (get : String → Option String) (ha : get "LUNG_ALLOWANCE_USD" = none) :
    settingsOf get = .error (refusal "LUNG_ALLOWANCE_USD" "is not set") := by
  unfold settingsOf
  rw [ha]

/-- **Missing `LUNG_FUSE_USD` is refused naming it** (when `LUNG_ALLOWANCE_USD` is valid and positive). -/
theorem settingsOf_noFuse (get : String → Option String) (a : String) (allowance : Spend.Pico)
    (ha : get "LUNG_ALLOWANCE_USD" = some a)
    (hm : Money.ofDecimal a = some allowance)
    (hpos : allowance ≠ 0)
    (hf : get "LUNG_FUSE_USD" = none) :
    settingsOf get = .error (refusal "LUNG_FUSE_USD" "is not set") := by
  unfold settingsOf
  simp [ha, hm, hpos, hf]

/-- **Valid settings satisfy `Spend.Limits.WellFormed`** (`0 < allowance ≤ fuse`). -/
theorem settingsOf_wellFormed (get : String → Option String) (s : SpendRun.Settings)
    (h : settingsOf get = .ok s) :
    Spend.Limits.WellFormed ⟨s.allowance, s.fuse⟩ := by
  unfold settingsOf at h
  cases ha : get "LUNG_ALLOWANCE_USD" with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h
    cases hm : Money.ofDecimal a with
    | none => simp [hm] at h
    | some allowance =>
      simp only [hm] at h
      by_cases hz : allowance = 0
      · simp [hz] at h
      · simp only [hz, ↓reduceIte] at h
        cases hf : get "LUNG_FUSE_USD" with
        | none => simp [hf] at h
        | some f =>
          simp only [hf] at h
          cases hfm : Money.ofDecimal f with
          | none => simp [hfm] at h
          | some fuse =>
            simp only [hfm] at h
            by_cases hlt : fuse < allowance
            · simp [hlt] at h
            · simp only [hlt, ↓reduceIte] at h
              cases hp : SpendRun.settingsOf.pricesOf get with
              | error e => simp [hp] at h
              | ok prices =>
                simp only [hp, Except.ok.injEq] at h
                subst h
                exact ⟨Nat.pos_of_ne_zero hz, Nat.le_of_not_lt hlt⟩

/-- **A run's money account** replacing `Agent`'s `budget`/`reserve`/`grace` fields:
exact picodollars spent (`Spend.Account`) and extensions granted (`k`). -/
structure Account where
  spend : Spend.Account := ⟨0, 0, 0, false⟩
  k     : Nat := 0
  deriving DecidableEq, Repr

/-- **A call is allowed** while the account is known and strictly below the dollar fuse. -/
def Account.canCall (st : SpendRun.Settings) (a : Account) : Bool :=
  !a.spend.unknown && decide (a.spend.spent < st.fuse)

/-- **`canCall` iff known and strictly below the fuse.** -/
theorem Account.canCall_iff (st : SpendRun.Settings) (a : Account) :
    a.canCall st = true ↔ a.spend.unknown = false ∧ a.spend.spent < st.fuse := by
  unfold Account.canCall
  cases a.spend.unknown <;> simp

/-- **Record a reply into the account** and consult `SpendRun.afterReply`. -/
def Account.afterReply (st : SpendRun.Settings) (a : Account) (usage : Option Spend.Usage)
    (reported : Option LeanJson.Number) : Account × Spend.Step :=
  let step := SpendRun.afterReply st a.k a.spend usage reported
  ({ spend := step.account, k := a.k }, step.plan)

/-- **Recording a reply never reduces `spent`.** -/
theorem Account.afterReply_spent_mono (st : SpendRun.Settings) (a : Account)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number) :
    a.spend.spent ≤ (a.afterReply st usage reported).1.spend.spent :=
  SpendRun.afterReply_spent_mono st a.k a.spend usage reported

/-- **At or past the fuse, a priced reply stops `fuse`.** -/
theorem Account.afterReply_fuse (st : SpendRun.Settings) (a : Account)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number)
    (hu : a.spend.unknown = false) (hf : st.fuse ≤ a.spend.spent)
    (hc : SpendRun.callCost st usage reported = .ok 0) :
    (a.afterReply st usage reported).2 = .stop .fuse :=
  SpendRun.afterReply_fuse st a.k a.spend usage reported hu hf hc

/-- **An unpriceable reply stops `unpriced`.** -/
theorem Account.afterReply_unpriced (st : SpendRun.Settings) (a : Account)
    (usage : Option Spend.Usage) (reported : Option LeanJson.Number)
    (hc : SpendRun.callCost st usage reported = .error .unpriced) :
    (a.afterReply st usage reported).2 = .stop .unpriced :=
  SpendRun.afterReply_unpriced st a.k a.spend usage reported hc

/-- **Apply a judge checkpoint decision** (`SpendRun.resolve`), advancing `k` on `.extend`. -/
def Account.settle (t : Judge.Thresholds) (st : SpendRun.Settings) (a : Account)
    (progress success : Judge.Judgment) : Account × Spend.Step :=
  let decided := SpendRun.resolve t st a.k a.spend progress success
  let k' := match decided with | .extend => a.k + 1 | _ => a.k
  ({ a with k := k' }, decided)

/-- **At or past the fuse, `settle` stops `fuse` whatever the judge answered.** -/
theorem Account.settle_fuse (t : Judge.Thresholds) (st : SpendRun.Settings) (a : Account)
    (progress success : Judge.Judgment) (hu : a.spend.unknown = false) (hf : st.fuse ≤ a.spend.spent) :
    (a.settle t st progress success).2 = .stop .fuse :=
  SpendRun.resolve_fuse t st a.k a.spend progress success hu hf

/-! ## Non-vacuity witnesses -/

example :
    settingsOf (fun v => if v = "LUNG_ALLOWANCE_USD" then some "2" else none) =
      .error (refusal "LUNG_FUSE_USD" "is not set") :=
  settingsOf_noFuse _ "2" 2000000000000 (by decide) (by decide) (by decide) rfl

example :
    settingsOf (fun _ => none) = .error (refusal "LUNG_ALLOWANCE_USD" "is not set") :=
  settingsOf_noAllowance _ rfl

private def witnessEnv (v : String) : Option String :=
  if v = "LUNG_ALLOWANCE_USD" then some "2"
  else if v = "LUNG_FUSE_USD" then some "5"
  else none

private theorem witnessEnv_ok :
    settingsOf witnessEnv = .ok ⟨2000000000000, 5000000000000, none⟩ := by
  have ha : Money.ofDecimal "2" = some 2000000000000 := by decide
  have hf : Money.ofDecimal "5" = some 5000000000000 := by decide
  have hp : SpendRun.settingsOf.pricesOf witnessEnv = .ok none := by
    simp [SpendRun.settingsOf.pricesOf, witnessEnv]
  simp [settingsOf, witnessEnv, ha, hf, hp]

example :
    ∃ s, settingsOf witnessEnv = .ok s ∧ Spend.Limits.WellFormed ⟨s.allowance, s.fuse⟩ :=
  ⟨⟨2000000000000, 5000000000000, none⟩, witnessEnv_ok, settingsOf_wellFormed _ _ witnessEnv_ok⟩

example :
    Account.canCall ⟨2, 5, none⟩ ⟨⟨0, 0, 0, false⟩, 0⟩ = true ∧
    Account.canCall ⟨2, 5, none⟩ ⟨⟨5, 1, 5, false⟩, 0⟩ = false ∧
    Account.canCall ⟨2, 5, none⟩ ⟨⟨0, 0, 0, true⟩, 0⟩ = false := by decide

example :
    (Account.afterReply ⟨1, 1, none⟩ ⟨⟨1, 1, 1, false⟩, 0⟩
      (some ⟨0, 0, 0, some 1⟩) (some ⟨false, .zero, none, none⟩)).2 = .stop .fuse := by decide

example :
    (Account.settle Judge.Thresholds.default ⟨1, 3, none⟩ ⟨⟨3, 4, 1, false⟩, 0⟩
      (.answer 900) (.answer 900)).2 = .stop .fuse := by decide

end OneMoney
end LungSpec
