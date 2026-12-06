import LeanJson.Compat
import LungSpec.Judge
/-! # Spend: money, exactly; an allowance that scales; a fuse nothing extends; and a judge that asks

**Decision 0032.** A cap on money is a **FUSE against runaway, not a quota on work**. Four things that used to be
one number are four things here:

1. **Accounting is exact dollars.** `callCost` is the sum of what the provider itself reported for a call, else the
   call's usage times the route's prices; a call with neither is an **ERROR** (`unpriced`), and an impossible usage
   (`cached > prompt`) is an error (`badUsage`) too. It is **never zero and never a guess**, because a zero would
   hide a runaway behind exact arithmetic.
   The unit is `Pico`, a picodollar (1 USD = 10^12). A price in micro-dollars per million tokens is numerically a
   price in picodollars per token, so every sum here is an exact natural number: `Prices` is in picodollars per
   token and `callCost` never leaves `Nat`. There are no floats anywhere in this module.
2. **An allowance is data, per route**, and says what a task is expected to need (`Limits.allowance`).
3. **A fuse is an absolute ceiling** (`Limits.fuse`), and **nothing extends it**: `plan` and `resolve` stop a run
   whose spend has reached it, whatever a judge says (`plan_fuse`, `resolve_fuse`).
4. **Progress is judgment.** A run that is **APPROACHING** its allowance — the next call could carry it past the
   checkpoint `k`, which is deterministic (`spent + last ≥ checkpoint`; `plan`) — is **not killed**: it is **asked**
   (`Step.ask`), and `resolve` turns the two judgments into the decision with a truth table.

**Why doubt extends.** Killing productive work is the failure this design exists to end (decision 0032: measured
spec runs spent 68% and 88% of their budget on cached prompt tokens alone). So the truth table (`table`) stops a run
only on a **confidently low** judgment (`stop noProgress`), and **every other** combination — high, the band between
the thresholds, or a judgment that failed — **extends**. A failed judgment is an ERROR and never a stop, so the
fail-closed value here is `extend`, not `stop`: the place 0026's usual fail-closed convention would refuse the
benefit of the doubt is exactly where the money is already bounded by the fuse, which the judge cannot move. The
fuse is the backstop; the judge only decides whether to spend one more allowance below it.

**What is proved, and what is not.** `spent` never falls (`record_spent_mono`), an error never spends
(`record_error_spent`), the fuse is absolute (`plan_fuse`, `resolve_fuse`), a failed judgment never stops
(`resolve_failed_left`, `resolve_failed_right`), `stop noProgress` needs a low band (`resolve_noProgress_low`), `plan`
never extends and never asks at the fuse (`plan_never_extend`, `plan_not_ask_at_fuse`), the extensions are finite
(`checkpoint_lt_fuse_le`) and a run whose calls cost at most `c` never spends above `fuse + c` (`runSpend_le`), and
admission reserves the item's worst case (`admit_bound`). Every hypothesis is witnessed below (`## Non-vacuity`).

What is **not** proved: that the provider reports the cost it reports, or that its token counts are what it
consumed (a boundary, `docs/trust-boundary.md`); how the wire carries `usage.cost` (another module); that a judge's
probability is calibrated (that is `LungSpec.Judge`'s table and the captain's thresholds, decision 0026).

Nothing here performs I/O, reads a clock, or names a vendor, a
model or a limit: every limit is a parameter. -/
namespace LungSpec
namespace Spend

/-- **A picodollar**: 1 USD = 10^12 `Pico`. A price in micro-dollars per million tokens is numerically a price in
picodollars per token, so every sum in this module is exact and no float is ever needed. -/
abbrev Pico : Type := Nat

/-- A route's prices, in picodollars per token: an uncached prompt token, a cached prompt token, a completion
token. (A price of 0.15 USD per million tokens is 150000 picodollars per token.) -/
structure Prices where
  inP : Nat
  cachedP : Nat
  outP : Nat
  deriving DecidableEq, Repr

/-- What one call used: its prompt tokens (cached and not), its completion tokens, and — when the provider priced
the call itself — the cost it reported (`usage.cost`), in picodollars. -/
structure Usage where
  prompt : Nat
  cached : Nat
  completion : Nat
  reported : Option Pico
  deriving DecidableEq, Repr

/-- Why a call cannot be priced. **`unpriced`**: there is neither a reported cost nor prices, so the cost is not
knowable (the fuse cannot be enforced: the run stops loudly). **`badUsage`**: the usage is impossible (`cached >
prompt`), so no arithmetic over it would mean anything. -/
inductive SpendError where
  | unpriced
  | badUsage
  deriving DecidableEq, Repr

/-- **What one call cost, in picodollars.** The **reported** cost when the provider gave one, whatever the prices;
else the usage times the prices — `(prompt - cached) * inP + cached * cachedP + completion * outP` — when prices
are given and `cached ≤ prompt`; else an error. Never zero and never a guess: a call that cannot be priced is
`unpriced`, and an impossible usage is `badUsage` (decision 0032: an unpriceable call is never zero and never a
guess). -/
def callCost (prices : Option Prices) (u : Usage) : Except SpendError Pico :=
  match u.reported with
  | some p => .ok p
  | none =>
    match prices with
    | some pr =>
      if u.cached ≤ u.prompt then
        .ok ((u.prompt - u.cached) * pr.inP + u.cached * pr.cachedP + u.completion * pr.outP)
      else .error .badUsage
    | none => .error .unpriced

/-- **(a) THE REPORTED COST WINS**: a call the provider priced costs what it reported, whatever the prices. -/
theorem callCost_reported (prices : Option Prices) (u : Usage) (p : Pico) (h : u.reported = some p) :
    callCost prices u = .ok p := by simp [callCost, h]

/-- **(b) NO COST IS INVENTED, I**: with no reported cost and no prices, the call is `unpriced`. -/
theorem callCost_unpriced (u : Usage) (h : u.reported = none) :
    callCost none u = .error .unpriced := by simp [callCost, h]

/-- **(b) AN UNPRICED CALL IS NEVER A COST**: there is no value it could be `ok` at, `0` included. -/
theorem callCost_unpriced_ne_ok (u : Usage) (h : u.reported = none) (c : Pico) :
    callCost none u ≠ .ok c := by
  rw [callCost_unpriced u h]; simp

/-- **(b) NO COST IS INVENTED, II**: an impossible usage (`cached > prompt`) with no reported cost is `badUsage`,
not a cost computed from a subtraction that would saturate. -/
theorem callCost_badUsage (u : Usage) (pr : Prices) (h : u.reported = none) (hc : u.prompt < u.cached) :
    callCost (some pr) u = .error .badUsage := by simp [callCost, h, Nat.not_le.mpr hc]

/-- **(b) A BAD USAGE IS NEVER A COST**: there is no value it could be `ok` at, `0` included. -/
theorem callCost_badUsage_ne_ok (u : Usage) (pr : Prices) (h : u.reported = none) (hc : u.prompt < u.cached)
    (c : Pico) : callCost (some pr) u ≠ .ok c := by
  rw [callCost_badUsage u pr h hc]; simp

/-- What a run has spent: the exact sum of its calls' costs, how many were counted, the **last** cost (so the next
call can be judged against a checkpoint before it happens), and whether the money is no longer knowable. -/
structure Account where
  spent : Pico
  calls : Nat
  last : Pico
  unknown : Bool
  deriving DecidableEq, Repr

/-- **Fold one call into the account.** A cost adds exactly to `spent`, counts the call and becomes `last`; an
error leaves `spent` **untouched** and marks the account `unknown` (an unpriceable call is a stop, not a zero:
decision 0032's `blocked(unpriced)`). -/
def record (a : Account) : Except SpendError Pico → Account
  | .ok c => { a with spent := a.spent + c, calls := a.calls + 1, last := c }
  | .error _ => { a with unknown := true }

/-- **(c) MONOTONE IN `spent`**: recording a call never reduces the spend. -/
theorem record_spent_mono (a : Account) (e : Except SpendError Pico) : a.spent ≤ (record a e).spent := by
  cases e with
  | ok c => simp [record]
  | error _ => simp [record]

/-- **(c) MONOTONE IN `calls`**: recording a call never uncounts a call. -/
theorem record_calls_mono (a : Account) (e : Except SpendError Pico) : a.calls ≤ (record a e).calls := by
  cases e with
  | ok c => simp [record]
  | error _ => simp [record]

/-- **(c) AN ERROR LEAVES `spent` UNCHANGED**: an unpriceable call spends nothing. -/
theorem record_error_spent (a : Account) (err : SpendError) :
    (record a (.error err)).spent = a.spent := by simp [record]

/-- **(c) AN ERROR SETS `unknown`**: an unpriceable call is marked, so the run stops `unpriced`. -/
theorem record_error_unknown (a : Account) (err : SpendError) :
    (record a (.error err)).unknown = true := by simp [record]

/-- **A counted cost is counted exactly once**: `record` adds exactly the cost it was given. -/
theorem record_ok_spent (a : Account) (c : Pico) : (record a (.ok c)).spent = a.spent + c := by simp [record]

/-- A run's money bounds: the **allowance** a task is expected to need, and the **fuse**, an absolute ceiling that
nothing extends. Both are the captain's numbers, passed in: this module states no default. -/
structure Limits where
  allowance : Pico
  fuse : Pico
  deriving DecidableEq, Repr

namespace Limits
/-- **Well formed**: a real allowance (`0 < allowance`) that the fuse does not undercut (`allowance ≤ fuse`). A run
whose allowance exceeded its fuse would ask for an extension it could never take. -/
def WellFormed (L : Limits) : Prop := 0 < L.allowance ∧ L.allowance ≤ L.fuse
/-- Being well formed is decidable, so a configured pair can be checked. -/
instance (L : Limits) : Decidable L.WellFormed := by unfold WellFormed; infer_instance
/-- **The `k`-th soft limit**, where `k` counts extensions: one allowance, two allowances, ... capped at the fuse.
At `k` the run has already been extended `k` times. -/
def checkpoint (L : Limits) (k : Nat) : Pico := min L.fuse ((k + 1) * L.allowance)
/-- **How many allowances a fuse holds, rounded up** (`ceil(fuse / allowance)`): the most extensions a run can take
before its checkpoint is the fuse itself. -/
def extensions (L : Limits) : Nat := (L.fuse + L.allowance - 1) / L.allowance
end Limits

/-- Why a run stopped. **`fuse`**: the absolute ceiling was reached (money safety). **`noProgress`**: a decision
model said confidently low that the run is not doing real work, or is unlikely to succeed. **`unpriced`**: a
call's cost cannot be known, so the fuse cannot be enforced and the run stops loudly (decision 0032). -/
inductive StopReason where
  | fuse
  | noProgress
  | unpriced
  deriving DecidableEq, Repr

/-- What the code decides about a run: go on, **ask** the judge (approaching the checkpoint), **extend** it by one
more allowance, or **stop** with a reason. -/
inductive Step where
  | continue
  | ask
  | extend
  | stop (r : StopReason)
  deriving DecidableEq, Repr

/-- **The deterministic decision, before any judgment.** In this order: an unknown account stops `unpriced`; a
spend at or past the fuse stops `fuse`; a checkpoint that **is** the fuse continues (there is nothing to extend to,
so no question is asked — `plan_not_ask_at_fuse`); a next call that could cross the checkpoint
(`spent + last ≥ checkpoint`) **asks** the judge; otherwise continues. It never extends (only a judgment does) and
never stops for lack of progress (only a judge does). -/
def plan (L : Limits) (a : Account) (k : Nat) : Step :=
  if a.unknown then .stop .unpriced
  else if L.fuse ≤ a.spent then .stop .fuse
  else if Limits.checkpoint L k = L.fuse then .continue
  else if Limits.checkpoint L k ≤ a.spent + a.last then .ask
  else .continue

/-- **The truth table** (decision 0026: a total table over the typed answers, one row per pair of bands). `stop
noProgress` **only** when a judgment is confidently low (`no`); **every other** pair — high, the band between, and
either side of the two — **extends**. The reason is in this module's header: killing productive work is the failure
this design exists to end, and the fuse already bounds the money, so doubt extends. -/
def table : Judge.Tri → Judge.Tri → Step
  | .no, _ => .stop .noProgress
  | _, .no => .stop .noProgress
  | _, _ => .extend

/-- **The decision after a question.** The fuse and the unknown account are still absolute — a judge cannot extend a
fuse (`resolve_fuse`) and cannot price a call (`resolve_unknown`) — and below them the table decides. The two
judgments are `progress` and `success`; either may be `failed`, which `Judge.decide2` turns into the table's
**unjudged** value, and that value here is **`extend`, not a stop**: a failed call is an ERROR and never an answer,
and the harm it could do is bounded by the fuse (see the header; `resolve_failed_left`, `resolve_failed_right`). -/
def resolve (t : Judge.Thresholds) (L : Limits) (a : Account) (_k : Nat)
    (progress success : Judge.Judgment) : Step :=
  if a.unknown then .stop .unpriced
  else if L.fuse ≤ a.spent then .stop .fuse
  else Judge.decide2 t .extend table progress success

/-- **Admission to the fleet's day**: `true` iff the day's spend so far plus this item's whole fuse is within the
daily ceiling. The item's **worst case is reserved at claim time**, so two items admitted in the same day can never
together exceed the ceiling for want of a reservation (decision 0032). -/
def admit (daily spentToday itemFuse : Pico) : Bool := decide (spentToday + itemFuse ≤ daily)   -- tier1-allow: `admit` here is this module's function name, not a proof placeholder

/-- **One call taken while the run is below its fuse**: it adds its cost. At or past the fuse nothing more is
taken (the fuse has already stopped the run). This is the account's `spent` while below the fuse
(`charge_eq_record`), written as a fold so a whole run's spend can be bounded. -/
def charge (fuse : Pico) (spent cost : Pico) : Pico := if spent < fuse then spent + cost else spent

/-- **What a run of these per-call costs spends**, each call taken while the spend is below the fuse. -/
def runSpend (fuse : Pico) (costs : List Pico) : Pico := costs.foldl (charge fuse) 0

/-- **A charge below the fuse is `record`'s spend**: the fold and the account agree while the run is below its
fuse. -/
theorem charge_eq_record (fuse spent cost : Pico) (h : spent < fuse) :
    charge fuse spent cost = (record ⟨spent, 0, 0, false⟩ (.ok cost)).spent := by
  simp [charge, record, h]

/-- **A charge never carries the spend past `fuse + c`**: below the fuse a call costing at most `c` leaves the spend
at most `fuse + c`; at or past the fuse nothing is added. -/
theorem charge_le (fuse c spent cost : Pico) (hs : spent ≤ fuse + c) (hc : cost ≤ c) :
    charge fuse spent cost ≤ fuse + c := by
  unfold charge
  split
  · exact Nat.add_le_add (Nat.le_of_lt (by assumption)) hc
  · exact hs

/-- **(h) THE EXACT BOUND**: **a run whose every call costs at most `c` never spends above `fuse + c`**, however
many calls it takes. What this bounds is the run that obeys `plan` and `resolve` (`charge_eq_record`: below the fuse
the fold is `record`'s spend), because a stop ends a run earlier and an `extend` adds no spend, so neither can put
`spent` above the calls that were actually taken. This is decision 0032's "a call may overshoot the fuse by at most
its own cost", stated rather than hidden. -/
theorem runSpend_le (fuse c : Pico) (costs : List Pico) (h : ∀ x ∈ costs, x ≤ c) :
    runSpend fuse costs ≤ fuse + c := by
  unfold runSpend
  have gen : ∀ spent, spent ≤ fuse + c → costs.foldl (charge fuse) spent ≤ fuse + c := by
    intro spent hsp
    induction costs generalizing spent with
    | nil => simpa using hsp
    | cons x xs ih =>
      have hx : x ≤ c := h x List.mem_cons_self
      have hxs : ∀ y ∈ xs, y ≤ c := fun y hy => h y (List.mem_cons_of_mem x hy)
      exact ih hxs _ (charge_le fuse c spent x hsp hx)
  exact gen 0 (Nat.zero_le _)

/-- **(g) `plan` NEVER EXTENDS**: only a judgment extends a run, never the deterministic decision. -/
theorem plan_never_extend (L : Limits) (a : Account) (k : Nat) : plan L a k ≠ .extend := by
  unfold plan
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split <;> simp

/-- **(g) `plan` NEVER ASKS AT THE FUSE**: when the checkpoint is the fuse there is nothing to extend to, so no
judgment is spent on a question whose answer could not change anything. (What the plan answers instead is the stop
an unknown account or a reached fuse demands, else `continue`.) -/
theorem plan_not_ask_at_fuse (L : Limits) (a : Account) (k : Nat)
    (h : Limits.checkpoint L k = L.fuse) : plan L a k ≠ .ask := by
  unfold plan
  split
  · simp
  · split
    · simp
    · simp

/-- **(d) THE FUSE IS ABSOLUTE, `plan`**: with a known account whose spend has reached the fuse, `plan` stops `fuse`
for every `k`. -/
theorem plan_fuse (L : Limits) (a : Account) (k : Nat) (hu : a.unknown = false) (hf : L.fuse ≤ a.spent) :
    plan L a k = .stop .fuse := by simp [plan, hu, hf]

/-- **(d) THE UNKNOWN ACCOUNT STOPS FIRST, `plan`**: an unpriceable call is `stop unpriced`, whatever the spend. -/
theorem plan_unknown (L : Limits) (a : Account) (k : Nat) (hu : a.unknown = true) :
    plan L a k = .stop .unpriced := by simp [plan, hu]

/-- **(d) THE FUSE IS ABSOLUTE, `resolve`**: **a judge cannot extend a fuse** — at or past the fuse the decision is
`stop fuse` for **every** pair of judgments (high, low, between, failed). -/
theorem resolve_fuse (t : Judge.Thresholds) (L : Limits) (a : Account) (k : Nat)
    (progress success : Judge.Judgment) (hu : a.unknown = false) (hf : L.fuse ≤ a.spent) :
    resolve t L a k progress success = .stop .fuse := by simp [resolve, hu, hf]

/-- **(d) THE UNKNOWN ACCOUNT STOPS FIRST, `resolve`**: a judge cannot price a call; `stop unpriced` for every pair
of judgments. -/
theorem resolve_unknown (t : Judge.Thresholds) (L : Limits) (a : Account) (k : Nat)
    (progress success : Judge.Judgment) (hu : a.unknown = true) :
    resolve t L a k progress success = .stop .unpriced := by simp [resolve, hu]

/-- **(e) A FAILED JUDGMENT NEVER STOPS, `progress`**: below the fuse and known, a failed progress judgment gives
`extend` **whatever the success judgment is** — a confidently low one included — because a failed call is an ERROR
and never an answer, and the fuse is the backstop (`AGENTS.md`: fail closed on *acceptance*, and here the fuse, not
the run, is what the doubt is charged to). -/
theorem resolve_failed_left (t : Judge.Thresholds) (L : Limits) (a : Account) (k : Nat)
    (success : Judge.Judgment) (hu : a.unknown = false) (hf : ¬ L.fuse ≤ a.spent) :
    resolve t L a k .failed success = .extend := by simp [resolve, hu, hf, Judge.decide2]

/-- **(e) A FAILED JUDGMENT NEVER STOPS, `success`**: the same, with the failure on the other side. -/
theorem resolve_failed_right (t : Judge.Thresholds) (L : Limits) (a : Account) (k : Nat)
    (progress : Judge.Judgment) (hu : a.unknown = false) (hf : ¬ L.fuse ≤ a.spent) :
    resolve t L a k progress .failed = .extend := by simp [resolve, hu, hf, Judge.decide2]

/-- **(f) `stop noProgress` NEEDS A LOW BAND**: a run is stopped for lack of progress **only** when some judgment was
confidently low (`t.tri q = .no`). Nothing else — the band between, a high answer, a failed call — can produce it. -/
theorem resolve_noProgress_low (t : Judge.Thresholds) (L : Limits) (a : Account) (k : Nat)
    (progress success : Judge.Judgment) (h : resolve t L a k progress success = .stop .noProgress) :
    (∃ q, progress = .answer q ∧ t.tri q = .no) ∨ (∃ q, success = .answer q ∧ t.tri q = .no) := by
  unfold resolve at h
  by_cases hu : a.unknown = true
  · simp [hu] at h
  · by_cases hf : L.fuse ≤ a.spent
    · simp [hu, hf] at h
    · simp [hu, hf] at h
      cases progress with
      | failed => simp [Judge.decide2] at h
      | answer q =>
        cases success with
        | failed => simp [Judge.decide2] at h
        | answer r =>
          simp only [Judge.decide2] at h
          by_cases hq : t.tri q = .no
          · exact Or.inl ⟨q, rfl, hq⟩
          · by_cases hr : t.tri r = .no
            · exact Or.inr ⟨r, rfl, hr⟩
            · simp [table] at h

/-- **(h) THE EXTENSIONS ARE FINITE**: while the checkpoint is below the fuse, `k` — the number of extensions already
taken — is at most `ceil(fuse / allowance)` (`Limits.extensions`). Every extension raises `k` by one, so a run
extends at most that many times before its checkpoint **is** the fuse: there is no infinite sequence of extensions. -/
theorem checkpoint_lt_fuse_le (L : Limits) (hwf : L.WellFormed) (k : Nat)
    (h : Limits.checkpoint L k < L.fuse) : k ≤ Limits.extensions L := by
  have ha : 0 < L.allowance := hwf.1
  have hk : (k + 1) * L.allowance < L.fuse := by
    simp only [Pico] at *
    unfold Limits.checkpoint at h
    simp only [Nat.min_def] at h
    split at h <;> omega
  simp only [Pico] at *
  unfold Limits.extensions
  rw [Nat.le_div_iff_mul_le ha]
  have hexp : (k + 1) * L.allowance = k * L.allowance + L.allowance := Nat.succ_mul k L.allowance
  omega

/-- **(i) ADMISSION RESERVES THE ITEM'S WORST CASE**: an admitted item's day-spend plus its **whole fuse** is within
the daily ceiling, so a day can never be over-committed by admitting an item whose fuse was not counted. -/
theorem admit_bound (daily spentToday itemFuse : Pico) (h : admit daily spentToday itemFuse = true) :   -- tier1-allow: `admit` here is this module's function name, not a proof placeholder
    spentToday + itemFuse ≤ daily := by
  simpa [admit] using h   -- tier1-allow: `admit` here is this module's function name, not a proof placeholder

/-- **(i) ADMISSION, EXACTLY**: `admit` is the comparison and nothing else; there is no other condition on it. -/   -- tier1-allow: `admit` here is this module's function name, not a proof placeholder
theorem admit_iff (daily spentToday itemFuse : Pico) :
    admit daily spentToday itemFuse = true ↔ spentToday + itemFuse ≤ daily := by   -- tier1-allow: `admit` here is this module's function name, not a proof placeholder
  unfold admit; simp   -- tier1-allow: `admit` here is this module's function name, not a proof placeholder

/-! ## Non-vacuity: every hypothesis above CAN hold

`AGENTS.md`: a conditional theorem whose hypothesis cannot be met is not a theorem, and the prover will not say so.
Each hypothesis above is therefore witnessed here by a concrete value that `decide`, `rfl` or `simp` checks. -/

-- `Limits.WellFormed` can hold (the witness used by `checkpoint_lt_fuse_le`)
example : (⟨1, 3⟩ : Limits).WellFormed := by decide

-- (a) `callCost_reported`: a call that reports its own cost, with no prices and with prices
example : callCost none ⟨10, 2, 3, some 7⟩ = .ok 7 := rfl
example : callCost (some ⟨1, 1, 1⟩) ⟨10, 2, 3, some 7⟩ = .ok 7 := rfl

-- (b) `callCost_unpriced` / `callCost_unpriced_ne_ok`: no reported cost and no prices is an error, and not `ok 0`
example : callCost none ⟨10, 2, 3, none⟩ = .error .unpriced := rfl
example : callCost none ⟨10, 2, 3, none⟩ ≠ .ok (0 : Pico) := by
  have := callCost_unpriced_ne_ok ⟨10, 2, 3, none⟩ rfl (0 : Pico)
  simpa using this

-- (b) `callCost_badUsage` / `callCost_badUsage_ne_ok`: cached above prompt is an error, and not `ok 0`
example : callCost (some ⟨1, 1, 1⟩) ⟨1, 2, 3, none⟩ = .error .badUsage := by simp [callCost]
example : callCost (some ⟨1, 1, 1⟩) ⟨1, 2, 3, none⟩ ≠ .ok (0 : Pico) := by
  have := callCost_badUsage_ne_ok ⟨1, 2, 3, none⟩ ⟨1, 1, 1⟩ rfl (by decide) (0 : Pico)
  simpa using this
-- ... and its hypothesis (`prompt < cached`) can hold
example : (1 : Nat) < 2 := by decide

-- (c) every `record` theorem holds of a real recording (the equalities are `rfl`, so the witnesses are the terms)
example : (record ⟨0, 0, 0, false⟩ (.ok 5)).spent = 5 := rfl
example : (record ⟨7, 2, 5, false⟩ (.error .unpriced)).spent = (7 : Pico) := rfl
example : (record ⟨7, 2, 5, false⟩ (.error .unpriced)).unknown = true := rfl
example : (2 : Nat) ≤ (record ⟨7, 2, 5, false⟩ (.ok 1)).calls := by decide

-- (h) `charge_eq_record`: a charge taken while the spend is below the fuse
example : charge 10 3 4 = (record ⟨3, 0, 0, false⟩ (.ok 4)).spent := by decide
-- (h) `charge_le`: a call below the fuse costing at most `c`
example : charge 10 5 3 ≤ 10 + 3 := by decide
-- (h) `runSpend_le`: two calls, each at most 2, below a fuse of 10
example : runSpend 10 [1, 2] ≤ 10 + 2 := by decide
-- (h) `checkpoint_lt_fuse_le`: a checkpoint below the fuse (allowance 1, fuse 3, k = 0)
example : Limits.checkpoint ⟨1, 3⟩ 0 < (3 : Pico) := by decide
example : (0 : Nat) ≤ Limits.extensions ⟨1, 3⟩ := by decide

-- (d) `plan_fuse`: known, spent at the fuse
example : plan ⟨1, 3⟩ ⟨3, 4, 1, false⟩ 0 = .stop .fuse := by decide
-- (d) `plan_unknown`: an unpriceable call was seen
example : plan ⟨1, 3⟩ ⟨0, 0, 0, true⟩ 0 = .stop .unpriced := by decide

-- (g) `plan_never_extend`, and `plan_not_ask_at_fuse`: allowance 3, fuse 3, so the checkpoint IS the fuse, and the
-- next call would cross it
example : Limits.checkpoint ⟨3, 3⟩ 0 = (3 : Pico) := by decide
example : plan ⟨3, 3⟩ ⟨0, 0, 1, false⟩ 0 ≠ .extend := by decide
example : plan ⟨3, 3⟩ ⟨0, 0, 100, false⟩ 0 ≠ .ask := by decide

-- (d) `resolve_fuse`: known, spent at the fuse, however the model answered
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨3, 4, 1, false⟩ 0 (.answer 900) (.answer 900) = .stop .fuse := by
  decide
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨3, 4, 1, false⟩ 0 .failed .failed = .stop .fuse := by decide
-- (d) `resolve_unknown`
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 0, 0, true⟩ 0 (.answer 900) (.answer 900) = .stop .unpriced := by
  decide

-- (e) `resolve_failed_left` / `_right`: a failed judgment below the fuse and known, the other side high, in the
-- band, low, or also failed — every one extends
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 1, 1, false⟩ 0 .failed (.answer 900) = .extend := by decide
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 1, 1, false⟩ 0 .failed (.answer 500) = .extend := by decide
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 1, 1, false⟩ 0 .failed (.answer 50) = .extend := by decide
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 1, 1, false⟩ 0 .failed .failed = .extend := by decide
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 1, 1, false⟩ 0 (.answer 900) .failed = .extend := by decide
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 1, 1, false⟩ 0 (.answer 50) .failed = .extend := by decide

-- (f) `resolve_noProgress_low`: a confidently low judgment stops the run — 100 permille is below the `lo` of the
-- default thresholds (300); 900 is above `hi` (700); 500 is the band between, and it extends
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 1, 1, false⟩ 0 (.answer 100) (.answer 900) = .stop .noProgress := by
  decide
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 1, 1, false⟩ 0 (.answer 900) (.answer 100) = .stop .noProgress := by
  decide
example : resolve Judge.Thresholds.default ⟨1, 3⟩ ⟨0, 1, 1, false⟩ 0 (.answer 500) (.answer 500) = .extend := by decide

-- (i) `admit_bound`: an item whose worst case fits what is left of the day's ceiling; and one that does not fit is
-- refused (the hypothesis is not vacuous)
example : admit 10 4 6 = true := by decide   -- tier1-allow: `admit` here is this module's function name, not a proof placeholder
example : admit 10 5 6 = false := by decide   -- tier1-allow: `admit` here is this module's function name, not a proof placeholder

/-! ## Hard-cap human escalation and salvage (`HardCapEscalation`)

When a run reaches its hard ceiling (`LUNG_FUSE_USD`) with partial work in the worktree, instead of silently discarding
the patch, the worker preserves the patch in `kept/<id>/` and emits a typed escalation record so the harness/steward
opens a `lung.asks` decision for the owner: *approve another tranche*, *salvage & split*, or *abandon* (silence waits,
never approves: `LungSpec.PlanState.silence_never_approves`). -/

/-- Owner's decision choices for a hard-cap escalation in `lung.asks`. -/
inductive EscalationChoice where
  /-- Grant another spend tranche (in picodollars) and resume from the preserved patch. -/
  | approveTranche (tranchePico : Pico)
  /-- Salvage the preserved patch and split the remaining work into follow-up items. -/
  | salvageAndSplit
  /-- Abandon the task and discard the remaining work. -/
  | abandon
  deriving DecidableEq, Repr

/-- Typed record emitted when a run hits its hard ceiling (`LUNG_FUSE_USD`) and preserves its patch. -/
structure HardCapEscalation where
  /-- Pool item identifier (`LUNG_INSTANCE`). -/
  itemId : String
  /-- Project / repository name. -/
  projectId : String
  /-- Relative path where the patch is preserved (expected `kept/<itemId>/...`). -/
  patchDir : String
  /-- Exact spend in picodollars when the fuse stopped the run. -/
  spentPico : Pico
  /-- Hard fuse ceiling in picodollars that was reached. -/
  fusePico : Pico
  /-- Identifier of the `lung.asks` decision opened for the owner (if opened). -/
  askId : Option String := none
  deriving DecidableEq, Repr

/-- Whether an escalation is well-formed: the fuse was actually reached (`fusePico ≤ spentPico`), the fuse is positive,
and the patch is preserved under `kept/<itemId>/`. -/
def HardCapEscalation.WellFormed (e : HardCapEscalation) : Prop :=
  0 < e.fusePico ∧ e.fusePico ≤ e.spentPico ∧ e.patchDir = "kept/" ++ e.itemId ++ "/"

instance (e : HardCapEscalation) : Decidable e.WellFormed := by
  unfold HardCapEscalation.WellFormed; infer_instance

/-- Resolution of a hard-cap escalation given an optional owner choice (`none` = silence / unanswered ask). -/
inductive EscalationResolution where
  /-- Still waiting on the owner; silence never approves or abandons. -/
  | waiting
  /-- Resume with a new hard fuse (`fusePico + tranchePico`). -/
  | resume (newFusePico : Pico)
  /-- Salvage the preserved patch and split into follow-up items. -/
  | salvage (patchDir : String)
  /-- Close as abandoned. -/
  | abandoned
  deriving DecidableEq, Repr

/-- Turn an optional owner choice into the next state. Silence (`none`) always yields `waiting`; a tranche approval
must be strictly positive (`0 < tranchePico`), otherwise it stays `waiting` (fail closed). -/
def resolveEscalation (e : HardCapEscalation) (choice : Option EscalationChoice) : EscalationResolution :=
  match choice with
  | none => .waiting
  | some (.approveTranche t) => if 0 < t then .resume (e.fusePico + t) else .waiting
  | some .salvageAndSplit => .salvage e.patchDir
  | some .abandon => .abandoned

/-- **Silence waits**: an unanswered `lung.asks` decision never approves a new tranche and never abandons the patch. -/
theorem resolveEscalation_silence_waits (e : HardCapEscalation) :
    resolveEscalation e none = .waiting := rfl

/-- **Approving a positive tranche strictly raises the fuse** by that tranche. -/
theorem resolveEscalation_approve_raises (e : HardCapEscalation) (t : Pico) (ht : 0 < t) :
    resolveEscalation e (some (.approveTranche t)) = .resume (e.fusePico + t) ∧ e.fusePico < e.fusePico + t := by
  simp [resolveEscalation, ht]

/-- **Salvage & split preserves the exact `kept/<id>/` directory** from a well-formed escalation. -/
theorem resolveEscalation_salvage_preserves_dir (e : HardCapEscalation) (hwf : e.WellFormed) :
    resolveEscalation e (some .salvageAndSplit) = .salvage ("kept/" ++ e.itemId ++ "/") := by
  simp [resolveEscalation, hwf.2.2]

/-- **Non-vacuity witnesses for `HardCapEscalation`**: well-formed record, silence waits, positive tranche raises fuse,
zero tranche fails closed to `waiting`, salvage keeps `kept/<id>/`, and abandon closes. -/
theorem hardCapEscalation_witness :
    let e : HardCapEscalation := {
      itemId := "item-1", projectId := "proj", patchDir := "kept/item-1/",
      spentPico := 25000000000000, fusePico := 25000000000000, askId := some "ask-1"
    }
    e.WellFormed ∧
    resolveEscalation e none = .waiting ∧
    resolveEscalation e (some (.approveTranche 0)) = .waiting ∧
    resolveEscalation e (some (.approveTranche 10000000000000)) = .resume 35000000000000 ∧
    resolveEscalation e (some .salvageAndSplit) = .salvage "kept/item-1/" ∧
    resolveEscalation e (some .abandon) = .abandoned := by
  refine ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Wiring helpers: typed JSON, `lung.asks` SQL, and fuse detection -/

/-- Whether a worker report's outcome is a hard-cap stop (`outcome.outcome = "blocked"` and `outcome.kind = "fuse"`). -/
def isFuseReport (report : Option LeanJson.Compat.Json) : Bool :=
  match report with
  | some j =>
    match j.getObjVal? "outcome" with
    | .ok o =>
      match o.getObjVal? "outcome", o.getObjVal? "kind" with
      | .ok (.str "blocked"), .ok (.str "fuse") => true
      | _, _ => false
    | _ => false
  | none => false

/-- Extract `spent` (in picodollars) from an orchestrator report, if present as a natural number. -/
def reportSpent? (report : Option LeanJson.Compat.Json) : Option Pico :=
  report.bind fun j => match j.getObjVal? "spent" with | .ok v => v.getNat?.toOption | _ => none

/-- Build a `HardCapEscalation` when a report stopped on `fuse` (`isFuseReport report = true`), else `none`. -/
def escalationOfReport (itemId projectId : String) (fusePico : Pico) (report : Option LeanJson.Compat.Json)
    (askId : Option String := none) : Option HardCapEscalation :=
  if isFuseReport report then
    some {
      itemId,
      projectId,
      patchDir := "kept/" ++ itemId ++ "/",
      spentPico := max fusePico (reportSpent? report |>.getD fusePico),
      fusePico,
      askId
    }
  else none

/-- The three owner choices offered in `lung.asks` when a run hits its hard ceiling (`LUNG_FUSE_USD`). -/
def escalationOptionsJson : LeanJson.Compat.Json :=
  LeanJson.Compat.Json.arr #[
    LeanJson.Compat.Json.mkObj [("id", LeanJson.Compat.Json.str "approve_tranche"), ("label", LeanJson.Compat.Json.str "Approve another tranche")],
    LeanJson.Compat.Json.mkObj [("id", LeanJson.Compat.Json.str "salvage_and_split"), ("label", LeanJson.Compat.Json.str "Salvage & split")],
    LeanJson.Compat.Json.mkObj [("id", LeanJson.Compat.Json.str "abandon"), ("label", LeanJson.Compat.Json.str "Abandon")]
  ]

/-- Canonical JSON encoding of a `HardCapEscalation` (written to `kept/<id>/escalation.json` and carried in the report). -/
def HardCapEscalation.toJson (e : HardCapEscalation) : LeanJson.Compat.Json :=
  LeanJson.Compat.Json.mkObj [
    ("item_id", LeanJson.Compat.Json.str e.itemId),
    ("project_id", LeanJson.Compat.Json.str e.projectId),
    ("patch_dir", LeanJson.Compat.Json.str e.patchDir),
    ("spent_pico", LeanJson.Compat.toJson e.spentPico),
    ("fuse_pico", LeanJson.Compat.toJson e.fusePico),
    ("ask_id", match e.askId with | some id => LeanJson.Compat.Json.str id | none => LeanJson.Compat.Json.null)
  ]

/-- Attach `escalation` to a report JSON object (for `lung-work`'s report when a hard-cap stop occurred). -/
def attachEscalation (report : LeanJson.Compat.Json) (e : HardCapEscalation) : LeanJson.Compat.Json :=
  match report with
  | .obj m => .obj (m.insert "escalation" e.toJson)
  | other => other

/-- Parameterised SQL for opening one `lung.asks` decision on hard-cap escalation (`silence_default = 'wait'`,
`on conflict (ask_id) do nothing` so retries never duplicate the ask). Values are bound via `-v` variables. -/
def insertEscalationAskSql : String :=
  "insert into lung.asks " ++
  "(ask_id, tenant_id, project_id, question, reason_code, why_yours, worst_consequence, options, silence_default, evidence_refs, status, stage, priority_rank, thread_key) " ++
  "values (:'ask_id'::uuid, :'tenant_id'::uuid, lung.resolve_project_id(:'project_slug', :'project_id'::uuid), :'question', 'floor-cap', :'why_yours', " ++
  ":'worst_consequence'::jsonb, :'options'::jsonb, 'wait', :'evidence_refs'::jsonb, 'open', 'proposed', 1, :'thread_key') " ++
  "on conflict (ask_id) do nothing"

/-- **`isFuseReport` is true when the report carries `outcome.outcome = "blocked"` and `outcome.kind = "fuse"`.** -/
theorem isFuseReport_fuse :
    isFuseReport (some (LeanJson.Compat.Json.mkObj [
      ("outcome", LeanJson.Compat.Json.mkObj [("outcome", LeanJson.Compat.Json.str "blocked"), ("kind", LeanJson.Compat.Json.str "fuse")]),
      ("spent", LeanJson.Compat.toJson (25000000000000 : Pico))
    ])) = true := by decide +kernel

/-- **`isFuseReport` is false for a non-fuse block or `done`.** -/
theorem isFuseReport_done :
    isFuseReport (some (LeanJson.Compat.Json.mkObj [("outcome", LeanJson.Compat.Json.mkObj [("outcome", LeanJson.Compat.Json.str "done")])])) = false := by decide +kernel

/-- **`escalationOfReport` produces a well-formed `HardCapEscalation`** whenever `fusePico > 0` and `isFuseReport report = true`. -/
theorem escalationOfReport_wellFormed (itemId projectId : String) (fusePico : Pico) (report : Option LeanJson.Compat.Json)
    (askId : Option String) (hf : 0 < fusePico) (hr : isFuseReport report = true) :
    ∃ e, escalationOfReport itemId projectId fusePico report askId = some e ∧ e.WellFormed := by
  refine ⟨{ itemId, projectId, patchDir := "kept/" ++ itemId ++ "/",
            spentPico := max fusePico ((reportSpent? report).getD fusePico), fusePico, askId }, ?_, ?_⟩
  · simp [escalationOfReport, hr]
  · exact ⟨hf, Nat.le_max_left _ _, rfl⟩

/-- Non-vacuity witness: a fuse report produces a well-formed escalation with `spentPico ≥ fusePico` and `kept/<id>/`. -/
theorem escalationOfReport_witness :
    let rep := LeanJson.Compat.Json.mkObj [
      ("outcome", LeanJson.Compat.Json.mkObj [("outcome", LeanJson.Compat.Json.str "blocked"), ("kind", LeanJson.Compat.Json.str "fuse")]),
      ("spent", LeanJson.Compat.toJson 30000000000000)
    ]
    ∃ e, escalationOfReport "item-1" "proj" 25000000000000 (some rep) (some "ask-1") = some e ∧
      e.WellFormed ∧ e.spentPico = 30000000000000 := by
  refine ⟨_, rfl, by decide, rfl⟩

end Spend
end LungSpec
