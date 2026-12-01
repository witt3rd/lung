import LungSpec.ProviderProfile
/-! # LungSpec.AllowanceLedger: CAS version-fenced allowance ledger (decisions 0071, 0080, **unwired**)

`incubating: candidate vbm-allowance` (generic CAS-fenced allowance ledger over `ProviderProfile.Allowance`).
Unwired specification module: imported by nothing in `impl/`.

Models the shared `lung.allowance_ledger` table (`docs/studies/state-db/schema.md` §5.1, `everything-else.md` §3.4):
- Append-only `LedgerEntry` records (`reserve`, `settle`, `release`, `topup`, `snapshot`, `drift`) carrying
  `allowanceId`, `version`, `unit`, `amount`, `itemId`, `host`, `periodId`, `atSec`, and `costSource`.
- Compare-and-append (`expectedVersion`) fencing: every `reserve`, `settle`, and `release` transition
  succeeds only when `expectedVersion = ledger.version`, advancing `version` to `ledger.version + 1` and
  appending to `entries`; any stale version fails closed without modifying the ledger.
- Admission on `reserve` enforces `remaining ≥ reserved + amount + floor` (stops S2/S3) when the grant is
  bounded (`entitlement` or `balance`), and `release` refuses to release more than the item's live reservation.
- Pure accounting functions (`spentInPeriod`, `itemReserved`, `totalReserved`, `grantAvailable`) depend only
  on the entries and allowance data, so any two readers of the same ledger agree.

Proved, each beside a non-vacuity witness (`decide` / `rfl`):
* `cas_stale_reserve` / `cas_stale_settle` / `cas_stale_release`: stale `expectedVersion` is refused.
* `race_at_most_one`: two concurrent `reserve` calls at the same `expectedVersion` yield at most one winner.
* `reserve_append_only` / `settle_append_only` / `release_append_only`: every accepted transition increments
  `version` by 1 and appends one entry (old entries are a prefix of new entries).
* `reserve_preserves_wellFormed` / `settle_preserves_wellFormed` / `release_preserves_wellFormed`: every
  accepted transition preserves `Ledger.WellFormed`.
* `reserve_respects_floor`: an accepted `reserve` on a bounded grant satisfies `totalReserved + amount + floor ≤ rem`.
* `spent_monotone_settle` / `spent_unchanged_reserve` / `spent_unchanged_release`: `settle` never decreases
  `spentInPeriod`, and `reserve`/`release` leave `spentInPeriod` unchanged.

Generic: no machine, network address, project, vendor, or person is named. -/

namespace LungSpec.AllowanceLedger

open LungSpec.ProviderProfile (Allowance AllowanceUnit Grant)

/-- Kind of append-only entry in `lung.allowance_ledger` (0071 §3, `schema.md` §5.1). -/
inductive EntryKind where
  | reserve
  | settle
  | release
  | topup
  | snapshot
  | drift
  deriving DecidableEq, Repr

/-- Provenance of a settled draw (`everything-else.md` §3.4). -/
inductive CostSource where
  | reported
  | computed
  | none
  deriving DecidableEq, Repr

/-- One immutable row of `lung.allowance_ledger`. -/
structure LedgerEntry where
  allowanceId : String
  version     : Nat
  kind        : EntryKind
  unit        : AllowanceUnit
  amount      : Nat
  itemId      : String
  host        : String
  periodId    : String
  atSec       : Nat
  costSource  : CostSource := .none
  deriving DecidableEq, Repr

/-- In-memory projection of one allowance's CAS-fenced ledger. -/
structure Ledger where
  allowance : Allowance
  version   : Nat := 0
  entries   : List LedgerEntry := []
  deriving DecidableEq, Repr

/-- Typed refusals for ledger transitions (fail-closed). -/
inductive Refusal where
  | stale (actual expected : Nat)
  | emptyItemId
  | emptyHost
  | emptyPeriodId
  | insufficientRemaining (remaining reserved requested floor : Nat)
  | overRelease (itemId : String) (liveReserved requested : Nat)
  deriving DecidableEq, Repr

instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-- Well-formedness of a `Ledger`: the allowance is well-formed, `entries.length = version`,
and every entry matches the ledger's `allowance.id`, `allowance.unit`, and 1-based sequential version. -/
def Ledger.WellFormed (l : Ledger) : Prop :=
  l.allowance.WellFormed ∧
  l.entries.length = l.version ∧
  ∀ (i : Nat) (hi : i < l.entries.length),
    (l.entries[i]).allowanceId = l.allowance.id ∧
    (l.entries[i]).unit = l.allowance.unit ∧
    (l.entries[i]).version = i + 1

/-! ## Pure accounting functions -/

/-- Sum of entry amounts matching predicate `p`. -/
def sumWhere (p : LedgerEntry → Bool) (entries : List LedgerEntry) : Nat :=
  (entries.filterMap (fun e => if p e then some e.amount else none)).sum

/-- Total amount of kind `k` across `entries`. -/
def totalByKind (k : EntryKind) (entries : List LedgerEntry) : Nat :=
  sumWhere (fun e => e.kind == k) entries

/-- Total amount of kind `k` for a specific `itemId`. -/
def itemAmount (k : EntryKind) (itemId : String) (entries : List LedgerEntry) : Nat :=
  sumWhere (fun e => e.kind == k && e.itemId == itemId) entries

/-- Live (unsettled and unreleased) reservation held by `itemId`. -/
def itemReserved (entries : List LedgerEntry) (itemId : String) : Nat :=
  itemAmount .reserve itemId entries - (itemAmount .settle itemId entries + itemAmount .release itemId entries)

/-- Total live reservations across all distinct items in `entries`. -/
def totalReserved (entries : List LedgerEntry) : Nat :=
  ((entries.map (·.itemId)).eraseDups.map (itemReserved entries)).sum

/-- Total spend (`settle` + `drift`) recorded in `periodId`. -/
def spentInPeriod (entries : List LedgerEntry) (periodId : String) : Nat :=
  sumWhere (fun e => e.periodId == periodId && (e.kind == .settle || e.kind == .drift)) entries

/-- Available grant remaining in `periodId` before subtracting live reservations (`none` for `unlimited`). -/
def grantAvailable (g : Grant) (entries : List LedgerEntry) (periodId : String) : Option Nat :=
  match g with
  | .entitlement n => some (n - spentInPeriod entries periodId)
  | .balance (some n) => some ((n + totalByKind .topup entries) - (totalByKind .settle entries + totalByKind .drift entries))
  | .balance none => some (totalByKind .topup entries - (totalByKind .settle entries + totalByKind .drift entries))
  | .unlimited => none

/-! ## CAS version-fenced transitions -/

private def checkCasAndIds (l : Ledger) (expectedVersion : Nat) (itemId host periodId : String) :
    Except Refusal Unit :=
  if expectedVersion ≠ l.version then
    .error (.stale l.version expectedVersion)
  else if itemId.isEmpty then
    .error .emptyItemId
  else if host.isEmpty then
    .error .emptyHost
  else if periodId.isEmpty then
    .error .emptyPeriodId
  else
    .ok ()

private def appendEntry (l : Ledger) (kind : EntryKind) (amount : Nat)
    (itemId host periodId : String) (atSec : Nat) (costSource : CostSource := .none) :
    Ledger × Nat :=
  let nextVer := l.version + 1
  let entry : LedgerEntry :=
    { allowanceId := l.allowance.id
      version     := nextVer
      kind        := kind
      unit        := l.allowance.unit
      amount      := amount
      itemId      := itemId
      host        := host
      periodId    := periodId
      atSec       := atSec
      costSource  := costSource }
  ({ l with version := nextVer, entries := l.entries ++ [entry] }, nextVer)

/-- Compare-and-append a `reserve` entry at `expectedVersion`, enforcing `rem ≥ reserved + amount + floor`
on bounded grants (stops S2/S3). -/
def reserve (l : Ledger) (expectedVersion : Nat) (itemId host periodId : String)
    (amount atSec : Nat) : Except Refusal (Ledger × Nat) :=
  match checkCasAndIds l expectedVersion itemId host periodId with
  | .error e => .error e
  | .ok () =>
    match grantAvailable l.allowance.grant l.entries periodId with
    | some rem =>
      let res := totalReserved l.entries
      if rem < res + amount + l.allowance.floor then
        .error (.insufficientRemaining rem res amount l.allowance.floor)
      else
        .ok (appendEntry l .reserve amount itemId host periodId atSec)
    | none =>
      .ok (appendEntry l .reserve amount itemId host periodId atSec)

/-- Compare-and-append a `settle` entry at `expectedVersion` recording actual draw and `costSource`. -/
def settle (l : Ledger) (expectedVersion : Nat) (itemId host periodId : String)
    (amount atSec : Nat) (costSource : CostSource) : Except Refusal (Ledger × Nat) :=
  match checkCasAndIds l expectedVersion itemId host periodId with
  | .error e => .error e
  | .ok () => .ok (appendEntry l .settle amount itemId host periodId atSec costSource)

/-- Compare-and-append a `release` entry at `expectedVersion`, refusing to release more than `itemReserved`. -/
def release (l : Ledger) (expectedVersion : Nat) (itemId host periodId : String)
    (amount atSec : Nat) : Except Refusal (Ledger × Nat) :=
  match checkCasAndIds l expectedVersion itemId host periodId with
  | .error e => .error e
  | .ok () =>
    let live := itemReserved l.entries itemId
    if amount > live then
      .error (.overRelease itemId live amount)
    else
      .ok (appendEntry l .release amount itemId host periodId atSec)

/-! ## Theorems -/

/-- Stale `expectedVersion` fails closed on `reserve`. -/
theorem cas_stale_reserve (l : Ledger) (expVer : Nat) (itemId host periodId : String)
    (amount atSec : Nat) (hne : expVer ≠ l.version) :
    reserve l expVer itemId host periodId amount atSec = .error (.stale l.version expVer) := by
  simp [reserve, checkCasAndIds, hne]

/-- Stale `expectedVersion` fails closed on `settle`. -/
theorem cas_stale_settle (l : Ledger) (expVer : Nat) (itemId host periodId : String)
    (amount atSec : Nat) (cs : CostSource) (hne : expVer ≠ l.version) :
    settle l expVer itemId host periodId amount atSec cs = .error (.stale l.version expVer) := by
  simp [settle, checkCasAndIds, hne]

/-- Stale `expectedVersion` fails closed on `release`. -/
theorem cas_stale_release (l : Ledger) (expVer : Nat) (itemId host periodId : String)
    (amount atSec : Nat) (hne : expVer ≠ l.version) :
    release l expVer itemId host periodId amount atSec = .error (.stale l.version expVer) := by
  simp [release, checkCasAndIds, hne]

private theorem reserve_eq_appendEntry {l l' : Ledger} {v expVer : Nat} {itemId host periodId : String}
    {amt atSec : Nat} (h : reserve l expVer itemId host periodId amt atSec = .ok (l', v)) :
    (l', v) = appendEntry l .reserve amt itemId host periodId atSec := by
  unfold reserve at h
  cases hc : checkCasAndIds l expVer itemId host periodId with
  | error e => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    cases hga : grantAvailable l.allowance.grant l.entries periodId with
    | none => rw [hga] at h; cases h; rfl
    | some rem =>
      rw [hga] at h
      dsimp only at h
      by_cases hlt : rem < totalReserved l.entries + amt + l.allowance.floor
      · simp [hlt] at h
      · simp [hlt] at h; cases h; rfl

private theorem settle_eq_appendEntry {l l' : Ledger} {v expVer : Nat} {itemId host periodId : String}
    {amt atSec : Nat} {cs : CostSource} (h : settle l expVer itemId host periodId amt atSec cs = .ok (l', v)) :
    (l', v) = appendEntry l .settle amt itemId host periodId atSec cs := by
  unfold settle at h
  cases hc : checkCasAndIds l expVer itemId host periodId with
  | error e => rw [hc] at h; cases h
  | ok u => rw [hc] at h; cases h; rfl

private theorem release_eq_appendEntry {l l' : Ledger} {v expVer : Nat} {itemId host periodId : String}
    {amt atSec : Nat} (h : release l expVer itemId host periodId amt atSec = .ok (l', v)) :
    (l', v) = appendEntry l .release amt itemId host periodId atSec := by
  unfold release at h
  cases hc : checkCasAndIds l expVer itemId host periodId with
  | error e => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    dsimp only at h
    by_cases hgt : amt > itemReserved l.entries itemId
    · simp [hgt] at h
    · simp [hgt] at h; cases h; rfl

/-- Every accepted `reserve` increments `version` by 1 and appends one entry (append-only prefix). -/
theorem reserve_append_only (l l' : Ledger) (v expVer : Nat) (itemId host periodId : String)
    (amt atSec : Nat) (h : reserve l expVer itemId host periodId amt atSec = .ok (l', v)) :
    v = l.version + 1 ∧ l'.version = l.version + 1 ∧ l.entries <+: l'.entries := by
  have heq := reserve_eq_appendEntry h
  cases heq
  exact ⟨rfl, rfl, ⟨[_], rfl⟩⟩

/-- Every accepted `settle` increments `version` by 1 and appends one entry (append-only prefix). -/
theorem settle_append_only (l l' : Ledger) (v expVer : Nat) (itemId host periodId : String)
    (amt atSec : Nat) (cs : CostSource)
    (h : settle l expVer itemId host periodId amt atSec cs = .ok (l', v)) :
    v = l.version + 1 ∧ l'.version = l.version + 1 ∧ l.entries <+: l'.entries := by
  have heq := settle_eq_appendEntry h
  cases heq
  exact ⟨rfl, rfl, ⟨[_], rfl⟩⟩

/-- Every accepted `release` increments `version` by 1 and appends one entry (append-only prefix). -/
theorem release_append_only (l l' : Ledger) (v expVer : Nat) (itemId host periodId : String)
    (amt atSec : Nat) (h : release l expVer itemId host periodId amt atSec = .ok (l', v)) :
    v = l.version + 1 ∧ l'.version = l.version + 1 ∧ l.entries <+: l'.entries := by
  have heq := release_eq_appendEntry h
  cases heq
  exact ⟨rfl, rfl, ⟨[_], rfl⟩⟩

/-- **CAS race safety (`race_at_most_one`)**: two concurrent `reserve` calls reading the same `l` at
`expectedVersion = l.version` yield at most one winner; the second call against the updated ledger `l'`
fails closed with `.stale (l.version + 1) l.version`. -/
theorem race_at_most_one (l l' : Ledger) (v : Nat)
    (item1 host1 p1 : String) (amt1 at1 : Nat)
    (item2 host2 p2 : String) (amt2 at2 : Nat)
    (hw : reserve l l.version item1 host1 p1 amt1 at1 = .ok (l', v)) :
    v = l.version + 1 ∧
    reserve l' l.version item2 host2 p2 amt2 at2 = .error (.stale (l.version + 1) l.version) := by
  have ⟨hv, hlv, _⟩ := reserve_append_only l l' v l.version item1 host1 p1 amt1 at1 hw
  refine ⟨hv, ?_⟩
  rw [← hlv]
  exact cas_stale_reserve l' l.version item2 host2 p2 amt2 at2 (by omega)

private theorem appendEntry_preserves_wellFormed (l : Ledger) (hwf : l.WellFormed)
    (k : EntryKind) (amt : Nat) (itemId host periodId : String) (atSec : Nat) (cs : CostSource) :
    (appendEntry l k amt itemId host periodId atSec cs).1.WellFormed := by
  rcases hwf with ⟨ha, hlen, hent⟩
  refine ⟨ha, ?_, ?_⟩
  · simp [appendEntry, hlen]
  · intro i hi
    simp only [appendEntry, List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hlt : i < l.entries.length
    · have hget : ((appendEntry l k amt itemId host periodId atSec cs).1.entries[i]) = l.entries[i] := by
        simp [appendEntry, List.getElem_append_left hlt]
      rw [hget]
      exact hent i hlt
    · have heq : i = l.entries.length := by omega
      subst heq
      simp [appendEntry, hlen]

/-- `reserve` preserves `Ledger.WellFormed`. -/
theorem reserve_preserves_wellFormed (l l' : Ledger) (v expVer : Nat) (itemId host periodId : String)
    (amt atSec : Nat) (hwf : l.WellFormed)
    (h : reserve l expVer itemId host periodId amt atSec = .ok (l', v)) :
    l'.WellFormed := by
  have heq := reserve_eq_appendEntry h
  have hl' : l' = (appendEntry l .reserve amt itemId host periodId atSec .none).1 := by
    cases heq; rfl
  rw [hl']
  exact appendEntry_preserves_wellFormed l hwf .reserve amt itemId host periodId atSec .none

/-- `settle` preserves `Ledger.WellFormed`. -/
theorem settle_preserves_wellFormed (l l' : Ledger) (v expVer : Nat) (itemId host periodId : String)
    (amt atSec : Nat) (cs : CostSource) (hwf : l.WellFormed)
    (h : settle l expVer itemId host periodId amt atSec cs = .ok (l', v)) :
    l'.WellFormed := by
  have heq := settle_eq_appendEntry h
  have hl' : l' = (appendEntry l .settle amt itemId host periodId atSec cs).1 := by
    cases heq; rfl
  rw [hl']
  exact appendEntry_preserves_wellFormed l hwf .settle amt itemId host periodId atSec cs

/-- `release` preserves `Ledger.WellFormed`. -/
theorem release_preserves_wellFormed (l l' : Ledger) (v expVer : Nat) (itemId host periodId : String)
    (amt atSec : Nat) (hwf : l.WellFormed)
    (h : release l expVer itemId host periodId amt atSec = .ok (l', v)) :
    l'.WellFormed := by
  have heq := release_eq_appendEntry h
  have hl' : l' = (appendEntry l .release amt itemId host periodId atSec .none).1 := by
    cases heq; rfl
  rw [hl']
  exact appendEntry_preserves_wellFormed l hwf .release amt itemId host periodId atSec .none

/-- An accepted `reserve` on a bounded grant respects `totalReserved + amount + floor ≤ rem` (stops S2/S3). -/
theorem reserve_respects_floor (l l' : Ledger) (v expVer : Nat) (itemId host periodId : String)
    (amt atSec rem : Nat)
    (hga : grantAvailable l.allowance.grant l.entries periodId = some rem)
    (h : reserve l expVer itemId host periodId amt atSec = .ok (l', v)) :
    totalReserved l.entries + amt + l.allowance.floor ≤ rem := by
  unfold reserve at h
  cases hc : checkCasAndIds l expVer itemId host periodId with
  | error e => rw [hc] at h; cases h
  | ok u =>
    rw [hc, hga] at h
    dsimp only at h
    by_cases hlt : rem < totalReserved l.entries + amt + l.allowance.floor
    · simp [hlt] at h
    · omega

private theorem sumWhere_append_one (p : LedgerEntry → Bool) (xs : List LedgerEntry) (e : LedgerEntry) :
    sumWhere p (xs ++ [e]) = sumWhere p xs + (if p e then e.amount else 0) := by
  unfold sumWhere
  rw [List.filterMap_append, List.sum_append]
  simp only [List.filterMap_cons, List.filterMap_nil]
  cases hp : p e <;> simp

/-- `settle` never decreases `spentInPeriod`. -/
theorem spent_monotone_settle (l l' : Ledger) (v expVer : Nat) (itemId host periodId p : String)
    (amt atSec : Nat) (cs : CostSource)
    (h : settle l expVer itemId host periodId amt atSec cs = .ok (l', v)) :
    spentInPeriod l.entries p ≤ spentInPeriod l'.entries p := by
  have heq := settle_eq_appendEntry h
  have hl' : l' = (appendEntry l .settle amt itemId host periodId atSec cs).1 := by
    cases heq; rfl
  rw [hl']
  simp only [appendEntry, spentInPeriod, sumWhere_append_one]
  omega

/-- `reserve` leaves `spentInPeriod` unchanged. -/
theorem spent_unchanged_reserve (l l' : Ledger) (v expVer : Nat) (itemId host periodId p : String)
    (amt atSec : Nat)
    (h : reserve l expVer itemId host periodId amt atSec = .ok (l', v)) :
    spentInPeriod l'.entries p = spentInPeriod l.entries p := by
  have heq := reserve_eq_appendEntry h
  have hl' : l' = (appendEntry l .reserve amt itemId host periodId atSec .none).1 := by
    cases heq; rfl
  rw [hl']
  simp [appendEntry, spentInPeriod, sumWhere_append_one]

/-- `release` leaves `spentInPeriod` unchanged. -/
theorem spent_unchanged_release (l l' : Ledger) (v expVer : Nat) (itemId host periodId p : String)
    (amt atSec : Nat)
    (h : release l expVer itemId host periodId amt atSec = .ok (l', v)) :
    spentInPeriod l'.entries p = spentInPeriod l.entries p := by
  have heq := release_eq_appendEntry h
  have hl' : l' = (appendEntry l .release amt itemId host periodId atSec .none).1 := by
    cases heq; rfl
  rw [hl']
  simp [appendEntry, spentInPeriod, sumWhere_append_one]

/-! ## Non-vacuity witnesses -/

private def sampleAllowance : Allowance :=
  { id := "allow-a"
    unit := .requests
    grant := .entitlement 1000
    period := .resetAt (some 2000)
    source := .counted
    overage := .refused
    floor := 100
    check := [.claim] }

private def emptyLedger : Ledger :=
  { allowance := sampleAllowance, version := 0, entries := [] }

example : emptyLedger.WellFormed := by
  refine ⟨by decide, rfl, ?_⟩
  intro i hi
  simp [emptyLedger] at hi

example : (reserve emptyLedger 0 "item-1" "host-a" "p-1" 400 10).isOk = true := by decide

example :
    (match reserve emptyLedger 0 "item-1" "host-a" "p-1" 400 10 with
     | .ok (l1, v1) =>
       v1 == 1 &&
       (reserve l1 0 "item-2" "host-b" "p-1" 400 11 == .error (.stale 1 0)) &&
       (reserve l1 1 "item-2" "host-b" "p-1" 600 12 ==
         .error (.insufficientRemaining 1000 400 600 100)) &&
       (match settle l1 1 "item-1" "host-a" "p-1" 250 15 .computed with
        | .ok (l2, v2) =>
          v2 == 2 &&
          spentInPeriod l2.entries "p-1" == 250 &&
          itemReserved l2.entries "item-1" == 150 &&
          (match release l2 2 "item-1" "host-a" "p-1" 150 16 with
           | .ok (l3, v3) => v3 == 3 && totalReserved l3.entries == 0
           | .error _ => false)
        | .error _ => false)
     | .error _ => false) = true := by
  decide

example : reserve emptyLedger 0 "item-1" "host-a" "p-1" 950 10 =
    .error (.insufficientRemaining 1000 0 950 100) := by decide

example : release emptyLedger 0 "item-1" "host-a" "p-1" 50 10 =
    .error (.overRelease "item-1" 0 50) := by decide

example : settle emptyLedger 3 "item-1" "host-a" "p-1" 10 10 .reported =
    .error (.stale 0 3) := by decide

end LungSpec.AllowanceLedger
