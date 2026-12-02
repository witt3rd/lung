import LeanJson.Compat
/-! # LungSpec.SchemaCompat: `[min, max]` pool-DB schema compatibility & expand-contract (I-21, **unwired**)

Pure specification for `[min, max]` pool-database schema version compatibility and two-release expand-and-contract
(`docs/studies/vendoring-lung/README.md` §5.4, §6 item 3; `docs/framework/02-contract.md`; `docs/framework/04-roadmap.md`).

Unwired spec module (branch by abstraction, decision 0081): imported by nothing in `impl/`.
Generic: names no host, project, person, network address, or forge.

## Covered surfaces
1. **`Range` & `accepts`:**
   Each binary release declares an inclusive `[min, max]` schema version range it supports.
2. **Fail-closed `check` & typed `Refusal`:**
   Outside `[min, max]` (or when `min > max`), `check` fails closed with a typed `Refusal` naming both
   the observed database schema version (`haveVersion`) and the binary's supported `[minVersion, maxVersion]`.
3. **Two-release expand-contract overlap:**
   Release `N` accepting `[N - 1, N]` and release `N + 1` accepting `[N, N + 1]` overlap at schema `N`
   and leave no schema in `[N - 1, N + 1]` accepted by neither across a single bump.
4. **Idempotent upward schema bump (`bumpUpward`):**
   Models `lung.sql` setting `schema_version` upward-only (`max current target`).

Every conditional theorem has a concrete non-vacuity `example` witness beside it.
-/

namespace LungSpec.SchemaCompat

open LeanJson.Compat

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α) := fun a b =>
  match a, b with
  | .error x, .error y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok x, .ok y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error _, .ok _ => isFalse (by intro e; cases e)
  | .ok _, .error _ => isFalse (by intro e; cases e)

/-! ## Core types & predicates -/

/-- Inclusive `[min, max]` schema version compatibility range declared by a release. -/
structure Range where
  min : Nat
  max : Nat
  deriving DecidableEq, Repr

/-- Whether a compatibility range is well-formed (`min ≤ max`). -/
def Range.valid (r : Range) : Bool :=
  r.min ≤ r.max

/-- Typed refusal returned when a database schema version is incompatible with a release's `[min, max]` range.
    Every refusal names the supported `[minVersion, maxVersion]` bounds, and out-of-range refusals name `haveVersion`. -/
inductive Refusal where
  | belowMin (haveVersion minVersion maxVersion : Nat)
  | aboveMax (haveVersion minVersion maxVersion : Nat)
  | invalidRange (minVersion maxVersion : Nat)
  deriving DecidableEq, Repr

/-- Human-readable refusal message naming the observed and supported schema versions. -/
def Refusal.message : Refusal → String
  | .belowMin haveV minV maxV =>
    s!"schema version {haveV} is below minimum supported [{minV}, {maxV}]"
  | .aboveMax haveV minV maxV =>
    s!"schema version {haveV} is above maximum supported [{minV}, {maxV}]"
  | .invalidRange minV maxV =>
    s!"invalid schema compatibility range [{minV}, {maxV}]"

/-- Whether `observed` is within the inclusive range `[min, max]`. -/
def accepts (min max observed : Nat) : Bool :=
  min ≤ observed && observed ≤ max

/-- Check `observed` against `[min, max]`, failing closed with a typed `Refusal` naming both versions. -/
def check (min max observed : Nat) : Except Refusal Unit :=
  if min > max then .error (.invalidRange min max)
  else if observed < min then .error (.belowMin observed min max)
  else if observed > max then .error (.aboveMax observed min max)
  else .ok ()

/-- Range-record wrapper for `accepts`. -/
def Range.accepts (r : Range) (observed : Nat) : Bool :=
  LungSpec.SchemaCompat.accepts r.min r.max observed

/-- Range-record wrapper for `check`. -/
def Range.check (r : Range) (observed : Nat) : Except Refusal Unit :=
  LungSpec.SchemaCompat.check r.min r.max observed

/-- Standard two-release compatibility window `[n - 1, n]` for release `n`. -/
def releaseRange (n : Nat) : Range :=
  { min := n - 1, max := n }

/-- Idempotent upward-only schema version update (`insert ... on conflict do update` only upward). -/
def bumpUpward (current target : Nat) : Nat :=
  Nat.max current target

/-! ## JSON Codecs (`LeanJson.Compat`) -/

/-- Encode `Range` as JSON `{"min": ..., "max": ...}`. -/
def Range.toJson (r : Range) : Json :=
  Json.mkObj [
    ("min", .num (JsonNumber.fromInt r.min)),
    ("max", .num (JsonNumber.fromInt r.max))
  ]

/-- Decode `Range` from JSON, failing closed if `min > max` or fields are missing/invalid. -/
def Range.ofJson? (j : Json) : Except String Range := do
  let min ← j.getObjValAs? Nat "min"
  let max ← j.getObjValAs? Nat "max"
  if min ≤ max then pure { min, max }
  else throw s!"invalid schema compatibility range [{min}, {max}]"

/-- Encode `Refusal` as typed JSON naming the refusal kind, bounds, and message. -/
def Refusal.toJson : Refusal → Json
  | r@(.belowMin haveV minV maxV) =>
    Json.mkObj [
      ("kind", .str "below_min"),
      ("have", .num (JsonNumber.fromInt haveV)),
      ("min", .num (JsonNumber.fromInt minV)),
      ("max", .num (JsonNumber.fromInt maxV)),
      ("message", .str r.message)
    ]
  | r@(.aboveMax haveV minV maxV) =>
    Json.mkObj [
      ("kind", .str "above_max"),
      ("have", .num (JsonNumber.fromInt haveV)),
      ("min", .num (JsonNumber.fromInt minV)),
      ("max", .num (JsonNumber.fromInt maxV)),
      ("message", .str r.message)
    ]
  | r@(.invalidRange minV maxV) =>
    Json.mkObj [
      ("kind", .str "invalid_range"),
      ("min", .num (JsonNumber.fromInt minV)),
      ("max", .num (JsonNumber.fromInt maxV)),
      ("message", .str r.message)
    ]

/-! ## Theorems -/

/-- `accepts min max observed = true` iff `min ≤ observed ∧ observed ≤ max`. -/
theorem accepts_iff (min max observed : Nat) :
    accepts min max observed = true ↔ min ≤ observed ∧ observed ≤ max := by
  simp [accepts, Bool.and_eq_true, decide_eq_true_eq]

/-- `check min max observed = .ok ()` iff `min ≤ observed ∧ observed ≤ max`. -/
theorem check_ok_iff (min max observed : Nat) :
    check min max observed = .ok () ↔ min ≤ observed ∧ observed ≤ max := by
  unfold check
  split
  · rename_i hgt
    constructor
    · intro h; cases h
    · intro ⟨h1, h2⟩; omega
  · split
    · rename_i hnotgt hlt
      constructor
      · intro h; cases h
      · intro ⟨h1, _⟩; omega
    · split
      · rename_i hnotgt hnotlt hgt2
        constructor
        · intro h; cases h
        · intro ⟨_, h2⟩; omega
      · rename_i hnotgt hnotlt hnotgt2
        constructor
        · intro _; omega
        · intro _; rfl

/-- `check` succeeds iff `accepts` returns `true`. -/
theorem check_ok_iff_accepts (min max observed : Nat) :
    check min max observed = .ok () ↔ accepts min max observed = true := by
  rw [check_ok_iff, accepts_iff]

/-- An inverted range (`min > max`) always fails closed with `invalidRange`. -/
theorem check_fail_closed_invalid (min max observed : Nat) (h : min > max) :
    check min max observed = .error (.invalidRange min max) := by
  simp [check, h]

example : check 5 3 4 = .error (.invalidRange 5 3) := by decide

/-- A schema version below `min` (for a valid range) fails closed with `belowMin`. -/
theorem check_fail_closed_below (min max observed : Nat) (_hle : min ≤ max) (hlt : observed < min) :
    check min max observed = .error (.belowMin observed min max) := by
  have hnotgt : ¬ (min > max) := by omega
  simp [check, hnotgt, hlt]

example : check 2 3 1 = .error (.belowMin 1 2 3) := by decide

/-- A schema version above `max` (for a valid range) fails closed with `aboveMax`. -/
theorem check_fail_closed_above (min max observed : Nat) (_hle : min ≤ max) (hgt : observed > max) :
    check min max observed = .error (.aboveMax observed min max) := by
  have hnotgt : ¬ (min > max) := by omega
  have hnotlt : ¬ (observed < min) := by omega
  simp [check, hnotgt, hnotlt, hgt]

example : check 2 3 4 = .error (.aboveMax 4 2 3) := by decide

/-- **Expand-contract overlap**: release `n` (accepting `[n - 1, n]`) and release `n + 1` (accepting `[n, n + 1]`)
    both accept schema `n`. -/
theorem expand_contract_overlap (n : Nat) :
    accepts (n - 1) n n = true ∧ accepts n (n + 1) n = true := by
  rw [accepts_iff, accepts_iff]
  omega

/-- **Expand-contract no-gap**: across a single release bump from `n` to `n + 1` (with `n ≥ 1`),
    every schema version `s ∈ [n - 1, n + 1]` is accepted by at least one of the two releases;
    no schema is accepted by neither. -/
theorem expand_contract_no_gap (n : Nat) (_hn : n ≥ 1) (s : Nat) (hs : n - 1 ≤ s ∧ s ≤ n + 1) :
    accepts (n - 1) n s = true ∨ accepts n (n + 1) s = true := by
  rw [accepts_iff, accepts_iff]
  omega

example :
    accepts (2 - 1) 2 1 = true ∧
    accepts (2 - 1) 2 2 = true ∧
    accepts 2 (2 + 1) 2 = true ∧
    accepts 2 (2 + 1) 3 = true := by
  decide

/-- **Rolling upgrade safety**: for any `n ≥ 1`, release `n` accepts both `n - 1` (pre-expand) and `n` (post-expand),
    and release `n + 1` accepts both `n` (pre-contract) and `n + 1` (post-contract). -/
theorem expand_contract_roll_safe (n : Nat) (_hn : n ≥ 1) :
    check (n - 1) n (n - 1) = .ok () ∧
    check (n - 1) n n = .ok () ∧
    check n (n + 1) n = .ok () ∧
    check n (n + 1) (n + 1) = .ok () := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [check_ok_iff] <;> omega

example :
    check 1 2 1 = .ok () ∧
    check 1 2 2 = .ok () ∧
    check 2 3 2 = .ok () ∧
    check 2 3 3 = .ok () := by
  decide

/-- **Skipping a schema-bumping minor is refused**: for `n ≥ 2`, release `n + 1` (accepting `[n, n + 1]`)
    refuses schema `n - 2` with `belowMin`. -/
theorem skip_minor_rejected (n : Nat) (_hn : n ≥ 2) :
    accepts n (n + 1) (n - 2) = false ∧
    check n (n + 1) (n - 2) = .error (.belowMin (n - 2) n (n + 1)) := by
  constructor
  · simp [accepts]; omega
  · apply check_fail_closed_below <;> omega

example :
    accepts 2 3 0 = false ∧
    check 2 3 0 = .error (.belowMin 0 2 3) := by
  decide

/-- `bumpUpward` never lowers the current schema version. -/
theorem bumpUpward_monotone (cur target : Nat) :
    cur ≤ bumpUpward cur target :=
  Nat.le_max_left cur target

/-- `bumpUpward` is idempotent. -/
theorem bumpUpward_idempotent (cur target : Nat) :
    bumpUpward (bumpUpward cur target) target = bumpUpward cur target := by
  simp [bumpUpward, Nat.max_assoc]

/-- `bumpUpward` is a no-op when `target ≤ cur`. -/
theorem bumpUpward_never_lowers (cur target : Nat) (h : target ≤ cur) :
    bumpUpward cur target = cur :=
  Nat.max_eq_left h

example : bumpUpward 3 2 = 3 ∧ bumpUpward 3 4 = 4 ∧ bumpUpward (bumpUpward 3 4) 4 = 4 := by
  decide

/-! ## Non-vacuity witnesses -/

example : (releaseRange 2).accepts 1 = true := by decide
example : (releaseRange 2).accepts 2 = true := by decide
example : (releaseRange 2).accepts 3 = false := by decide
example : (releaseRange 2).check 0 = .error (.belowMin 0 1 2) := by decide
example : (releaseRange 2).check 3 = .error (.aboveMax 3 1 2) := by decide
example : (Refusal.belowMin 1 2 3).message =
    "schema version 1 is below minimum supported [2, 3]" := rfl
example : (Refusal.aboveMax 4 2 3).message =
    "schema version 4 is above maximum supported [2, 3]" := rfl
example : (Refusal.invalidRange 3 2).message =
    "invalid schema compatibility range [3, 2]" := rfl
example : Range.ofJson? (Range.toJson { min := 1, max := 2 }) = .ok { min := 1, max := 2 } := by
  decide +kernel
example : (Range.ofJson? (Range.toJson { min := 3, max := 2 })).isOk = false := by
  decide +kernel

end LungSpec.SchemaCompat
