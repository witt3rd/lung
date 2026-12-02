import LeanJson.Compat
import LungSpec.SchemaCompat
/-! # `Lung.SchemaCompatCheck`: conformance suite for `LungSpec.SchemaCompat`

Verifies `LungSpec.SchemaCompat` (`Range`, `accepts`, `check`, `releaseRange`, `Refusal`, `bumpUpward`,
and `LeanJson.Compat` JSON codecs) offline inside `lung-check`:
1. `Range.valid`, `accepts`, `check`, `Range.accepts`, and `Range.check` across inclusive boundaries,
   single-version ranges, zero bounds, and inverted ranges (`min > max` always fails closed with `invalidRange`).
2. Two-release expand-contract (`releaseRange`): overlap at `n`, no gap across `[n - 1, n + 1]`,
   and fail-closed `belowMin` refusal when skipping a schema-bumping minor (`n - 2` against `[n, n + 1]`).
3. `Refusal.message` and `Refusal.toJson` typed fields (`kind`, `have`, `min`, `max`, `message`).
4. `Range.toJson` / `Range.ofJson?` round-trip (including `Json.compress` / `Json.parse`) and fail-closed
   rejection of inverted ranges, missing fields, wrong types, and negative numbers.
5. `bumpUpward` monotonicity, no-op when `target ≤ current`, and idempotence.
6. Mutant checks confirming the suite catches a broken exclusive upper bound or unguarded inverted range.

Test code: run by `lung-check` in Tier 1, never linked into `lung-agent`. -/
namespace Lung.SchemaCompatCheck

open LeanJson.Compat
open LungSpec.SchemaCompat

private def expectTrue (label : String) (ok : Bool) : Option String :=
  if ok then none else some s!"{label}: expected true, got false"

private def expectEq {α : Type} [DecidableEq α] [Repr α] (label : String) (got want : α) : Option String :=
  if got == want then none else some s!"{label}: got {reprStr got}, want {reprStr want}"

private def expectErr {α : Type} [Repr α] (label : String) (got : Except String α) : Option String :=
  match got with
  | .error _ => none
  | .ok v => some s!"{label}: expected error, got ok {reprStr v}"

private def expectErrContains {α : Type} [Repr α] (label : String) (got : Except String α) (needle : String) : Option String :=
  match got with
  | .ok v => some s!"{label}: expected error containing '{needle}', got ok {reprStr v}"
  | .error e =>
    if (e.splitOn needle).length > 1 then none
    else some s!"{label}: error '{e}' does not contain '{needle}'"

private def checkCompatWith (acceptsFn : Nat → Nat → Nat → Bool) (checkFn : Nat → Nat → Nat → Except Refusal Unit) :
    List String := Id.run do
  let mut errs : List String := []
  let push (r : Option String) : List String :=
    match r with | some m => [m] | none => []

  -- Boundary & equivalence matrix
  for minV in [0, 1, 2, 3, 5] do
    for maxV in [0, 1, 2, 3, 4] do
      for obs in [0, 1, 2, 3, 4, 5, 6] do
        let a := acceptsFn minV maxV obs
        let c := checkFn minV maxV obs
        let expectedOk := minV <= obs && obs <= maxV
        if a != expectedOk then
          errs := errs ++ [s!"accepts {minV} {maxV} {obs}: got {a}, want {expectedOk}"]
        if c.isOk != a then
          errs := errs ++ [s!"check/accepts mismatch for ({minV}, {maxV}, {obs}): check.isOk={c.isOk}, accepts={a}"]
        if minV > maxV then
          errs := errs ++ push (expectEq s!"inverted ({minV}, {maxV}, {obs})" c (.error (.invalidRange minV maxV)))
        else if obs < minV then
          errs := errs ++ push (expectEq s!"below ({minV}, {maxV}, {obs})" c (.error (.belowMin obs minV maxV)))
        else if obs > maxV then
          errs := errs ++ push (expectEq s!"above ({minV}, {maxV}, {obs})" c (.error (.aboveMax obs minV maxV)))
        else
          errs := errs ++ push (expectEq s!"ok ({minV}, {maxV}, {obs})" c (.ok ()))
  errs

def selfTest : IO UInt32 := do
  let failuresR ← IO.mkRef ([] : List String)
  let addFailure (m : String) : IO Unit := failuresR.modify (· ++ [m])
  let record (r : Option String) : IO Unit := do
    if let some m := r then addFailure m

  -- 1. Core accepts/check matrix & Range wrappers
  for m in checkCompatWith accepts check do addFailure m

  let rSingle : Range := { min := 3, max := 3 }
  let rWindow : Range := { min := 2, max := 4 }
  let rInverted : Range := { min := 5, max := 3 }
  record (expectTrue "rSingle.valid" rSingle.valid)
  record (expectTrue "rWindow.valid" rWindow.valid)
  record (expectTrue "!rInverted.valid" (!rInverted.valid))
  record (expectTrue "rSingle.accepts 3" (rSingle.accepts 3))
  record (expectTrue "!rSingle.accepts 2" (!rSingle.accepts 2))
  record (expectTrue "!rSingle.accepts 4" (!rSingle.accepts 4))
  record (expectEq "rWindow.check 2" (rWindow.check 2) (.ok ()))
  record (expectEq "rWindow.check 4" (rWindow.check 4) (.ok ()))
  record (expectEq "rWindow.check 1" (rWindow.check 1) (.error (.belowMin 1 2 4)))
  record (expectEq "rWindow.check 5" (rWindow.check 5) (.error (.aboveMax 5 2 4)))
  record (expectEq "rInverted.check 4" (rInverted.check 4) (.error (.invalidRange 5 3)))

  -- 2. Two-release expand-contract (releaseRange)
  record (expectEq "releaseRange 0" (releaseRange 0) { min := 0, max := 0 })
  for n in [1, 2, 3, 5] do
    let cur := releaseRange n
    let next := releaseRange (n + 1)
    record (expectTrue s!"releaseRange {n} valid" cur.valid)
    record (expectTrue s!"releaseRange {n + 1} valid" next.valid)
    record (expectTrue s!"overlap at {n} in cur" (cur.accepts n))
    record (expectTrue s!"overlap at {n} in next" (next.accepts n))
    for s in [n - 1, n, n + 1] do
      record (expectTrue s!"no gap at s={s} for n={n}" (cur.accepts s || next.accepts s))
  for n in [2, 3, 5] do
    let next := releaseRange (n + 1)
    record (expectTrue s!"skip minor rejected {n}" (!next.accepts (n - 2)))
    record (expectEq s!"skip minor check {n}" (next.check (n - 2)) (.error (.belowMin (n - 2) n (n + 1))))

  -- 3. Refusal.message & Refusal.toJson
  let rBelow := Refusal.belowMin 1 2 3
  let rAbove := Refusal.aboveMax 4 2 3
  let rBad := Refusal.invalidRange 3 2
  record (expectEq "belowMin message" rBelow.message "schema version 1 is below minimum supported [2, 3]")
  record (expectEq "aboveMax message" rAbove.message "schema version 4 is above maximum supported [2, 3]")
  record (expectEq "invalidRange message" rBad.message "invalid schema compatibility range [3, 2]")

  let jBelow := rBelow.toJson
  record (expectEq "belowMin json kind" (jBelow.getObjValAs? String "kind") (.ok "below_min"))
  record (expectEq "belowMin json have" (jBelow.getObjValAs? Nat "have") (.ok 1))
  record (expectEq "belowMin json min" (jBelow.getObjValAs? Nat "min") (.ok 2))
  record (expectEq "belowMin json max" (jBelow.getObjValAs? Nat "max") (.ok 3))
  record (expectEq "belowMin json message" (jBelow.getObjValAs? String "message") (.ok rBelow.message))

  let jAbove := rAbove.toJson
  record (expectEq "aboveMax json kind" (jAbove.getObjValAs? String "kind") (.ok "above_max"))
  record (expectEq "aboveMax json have" (jAbove.getObjValAs? Nat "have") (.ok 4))
  record (expectEq "aboveMax json min" (jAbove.getObjValAs? Nat "min") (.ok 2))
  record (expectEq "aboveMax json max" (jAbove.getObjValAs? Nat "max") (.ok 3))
  record (expectEq "aboveMax json message" (jAbove.getObjValAs? String "message") (.ok rAbove.message))

  let jBad := rBad.toJson
  record (expectEq "invalidRange json kind" (jBad.getObjValAs? String "kind") (.ok "invalid_range"))
  record (expectEq "invalidRange json min" (jBad.getObjValAs? Nat "min") (.ok 3))
  record (expectEq "invalidRange json max" (jBad.getObjValAs? Nat "max") (.ok 2))
  record (expectEq "invalidRange json message" (jBad.getObjValAs? String "message") (.ok rBad.message))
  record (expectTrue "invalidRange json omits have" (!(jBad.getObjVal? "have").isOk))

  -- 4. Range JSON round-trip & fail-closed decoding
  for r in [{ min := 0, max := 0 }, { min := 1, max := 2 }, { min := 3, max := 5 }] do
    let encoded := r.toJson
    record (expectEq s!"Range.ofJson? {reprStr r}" (Range.ofJson? encoded) (.ok r))
    match Json.parse encoded.compress with
    | .error e => addFailure s!"Json.parse failed for {reprStr r}: {e}"
    | .ok parsed => record (expectEq s!"Range round-trip {reprStr r}" (Range.ofJson? parsed) (.ok r))

  record (expectErrContains "Range.ofJson? inverted"
    (Range.ofJson? (Range.toJson { min := 4, max := 2 }))
    "invalid schema compatibility range [4, 2]")
  record (expectErr "Range.ofJson? missing min"
    (Range.ofJson? (Json.mkObj [("max", .num (JsonNumber.fromInt 2))])))
  record (expectErr "Range.ofJson? missing max"
    (Range.ofJson? (Json.mkObj [("min", .num (JsonNumber.fromInt 1))])))
  record (expectErr "Range.ofJson? wrong type"
    (Range.ofJson? (Json.mkObj [("min", .str "1"), ("max", .num (JsonNumber.fromInt 2))])))
  record (expectErr "Range.ofJson? negative"
    (Range.ofJson? (Json.mkObj [("min", .num (JsonNumber.fromInt (-1))), ("max", .num (JsonNumber.fromInt 2))])))
  record (expectErr "Range.ofJson? non-object"
    (Range.ofJson? (.arr #[])))

  -- 5. bumpUpward laws
  record (expectEq "bumpUpward 1 3" (bumpUpward 1 3) 3)
  record (expectEq "bumpUpward 3 2" (bumpUpward 3 2) 3)
  record (expectEq "bumpUpward 0 0" (bumpUpward 0 0) 0)
  for cur in [0, 1, 3, 5] do
    for target in [0, 1, 2, 4, 6] do
      let bumped := bumpUpward cur target
      record (expectTrue s!"bumpUpward monotone ({cur}, {target})" (cur <= bumped))
      record (expectEq s!"bumpUpward idempotent ({cur}, {target})" (bumpUpward bumped target) bumped)
      if target <= cur then
        record (expectEq s!"bumpUpward no-op ({cur}, {target})" bumped cur)

  -- 6. Mutants must be caught by checkCompatWith
  let mutantStrictMax (min max obs : Nat) : Bool := min <= obs && obs < max
  if (checkCompatWith mutantStrictMax check).isEmpty then
    addFailure "mutant (exclusive upper bound) was not caught"
  let mutantIgnoreInverted (min max obs : Nat) : Except Refusal Unit :=
    if obs < min then .error (.belowMin obs min max)
    else if obs > max then .error (.aboveMax obs min max)
    else .ok ()
  if (checkCompatWith accepts mutantIgnoreInverted).isEmpty then
    addFailure "mutant (unguarded inverted range) was not caught"

  let failures ← failuresR.get
  for f in failures do
    IO.eprintln s!"[schema-compat-check] {f}"
  if failures.isEmpty then
    IO.println "schema-compat-check: ok (Range, accepts, check, releaseRange, Refusal, JSON, bumpUpward, 2 mutants caught)"
    pure 0
  else
    pure 1

end Lung.SchemaCompatCheck
