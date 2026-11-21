import LungSpec.Flow
import LeanJson.Parse
import LeanJson.PrintBytes
/-! # WasmSpike: ONE view function, JSON bytes in, JSON bytes out (scratch code of the wasm study; not product code)

`view` reads `{"remaining":N,"capacity":N,"history":[N,...],"qlo":N,"qhi":N}` (whole numbers) and answers with the proved `LungSpec.Flow` functions: the forecast, the two quantiles and the sorted history.
Anything else is a typed refusal `{"refused":"<code>"}` (the codes are fixed words; nothing here reads prose). Imports: `LungSpec.Flow` (Init only) and the family's `LeanJson` (Init only). -/
namespace WasmSpike
open LeanJson

def digitOf (c : Char) : Digit := ⟨(c.toNat - 48) % 10, Nat.mod_lt _ (by decide)⟩

/-- A whole number as a JSON lexeme (no sign, no fraction, no exponent). -/
def numOf (n : Nat) : Value :=
  match Nat.toDigits 10 n with
  | [] => .num ⟨false, .zero, none, none⟩
  | c :: cs =>
    let d := (c.toNat - 48) % 10
    if d = 0 then .num ⟨false, .zero, none, none⟩
    else .num ⟨false, .nz ⟨(d - 1) % 9, Nat.mod_lt _ (by decide)⟩ (cs.map digitOf), none, none⟩

/-- A lexeme that is a whole number (no sign, fraction or exponent) as a `Nat`. -/
def natOf? : Value → Option Nat
  | .num ⟨false, ip, none, none⟩ =>
    some (match ip with
      | .zero => 0
      | .nz l r => r.foldl (fun a d => a * 10 + d.val) (l.val + 1))
  | _ => none

def field (ms : List (String × Value)) (k : String) : Option Value := (ms.find? (fun p => p.1 == k)).map (·.2)

def refuse (code : String) : Value := .obj [("refused", .str code)]

def natList? : List Value → Option (List Nat)
  | [] => some []
  | v :: vs => do let a ← natOf? v; let r ← natList? vs; pure (a :: r)

def forecastValue : LungSpec.Flow.Forecast → Value
  | .interval lo hi => .obj [("kind", .str "interval"), ("lo", numOf lo), ("hi", numOf hi)]
  | .noCapacity => .obj [("kind", .str "noCapacity")]
  | .noHistory => .obj [("kind", .str "noHistory")]

def viewValue (v : Value) : Value :=
  match v with
  | .obj ms =>
    match (field ms "remaining").bind natOf?, (field ms "capacity").bind natOf?, (field ms "qlo").bind natOf?, (field ms "qhi").bind natOf?,
      (match field ms "history" with | some (.arr xs) => natList? xs | _ => none) with
    | some r, some c, some lo, some hi, some h =>
      .obj [("forecast", forecastValue (LungSpec.Flow.forecast r c h lo hi)), ("qlo", numOf (LungSpec.Flow.quantile h lo)), ("qhi", numOf (LungSpec.Flow.quantile h hi)),
            ("sorted", .arr ((LungSpec.Flow.sortNat h).map numOf))]
    | _, _, _, _, _ => refuse "shape"
  | _ => refuse "shape"

/-- The export: bytes in, bytes out. -/
@[export wasm_spike_view] def view (input : ByteArray) : ByteArray :=
  match parseFast input with
  | .error .syntax => printBytes (refuse "syntax")
  | .error .depth => printBytes (refuse "depth")
  | .ok v => printBytes (viewValue v)

end WasmSpike
