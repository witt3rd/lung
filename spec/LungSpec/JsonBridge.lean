import Lean.Data.Json
import LeanJson.Compat
/-! # LungSpec.JsonBridge: temporary AST bridge between `Lean.Json` and `LeanJson.Compat.Json`

TEMPORARY(until: all `Lean.Data.Json` importers migrate to `LeanJson.Compat` per `docs/studies/binary-diet/replan.md`).
Converts between `Lean.Json` / `Lean.JsonNumber` and `LeanJson.Compat.Json` / `LeanJson.Compat.JsonNumber`.
Deleted in the final Binary diet cleanup slice. -/
namespace LungSpec.JsonBridge

/-- Convert `Lean.JsonNumber` to `LeanJson.Compat.JsonNumber`. -/
def numOfLean (n : Lean.JsonNumber) : LeanJson.Compat.JsonNumber :=
  ⟨n.mantissa, n.exponent⟩

/-- Convert `LeanJson.Compat.JsonNumber` to `Lean.JsonNumber`. -/
def numToLean (n : LeanJson.Compat.JsonNumber) : Lean.JsonNumber :=
  ⟨n.mantissa, n.exponent⟩

/-- Convert `Lean.Json` to `LeanJson.Compat.Json`. -/
partial def ofLean : Lean.Json → LeanJson.Compat.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (numOfLean n)
  | .str s => .str s
  | .arr a => .arr (a.map ofLean)
  | .obj m => .mkObj (m.toList.map fun (k, v) => (k, ofLean v))

/-- Convert `LeanJson.Compat.Json` to `Lean.Json`. -/
partial def toLean : LeanJson.Compat.Json → Lean.Json
  | .null => .null
  | .bool b => .bool b
  | .num n => .num (numToLean n)
  | .str s => .str s
  | .arr a => .arr (a.map toLean)
  | .obj m => .mkObj (m.toList.map fun (k, v) => (k, toLean v))

end LungSpec.JsonBridge
