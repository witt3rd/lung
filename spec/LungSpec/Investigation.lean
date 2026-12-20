import LungSpec.Money
import LeanJson.Compat

/-! Composable engagements L07/L10: session-scoped observation and cancellation.
    The DB checks the dedicated login and own immutable requests. Never turn
    lease disappearance, cancellation or a reported finding into settlement. -/
namespace LungSpec.Investigation
open LeanJson.Compat

def listQuery (session : String) :=
  ("select lung_engagement.investigations(:'session')", [("session",session)])

def cancelQuery (session request : String) :=
  ("select lung_engagement.cancel_investigation(:'session',:'request'::uuid)",
    [("session",session),("request",request)])

def held (reserved settled : Option Nat) : Nat :=
  if settled.isSome then 0 else reserved.getD 0

/-- L10: “Uncertain attempts retain their reservation”. Assumes a committed
    attempt and independent final meter row are faithfully reported. -/
theorem retain_until_meter (r : Nat) (positive : 0 < r) (s : Option Nat) :
    held (some r) s = r ↔ s = none := by
  cases s <;> simp [held, Ne.symm (Nat.ne_of_gt positive)]

example : held (some 10) none = 10 ∧ held (some 10) (some 0) = 0 := ⟨rfl,rfl⟩

private def amount (j : Json) (k : String) : Option (Option Nat) := do
  match j.getObjVal? k with
  | .error _ => return none
  | .ok (.str s) => return some (← s.toNat?)
  | _ => none

def row (j : Json) : Option Json := do
  let field := fun k => (j.getObjValAs? String k).toOption
  let state ← field "status"
  guard (["awaiting_approval","approval_expired","approved","queued","leased","uncertain",
    "cancelled","finding_reported","terminal"].contains state)
  let reserved ← amount j "reserved_pico"
  let settled ← amount j "settled_pico"
  guard (reserved != some 0 && (settled.isNone || reserved.isSome))
  let host := field "lease_host"
  guard ((state == "leased") == host.isSome)
  let label ← ["request","item","engagement","profile","revision"].mapM fun k => do
    return (k, Json.str (← field k))
  let version ← (j.getObjValAs? Nat "version").toOption
  return Json.mkObj (label ++ [("version",toJson version),("status",.str state),
    ("lease_host",toJson host),("held_usd",.str (Money.toDecimal (held reserved settled))),
    ("settled_usd",toJson (settled.map Money.toDecimal))])

def read (raw : String) : Except String (Option String) := do
  if raw.isEmpty then return none
  let .ok (.arr xs) := Json.parse raw | throw "invalid investigation list"
  let some results := xs.mapM row | throw "invalid investigation status"
  return some (Json.arr results).compress
end LungSpec.Investigation
