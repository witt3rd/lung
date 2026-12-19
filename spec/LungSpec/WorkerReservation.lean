import LungSpec.WorkerFunding

/-! K: no launch from a balance snapshot. Only the receipt of a committed
    reservation for the current delivery authorizes the attempt. A lost receipt
    leaves the hold outstanding; the worker never self-certifies a refund. -/
namespace LungSpec.WorkerReservation
open LeanJson.Compat

structure Request where
  msg : Nat
  generation : Nat
  item : String
  host : String
  project : String
  provider : String
  model : String
  cls : String
  allowance : String
  pico : Nat
  deriving DecidableEq, Repr

def request (claim prof : Json) (id host project : String) (r : WorkSteps.ResolvedRoute) : Option Request := do
  let msg ← (claim.getObjValAs? Nat "msg").toOption
  let gen ← (claim.getObjValAs? Nat "gen").toOption
  let cfg ← (WorkProfile.profileOfClass prof (some r.cls)).toOption
  let exposure ← WorkPrompt.picoOfUsd cfg.fuseUsd
  guard (msg > 0 && gen > 0 && exposure > 0)
  return ⟨msg, gen, id, host, project, r.resolved.providerRef, r.route.model, r.cls,
          r.resolved.allowanceId, exposure⟩

def sql : String := "select lung_worker.reserve_job(:'msg'::bigint, :'gen'::int, :'item', :'host', :'project', :'provider', :'model', :'class', :'allowance', :'pico'::numeric)::text"

def Request.vars (r : Request) : List (String × String) :=
  [("msg", toString r.msg), ("gen", toString r.generation), ("item", r.item), ("host", r.host),
   ("project", r.project), ("provider", r.provider), ("model", r.model), ("class", r.cls),
   ("allowance", r.allowance), ("pico", toString r.pico)]

def decode (raw : String) : Option Request := do
  let j ← (Json.parse raw).toOption
  let n := fun k => (j.getObjValAs? Nat k).toOption
  let s := fun k => (j.getObjValAs? String k).toOption
  return ⟨← n "msg", ← n "gen", ← s "item", ← s "host", ← s "project", ← s "provider",
    ← s "model", ← s "class", ← s "allowance", ← n "pico"⟩

def authorized (expected : Request) (receipt : Option Request) : Bool :=
  decide (receipt = some expected ∧ 0 < expected.pico)

theorem authorized_iff (expected : Request) (receipt : Option Request) :
    authorized expected receipt = true ↔ receipt = some expected ∧ 0 < expected.pico := by
  simp [authorized]

private def sample : Request := ⟨1, 2, "item", "host", "project", "provider", "model", "class", "a", 1⟩
example : authorized sample (some sample) = true ∧ authorized sample none = false ∧
    authorized sample (some {sample with generation := 1}) = false ∧
    authorized sample (some {sample with allowance := "other"}) = false := by decide +kernel

end LungSpec.WorkerReservation
