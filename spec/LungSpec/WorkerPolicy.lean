import LungSpec.InlineAcceptance

/-! The authenticated database port returns a delivery and its authoritative body,
    never a permission to override the independent acceptance decision. -/
namespace LungSpec.WorkerPolicy
open LeanJson.Compat

def sql := "select lung_worker.delivery_policy(:'delivery'::jsonb)::text"

def sameDelivery (expected actual body stored : Json) : Bool :=
  expected == actual && body == stored

theorem sameDelivery_iff (expected actual body stored : Json) :
    sameDelivery expected actual body stored = true ↔ expected = actual ∧ body = stored := by
  simp [sameDelivery]

/-- Missing, stale or substituted evidence is not an exemption. The caller passes
    this result through `AcceptanceDispatch.workerRoute` like the legacy port. -/
def policy (delivery : String) (body : Json) (raw : String) : Option String := do
  let expected ← (Json.parse delivery).toOption
  let row ← (Json.parse raw).toOption
  let actual ← (row.getObjVal? "delivery").toOption
  let stored ← (row.getObjVal? "body").toOption
  guard (sameDelivery expected actual body stored)
  let p ← (row.getObjValAs? String "project_requirement").toOption
  let t ← (row.getObjValAs? String "task_requirement").toOption
  return p ++ ":" ++ t

#guard policy "{}" (.str "one") "{\"delivery\":{},\"body\":\"two\",\"project_requirement\":\"exempt\",\"task_requirement\":\"exempt\"}" == none
end LungSpec.WorkerPolicy
