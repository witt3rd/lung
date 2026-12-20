import LungSpec.BrokerMint
import LungSpec.HttpEndpoint
import LungSpec.DispatchFinding
import LungSpec.CliPlan

/-! Composable engagements L10: “Deliver only the selected authority.”
    The supervisor trusts a dedicated HTTPS broker, not a URL in a work item.
    Compare its response with the pinned ticket before credential delivery.
    Account isolation at the broker and truthful provider evidence are assumptions. -/
namespace LungSpec.FindingBroker
open LeanJson.Compat BrokerMint

structure Grant where
  request : MintRequest
  credential : String

def mintBody (g : Grant) : String :=
  ((mintRequestBody g.request).setObjVal! "credential_ref" (.str g.credential)).compress

def revokeBody (g : Grant) (hash : String) : String :=
  (Json.mkObj [("project",.str g.request.project),("run_id",.str g.request.runId),
    ("credential_ref",.str g.credential),("allowance_id",.str g.request.allowanceId),("key_hash",.str hash)]).compress

def matchesGrant (g : Grant) (j : Json) : Bool :=
  let s := EngagementResult.field j
  (j.getObjValAs? Bool "ok").toOption == some true && s "provider" == some "openrouter" &&
    s "project" == some g.request.project && s "run_id" == some g.request.runId &&
    s "name" == some (mintedKeyName g.request) && s "allowance_id" == some g.request.allowanceId &&
    s "credential_ref" == some g.credential && s "limit_pico" == some (toString g.request.limit)

/-- A swapped account, project, credential or run cannot match even at equal cost. -/
theorem account_bound (g : Grant) (j : Json) (h : matchesGrant g j = true) :
    EngagementResult.field j "project" = some g.request.project ∧
    EngagementResult.field j "allowance_id" = some g.request.allowanceId ∧
    EngagementResult.field j "credential_ref" = some g.credential ∧
    EngagementResult.field j "run_id" = some g.request.runId := by
  simp [matchesGrant] at h
  exact ⟨h.1.1.1.1.1.2,h.1.1.2,h.1.2,h.1.1.1.1.2⟩

def receipt (g : Grant) (now : Nat) (raw : String) : Option (String × String) := do
  let j ← (Json.parse raw).toOption
  guard (matchesGrant g j)
  let expiry ← (j.getObjValAs? Nat "expires_ms").toOption
  guard (now < expiry && expiry ≤ g.request.expiresBy * 1000)
  let hash ← EngagementResult.field j "hash"
  let key ← EngagementResult.field j "key"
  guard (!hash.isEmpty && !key.isEmpty && key.toList.all (fun c => '!' ≤ c && c ≤ '~'))
  return (hash,key)

private def sample : Grant := ⟨⟨"a","run","budget-a",.money "USD",1500000000000,1800000030⟩,"ref-a"⟩
private def answer := "{\"ok\":true,\"provider\":\"openrouter\",\"project\":\"a\",\"run_id\":\"run\",\"name\":\"a:run\",\"allowance_id\":\"budget-a\",\"credential_ref\":\"ref-a\",\"limit_pico\":\"1500000000000\",\"expires_ms\":1800000030000,\"hash\":\"fixture\",\"key\":\"synthetic-only\"}"
#guard (receipt sample 1800000000000 answer).isSome
#guard (receipt sample 1800000030000 answer).isNone
#guard (receipt sample 0 (answer.replace "budget-a" "budget-b")).isNone
#guard (receipt sample 0 (answer.replace "ref-a" "ref-b")).isNone

def revoked (hash raw : String) : Bool := Id.run do
  let .ok j := Json.parse raw | return false
  let flag := fun k => (j.getObjValAs? Bool k).toOption == some true
  return flag "ok" && EngagementResult.field j "key_hash" == some hash &&
    (flag "deleted" || flag "already_absent")

/-- No retry after an unknown effect. The I/O ports convert errors into none
    or false so even a failed worker gets a revocation attempt. -/
def withKey {m : Type → Type} [Monad m] (g : Grant) (now : m Nat)
    (post : String → String → m (Option String)) (useKey : String → m Bool) : m Bool := do
  if (← now) ≥ g.request.expiresBy * 1000 then return false
  let some raw ← post "mint" (mintBody g) | return false
  let some (hash,key) := receipt g (← now) raw | return false
  let done ← useKey key
  let some response ← post "revoke" (revokeBody g hash) | return false
  return done && revoked hash response

private def exercise (reply : String) (worker : Bool) : Bool × List String :=
  let post := fun op (_ : String) => do
    modify (fun ops : List String => ops ++ [op])
    return some (if op == "mint" then reply else "{\"ok\":true,\"deleted\":true,\"key_hash\":\"fixture\"}")
  let start := fun (_ : String) => do
    modify (fun ops : List String => ops ++ ["start"])
    pure worker
  (withKey (m := StateM (List String)) sample (pure 1800000000000) post start).run []

#guard exercise answer true == (true,["mint","start","revoke"])
#guard exercise answer false == (false,["mint","start","revoke"])
#guard exercise (answer.replace "ref-a" "ref-b") true == (false,["mint"])

/-- The host can refuse a project; it cannot pick another provider or
    redirect an OpenRouter credential to a custom endpoint. Legacy local
    fixture runners have no access to the scoped mint port. -/
def deliver {m : Type → Type} [Monad m] (item : String) (t : DispatchFinding.Ticket)
    (env : String → m (Option String)) (now : m Nat)
    (send : String → String → String → m (Option String))
    (start : Option String → m Bool) : m Bool := do
  let b := t.binding
  let project ← env "LUNG_FINDING_BROKER_PROJECT"
  let url ← env "LUNG_FINDING_BROKER_URL"
  let token ← env "LUNG_FINDING_BROKER_TOKEN"
  if b.provider.kind != "openrouter" then
    if project.isSome || url.isSome || token.isSome || b.endpoint == CliPlan.defaultBase then return false
    return ← start none
  let .broker ref := b.provider.credentialSource | return false
  unless project == some b.project && b.endpoint == CliPlan.defaultBase do return false
  let some bearer := token | return false
  unless !bearer.isEmpty && bearer.toList.all (fun c => '!' ≤ c && c ≤ '~') do return false
  let some base := url.map normalizeEndpoint | return false
  let some ep := HttpEndpoint.parse base | return false
  unless ep.tls && ep.target == "/" do return false
  let g : Grant := ⟨⟨b.project,item,b.provider.allowanceId,.money "USD",t.maxPico,t.deadline / 1000⟩,ref.val⟩
  withKey g now (fun op body => send (base ++ "/v1/finding/openrouter/" ++ op) (brokerAuthHeader bearer) body)
    (fun key => start (some key))

end LungSpec.FindingBroker
