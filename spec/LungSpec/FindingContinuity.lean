import LungSpec.ChatTrace
import LungSpec.EngagementResult
import LungSpec.McpClient

/-! Native finding readback before a model resumes. The host owns the journal,
    MCP launcher and login. A model-supplied tool name must never select an
    arbitrary replay effect. Only the supervisor's bound read may be repeated. -/
namespace LungSpec.FindingContinuity
open LeanJson.Compat McpClient

structure Evidence where
  tool : String
  body : String
  deriving BEq

/-- Match actual call numbers, not provider IDs (which can recur across turns).
    Keep only successful results. A lost or truncated envelope cannot be matched
    to a current receipt and must not silently turn into an empty review. -/
def evidence (entries : Array Entry) : List Evidence := Id.run do
  let mut texts : Array String := #[]
  let mut calls : List (Nat × String) := []
  let mut seen := []
  for e in entries do
    match e with
    | .put _ text => texts := texts.push text
    | .ev (.llmReply (.ref h _) _ cs _) _ =>
      if let some (_, names) := ChatTrace.readReply (texts[h]?.getD "") cs then
        for c in cs, call in names do
          calls := calls.filter (·.1 != c.id)
          if call.name.startsWith "mcp__" && call.name.endsWith "__finding" then
            calls := (c.id, call.name) :: calls
    | .ev (.toolDone r h _) _ =>
      if let some tool := calls.lookup r.callId then
        if r.outcome.isOk then
          let body := ((ChatTrace.readResult (texts[h]?.getD "")).map Prod.snd).getD ""
          seen := ⟨tool,body⟩ :: seen
    | _ => pure ()
  return seen.eraseDups

/-- Composable engagements L10: “Keep the correct binding” (`pool/README.md`,
    Attach a finding). Require a direct, trusted queue command, never a URL or
    executable supplied by the journal. Configuration itself is host authority. -/
def boundTo (e : Evidence) (cfg : McpServerConfig) : Bool := Id.run do
  let .stdio cmd ["finding-port", engagement, item] _ := cfg.transport | return false
  let .ok j := Json.parse e.body | return false
  return (System.FilePath.mk cmd).isAbsolute && (System.FilePath.mk cmd).fileName == some "lung-queue" &&
    (qualifyToolName cfg.name "finding").toOption == some e.tool &&
    cfg.allowedTools.all (·.contains "finding") &&
    EngagementResult.field j "engagement" == some engagement && EngagementResult.field j "item" == some item

/-- An authorized pending assignment can progress; actual evidence cannot be
    replaced. Compare the exact redacted wire the model saw, not just its ID. -/
def current (old fresh : String) : Bool := Id.run do
  let .ok j := Json.parse old | return false
  let .ok now := Json.parse fresh | return false
  let key := fun k => EngagementResult.field j k
  unless ["engagement", "item", "revision"].all (fun k => (key k).isSome && key k == EngagementResult.field now k) do return false
  return old == fresh || key "status" == some "pending"

/-- `docs/composable-engagements/ROADMAP.md`, L09–10: “Scope and retraction
    checks apply on handoff, replay and recall.” For non-pending records this
    establishes exact content continuity, assuming an authenticated current read. -/
theorem no_substitution (old fresh : String) (j : Json) (h : Json.parse old = .ok j)
    (done : EngagementResult.field j "status" ≠ some "pending") (ok : current old fresh = true) :
    old = fresh := by
  simp [current, h] at ok
  split at ok <;> simp_all
  split at ok <;> simp_all [Id.run, pure]

private def witness := "{\"engagement\":\"e\",\"item\":\"i\",\"revision\":\"v1\",\"status\":\"finding\"}"
#guard current witness witness
#guard !current witness (witness.replace "v1" "v2")

def refusal := "assignment finding unavailable for replay"

/-- A client override alone is not permission to launch a replay reader. -/
def check {m : Type → Type} [Monad m] (entries : Array Entry) (signed : Bool)
    (config : m (Option String)) (client : Option String)
    (call : McpServerConfig → JsonRpcRequest → m (Except String JsonRpcResponse)) : m Bool := do
  let prior := evidence entries
  if prior.isEmpty then return true
  unless signed do return false
  let trusted ← config
  if client.isSome && client != trusted then return false
  let .ok servers := parseServerConfigs trusted | return false
  for e in prior do
    let [server] := servers.filter (boundTo e) | return false
    let .ok reply ← call server (encodeToolsCallRequest (.num 1) "finding" (Json.mkObj [])) | return false
    let (success, result) := renderCallResponse reply
    unless success && current e.body result do return false
  return true

end LungSpec.FindingContinuity
