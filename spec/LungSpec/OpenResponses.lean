import VbmLlm.OpenResponses
import LungSpec.WireReply

/-! Adapt the shared Open Responses decoder to Lung's stored calls and accounting. -/
namespace LungSpec.OpenResponses

abbrev rewriteEndpointUrl := VbmLlm.OpenResponses.rewriteEndpointUrl
abbrev fromChatCompletionBody := VbmLlm.OpenResponses.fromChatCompletionBody

def toWireReply (r : VbmLlm.OpenResponses.DecodedReply) : WireReply.Reply :=
  { content := r.content
    calls := r.calls.toArray.map fun tc => { id := tc.id, name := tc.name, args := tc.arguments }
    cost := 0
    served := r.served
    finish := r.finish
    cache := r.usage.map fun u => (u.promptTokens.getD 0, u.cachedTokens.getD 0)
    usage := r.usage
    provider := none
    reasoning := r.reasoning
    reportedCost := none }

theorem preserves_call_ids (r : VbmLlm.OpenResponses.DecodedReply) :
    (toWireReply r).calls.toList.map (·.id) = r.calls.map (·.id) := by
  simp [toWireReply, Function.comp_def]

def decodeIfOpenResponses (raw : String) : Option (Except String WireReply.Reply) :=
  (VbmLlm.OpenResponses.decodeIfOpenResponses raw).map (·.map toWireReply)

end LungSpec.OpenResponses
