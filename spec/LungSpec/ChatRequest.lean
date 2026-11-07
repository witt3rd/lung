import LungSpec.WireError
/-! # Where a chat-completions call goes and what a failed call does next, as functions (glue F2c)

`Llm.chatRaw` decided, in I/O code, what a failed call is told (the breaker's refusal, a failed exchange) and whether to refresh the bearer and try once more. Here each is a function. The handler
posts what it is given and performs the one retry the spec names. (The request BODY, which this module used to build as a `Lean.Json` object, is the pinned library's: `LungSpec.WireRequest`.)

* **A failed call is retried once, only for a stale bearer** (`retryBearer_iff`): the refresh is for an `auth` failure, or an `invalid` one that speaks of the `Authorization` header (`LungSpec.WireError.refreshes`); a quota failure
  (the breaker's) is never retried (`retryBearer_quota`).

`impl/Lung/ChatRequestCheck.lean` pins every function against the handler code it replaced. -/
namespace LungSpec.ChatRequest
open LungSpec

/-- Where a chat-completions call goes. -/
def chatUrl (base : String) : String := base ++ "/chat/completions"

/-! ### After a failed call -/

/-- What the machine-wide breaker's refusal is told as, and what a failed Copilot exchange is told as: substrate text, so that it classifies (`WireError.breakerRefusal`, `exchangeRefusal`). A failed call is retried once with a
fresh bearer when the failure says the bearer was stale (`WireError.refreshes`): the failure's text is classified first. -/
def retryBearer (e : String) : Option Unit :=
  let (f, msg) := WireError.classify e
  if WireError.refreshes f msg then some () else none

theorem retryBearer_iff (e : String) : (retryBearer e).isSome = true ↔ WireError.refreshes (WireError.classify e).1 (WireError.classify e).2 = true := by
  unfold retryBearer
  by_cases h : WireError.refreshes (WireError.classify e).1 (WireError.classify e).2 = true <;> simp [h]

/-- **A quota failure (the breaker's refusal) is never retried with a fresh bearer.** -/
theorem retryBearer_quota (e : String) (h : (WireError.classify e).1.cls = .quota) : retryBearer e = none := by
  unfold retryBearer
  simp [WireError.refreshes_not_quota _ _ h]

end LungSpec.ChatRequest
