import Lean.Data.Json
import LungSpec.WireError
/-! # The chat-completions request and what a failed call does next, as functions (glue F2c)

`Llm.chatBody` built the request body of every model call (the model, each block as a message in order, `max_tokens` only when one was asked for, streaming by default, the tools and `tool_choice`), and
`Llm.chatRaw` decided, in I/O code, what a failed call is told (the breaker's refusal, a failed exchange) and whether to refresh the bearer and try once more. Here each is a function. The handler
passes the context to `body`, posts what it is given and performs the one retry the spec names.

* **A block is a message, byte for byte, in order** (`fields_messages`, `message_plain`, `message_json`): a block whose role is `@json` carries a whole provider message (a native assistant turn with tool calls, a tool result), any other
  is `{role, content}`; there is one message per block.
* **Lung limits nothing it was not told to** (`fields_max_tokens`): `max_tokens` is in the body exactly when one was asked for.
* **Streaming is the default and says what it wants** (`fields_stream`): a streamed call asks for the usage, a non-streaming one carries neither field.
* **Tools are declared only when given, and a final or compaction call forbids using them** (`fields_tools`, `fields_tool_choice`): `tool_choice` is `none` exactly when tools are given and switched off.
* **A failed call is retried once, only for a stale bearer** (`retryBearer_iff`): the refresh is for an `auth` failure, or an `invalid` one that speaks of the `Authorization` header (`LungSpec.WireError.refreshes`); a quota failure
  (the breaker's) is never retried (`retryBearer_quota`).

What is **not** proved: that the provider honours the fields, that the body is valid JSON text (Lean's `compress`). `impl/Lung/ChatRequestCheck.lean` pins every function against the handler code it replaced. -/
namespace LungSpec.ChatRequest
open Lean LungSpec

/-- One block as a message. -/
def message (role text : String) : Json :=
  if role == "@json" then ((Json.parse text).toOption.getD Json.null)
  else Json.mkObj [("role", role), ("content", text)]

theorem message_plain (role text : String) (h : (role == "@json") = false) : message role text = Json.mkObj [("role", role), ("content", text)] := by simp [message, h]

theorem message_json (text : String) : message "@json" text = (Json.parse text).toOption.getD Json.null := by simp [message]

/-- The fields of the body. No `max_tokens` unless one was asked for: lung does not limit what a model may produce; stream by default (a non-streaming reply can be capped by the provider whatever we send). -/
def fields (model : String) (maxTokens : Option Nat) (msgs : Array (String × String)) (tools : Option Json) (toolsOff stream : Bool) : List (String × Json) :=
  [("model", Json.str model), ("messages", Json.arr (msgs.map fun (role, text) => message role text))]
    ++ (match maxTokens with | some n => [("max_tokens", Json.num n)] | none => [])
    ++ (if stream then [("stream", Json.bool true), ("stream_options", Json.mkObj [("include_usage", Json.bool true)])] else [])
    ++ (match tools with
        | some t => [("tools", t)] ++ (if toolsOff then [("tool_choice", Json.str "none")] else [])
        | none => [])

/-- The request body for a context: each block is a message, in order, byte for byte. -/
def body (model : String) (maxTokens : Option Nat) (msgs : Array (String × String)) (tools : Option Json := none) (toolsOff : Bool := false) (stream : Bool := true) : String :=
  (Json.mkObj (fields model maxTokens msgs tools toolsOff stream)).compress

/-- Where a chat-completions call goes. -/
def chatUrl (base : String) : String := base ++ "/chat/completions"

theorem fields_messages (model : String) (mt : Option Nat) (msgs : Array (String × String)) (t : Option Json) (o s : Bool) :
    ("messages", Json.arr (msgs.map fun (role, text) => message role text)) ∈ fields model mt msgs t o s := by
  simp [fields]

theorem fields_model (model : String) (mt : Option Nat) (msgs : Array (String × String)) (t : Option Json) (o s : Bool) :
    ("model", Json.str model) ∈ fields model mt msgs t o s := by
  simp [fields]

/-- **Lung limits nothing it was not told to.** -/
theorem fields_max_tokens (model : String) (mt : Option Nat) (msgs : Array (String × String)) (t : Option Json) (o s : Bool) :
    (∃ v, ("max_tokens", v) ∈ fields model mt msgs t o s) ↔ mt.isSome = true := by
  cases mt <;> cases s <;> cases t <;> cases o <;> simp [fields]

theorem fields_stream (model : String) (mt : Option Nat) (msgs : Array (String × String)) (t : Option Json) (o s : Bool) :
    (∃ v, ("stream", v) ∈ fields model mt msgs t o s) ↔ s = true := by
  cases mt <;> cases s <;> cases t <;> cases o <;> simp [fields]

theorem fields_tools (model : String) (mt : Option Nat) (msgs : Array (String × String)) (t : Option Json) (o s : Bool) :
    (∃ v, ("tools", v) ∈ fields model mt msgs t o s) ↔ t.isSome = true := by
  cases mt <;> cases s <;> cases t <;> cases o <;> simp [fields]

theorem fields_tool_choice (model : String) (mt : Option Nat) (msgs : Array (String × String)) (t : Option Json) (o s : Bool) :
    (∃ v, ("tool_choice", v) ∈ fields model mt msgs t o s) ↔ (t.isSome = true ∧ o = true) := by
  cases mt <;> cases s <;> cases t <;> cases o <;> simp [fields]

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
