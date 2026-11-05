import LungSpec
/-! # A failed provider call as the handler classified it before the spec did (`LungSpec.WireError`)

The theorems say which class a status is, that the substrate's text is read field by field and that anything else is transport. They do not say it is the same table as
`Http.classifyError` had. This suite writes the old code out as it stood (`oldClassify`: the oracle) and compares the spec over the recorded provider errors, every status from 100
to 599 with each kind of message, and the odd shapes of text. Test code: not part of what `lung-agent` executes. -/
namespace Lung.WireErrorCheck
open LungSpec LungSpec.WireError

/-- `classifyError` as it was. -/
def oldClassify (e : String) : ProviderFailure × String :=
  match e.splitOn ":" with
  | "lung" :: tag :: ra :: rest =>
    let msg := ":".intercalate rest
    let retry : Option Nat := ra.toInt?.bind fun i => if i >= 0 then some i.toNat else none
    let lower := msg.toLower
    let cls : ProviderClass :=
      match tag with
      | "timeout" => .timeout
      | "output" => .output
      | "transport" => .transport
      | "interrupted" => .interrupted
      | _ =>
        match (tag.drop 4).toNat? with
        | some 401 | some 403 => .auth
        | some 402 => .quota
        | some 408 => .timeout
        | some 429 => .rateLimit
        | some 525 | some 526 => .invalid
        | some n =>
          if n ≥ 500 then .overloaded
          else if (lower.contains "context" && (lower.contains "length" || lower.contains "window"
              || lower.contains "too long" || lower.contains "maximum"))
              || lower.contains "prompt token count" || lower.contains "prompt is too long"
              || lower.contains "input is too long" || lower.contains "too many tokens"
              || (lower.contains "exceeds" && lower.contains "limit" && lower.contains "token") then .overflow
          else .invalid
        | none => .transport
    (⟨cls, retry⟩, msg)
  | _ => (⟨.transport, none⟩, e)

def messages : List String :=
  ["Rate limit exceeded", "This model's maximum context length is 8192 tokens", "prompt is too long: context window exceeded", "Prompt token count of 163000 exceeds the limit of 136000",
   "Input is too long for requested model", "too many tokens", "the context", "exceeds the limit", "exceeds the token limit", "Bad Authorization header", "", "a:b:c", "CONTEXT WINDOW"]

def tags : List String :=
  ((List.range 500).map fun i => s!"http{100 + i}") ++ ["timeout", "output", "transport", "interrupted", "weird", "http", "httpx", "htt", "http-1", "http0401", "", "HTTP401", "xxxx401", "http4x"]

def waits : List String := ["-1", "0", "5000", "-5", "", "x", "5.5", " 7", "+9", "007"]

def whole : List String :=
  ["connection refused", "", "lung", "lung:", "lung:a", "lung:a:b", "lung:http400", "lung:http400:-1", "lung:http400:-1:", "lung::-1:x", "lung:http400::x", "LUNG:http400:-1:x", "lunghttp400:-1:x",
   " lung:http400:-1:x", ":lung:http400:-1:x", "lung:http400:-1:a:b:c", "lung:http401:-1:No auth credentials found", "lung:http500:-1:Internal server error"]

def same (a b : ProviderFailure × String) : Bool := a.1.cls == b.1.cls && a.1.retryAfterMs == b.1.retryAfterMs && a.2 == b.2

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let chk (what : String) (c : Bool) : IO Nat := do
    unless c do IO.eprintln s!"[wire error check] FAILED: {what}"
    pure (if c then 0 else 1)
  for e in whole do
    n := n + 1
    bad := bad + (← chk s!"classify {repr e}" (same (classify e) (oldClassify e)))
  for t in tags do
    for m in messages do
      let e := s!"lung:{t}:-1:{m}"
      n := n + 1
      bad := bad + (← chk s!"classify {repr e}" (same (classify e) (oldClassify e)))
  for w in waits do
    let e := s!"lung:http429:{w}:slow down"
    n := n + 1
    bad := bad + (← chk s!"classify {repr e}" (same (classify e) (oldClassify e)))
  bad := bad + (← chk "the breaker's refusal is a quota failure" ((classify (breakerRefusal "calls per hour")).1.cls == .quota && (classify (breakerRefusal "calls per hour")).2 == "calls per hour"))
  bad := bad + (← chk "a failed exchange is an auth failure" ((classify (exchangeRefusal "log in again")).1.cls == .auth))
  bad := bad + (← chk "a stale bearer is refreshed on auth, or on invalid that names Authorization, and not otherwise"
    (refreshes ⟨.auth, none⟩ "" && refreshes ⟨.invalid, none⟩ "bad Authorization header" && !refreshes ⟨.invalid, none⟩ "bad request" && !refreshes ⟨.quota, none⟩ "Authorization"
      && !refreshes ⟨.overloaded, none⟩ "Authorization"))
  if bad == 0 then IO.println s!"wire error check: the spec classifies {n} substrate errors exactly as the handler did: ok"; return 0
  else return 1

end Lung.WireErrorCheck
