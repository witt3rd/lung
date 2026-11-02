import Lung.Http
/-! The provider-error classification table, tested against recorded substrate errors (S7-26). Each
case is the exact `lung:<tag>:<retry_ms>:<message>` string the C substrate produced for a real
provider response; `--selftest` runs them offline and fails on any mismatch. -/
open LungSpec

namespace Lung

/-- (substrate error, expected class, expected retry-after in ms). -/
def classifyCases : List (String × ProviderClass × Option Nat) := [
  ("lung:http429:5000:Rate limit exceeded", .rateLimit, some 5000),
  ("lung:http429:-1:Too many requests", .rateLimit, none),
  ("lung:http401:-1:No auth credentials found", .auth, none),
  ("lung:http403:-1:Forbidden", .auth, none),
  ("lung:http402:-1:Insufficient credits", .quota, none),
  ("lung:http408:-1:Request timeout", .timeout, none),
  ("lung:http500:-1:Internal server error", .overloaded, none),
  ("lung:http502:-1:Bad gateway", .overloaded, none),
  ("lung:http503:30000:Service unavailable", .overloaded, some 30000),
  ("lung:http525:-1:SSL handshake failed", .invalid, none),
  ("lung:http400:-1:This model's maximum context length is 8192 tokens", .overflow, none),
  ("lung:http400:-1:prompt is too long: context window exceeded", .overflow, none),
  ("lung:http400:-1:prompt token count of 163000 exceeds the limit of 136000", .overflow, none),
  ("lung:http400:-1:Input is too long for requested model", .overflow, none),
  ("lung:http400:-1:Invalid request: unknown parameter", .invalid, none),
  ("lung:http404:-1:No endpoints found for model", .invalid, none),
  ("lung:http404:-1:copilot token exchange: not found", .invalid, none),
  ("lung:http400:-1:bad request: Authorization header is badly formatted", .invalid, none),
  ("lung:timeout:-1:deadline exceeded", .timeout, none),
  ("lung:output:-1:malformed response", .output, none),
  ("lung:transport:-1:connection reset by peer", .transport, none),
  ("lung:interrupted:-1:cancelled", .interrupted, none),
  ("connection refused", .transport, none),
  ("lung:weird:-1:something", .transport, none)]

def runClassifyTests : IO UInt32 := do
  let mut bad := 0
  for (e, cls, ra) in classifyCases do
    let (f, _) := classifyError e
    if f.cls != cls || f.retryAfterMs != ra then
      IO.eprintln s!"MISMATCH {e}: got {repr f.cls} {f.retryAfterMs}, want {repr cls} {ra}"
      bad := bad + 1
  IO.println s!"classification: {classifyCases.length - bad}/{classifyCases.length} cases ok"
  return if bad == 0 then 0 else 1

end Lung
