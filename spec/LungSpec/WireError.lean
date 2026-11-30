import LungSpec.Actor
import VbmLlm.Error
/-! # What a failed provider call is: the substrate's error text read as a classified failure, as functions (glue F2a)

The C substrate reports a failed HTTP call as `lung:<tag>:<retry_after_ms>:<message>`; `Lung.classifyError` read that text and decided which `ProviderClass` it is, whether the
provider asked for a wait, and what the message is. That decision drives the retry ladder (`ProviderClass.retryable`, `retryDelay`) and so what a run does after a failure,
and it sat in a handler (2,038 expression nodes, all of it a chain of `if`s and string tests). Here it is a function. The handler passes the text and uses the answer.

* **A text that is not the substrate's is a transport failure, whole** (`classify_other`): it names no wait and keeps the text as the message.
* **The substrate's text is read field by field** (`classify_lung`): the tag decides the class (`classOfTag`), the third field is the wait (`retryOf`: a non-negative integer, `-1` means none) and the
  message is everything after, colons included.
* **The four named tags are the four classes** (`classOfTag_timeout`, `_output`, `_transport`, `_interrupted`); any other tag is `httpNNN` and is read by its status (`classOfTag_http`), a tag that
  is neither is a transport failure (`classOfTag_unknown`).
* **The status decides, the words only split the rest** (the map of statuses is the pinned library's, `VbmLlm.ErrorClass.ofStatus`, decision 0015; lung passes its words heuristic `overflowText` as `contextWords`: `classOfStatus_auth`, `_quota`, `_timeout`, `_rateLimit`, `_invalid_tls`, `_server`): 401 and 403 are `auth`, 402 `quota`, 408 `timeout`, 429 `rateLimit`, 525 and 526
  `invalid`, any other 5xx `overloaded`; below 500 the message says whether the context was too long (`overflow`) and otherwise the request is `invalid` (`classOfStatus_overflow`: a context overflow is a client
  error whose words say so, never a server's).
* **The wording lung itself gives a failure it raises** (`breakerRefusal`, `exchangeRefusal`) is substrate text too, so it classifies as what it is: a refused call quota and a failed exchange an `auth` failure
  (`classOfStatus_quota`, `classOfStatus_auth`). A stale bearer is refreshed once, on an `auth` failure or an `invalid` one that speaks of the `Authorization` header (`refreshes_auth`, `refreshes_only`).

What is **not** proved: that the substrate writes `lung:tag:ms:message` for the failure it saw (the C boundary, `docs/trust-boundary.md`). `impl/Lung/WireErrorCheck.lean` pins every function against the handler code it replaced
and against the recorded provider errors. -/
namespace LungSpec.WireError
open LungSpec

/-! ### The wait -/

/-- The provider's wait, in ms: a non-negative integer; `-1` (the substrate's "none") and anything unreadable name no wait. -/
def retryOf (ra : String) : Option Nat := ra.toInt?.bind fun i => if i ≥ 0 then some i.toNat else none

/-- A wait is a number the text says, and a negative one is none. -/
theorem retryOf_some (s : String) (n : Nat) (h : retryOf s = some n) : s.toInt? = some (n : Int) := by
  unfold retryOf at h
  cases hi : s.toInt? with
  | none => simp [hi] at h
  | some i =>
    simp only [hi, Option.bind_some] at h
    split at h
    · rename_i hge; simp at h; subst h; simp [Int.toNat_of_nonneg hge]
    · simp at h

theorem retryOf_neg (s : String) (i : Int) (h : s.toInt? = some i) (hn : i < 0) : retryOf s = none := by
  simp [retryOf, h, show ¬ (i ≥ 0) by omega]

/-! ### The class -/

/-- Does a client error say the context was too long? -/
def overflowText (lower : String) : Bool :=
  (lower.contains "context" && (lower.contains "length" || lower.contains "window" || lower.contains "too long" || lower.contains "maximum"))
    || lower.contains "prompt token count" || lower.contains "prompt is too long" || lower.contains "input is too long"
    || lower.contains "too many tokens" || (lower.contains "exceeds" && lower.contains "limit" && lower.contains "token")

/-- The class of an HTTP status (`lower` is the message, lower-cased): the pinned library's total map (`VbmLlm.ErrorClass.ofStatus`, decision 0015) with the words that mean a context was too long
(`overflowText`, lung's heuristic) as its `contextWords`. -/
def classOfStatus (n : Nat) (lower : String) : ProviderClass :=
  match VbmLlm.ErrorClass.ofStatus n (overflowText lower) with
  | .auth => .auth
  | .quota => .quota
  | .timeout => .timeout
  | .rateLimit => .rateLimit
  | .overloaded => .overloaded
  | .overflow => .overflow
  | .invalid => .invalid

theorem classOfStatus_auth (l : String) : classOfStatus 401 l = .auth ∧ classOfStatus 403 l = .auth := by simp [classOfStatus, VbmLlm.ErrorClass.ofStatus]
theorem classOfStatus_quota (l : String) : classOfStatus 402 l = .quota := by simp [classOfStatus, VbmLlm.ErrorClass.ofStatus]
theorem classOfStatus_timeout (l : String) : classOfStatus 408 l = .timeout := by simp [classOfStatus, VbmLlm.ErrorClass.ofStatus]
theorem classOfStatus_rateLimit (l : String) : classOfStatus 429 l = .rateLimit := by simp [classOfStatus, VbmLlm.ErrorClass.ofStatus]
theorem classOfStatus_invalid_tls (l : String) : classOfStatus 525 l = .invalid ∧ classOfStatus 526 l = .invalid := by simp [classOfStatus, VbmLlm.ErrorClass.ofStatus]

theorem classOfStatus_server (n : Nat) (l : String) (h : 500 ≤ n) (h5 : n ≠ 525) (h6 : n ≠ 526) : classOfStatus n l = .overloaded := by
  have : n ≠ 401 := by omega
  have : n ≠ 403 := by omega
  have : n ≠ 402 := by omega
  have : n ≠ 408 := by omega
  have : n ≠ 429 := by omega
  simp [classOfStatus, VbmLlm.ErrorClass.ofStatus, *]

/-- **A context overflow is a client error whose words say so.** -/
theorem classOfStatus_overflow (n : Nat) (l : String) (h : classOfStatus n l = .overflow) : n < 500 ∧ overflowText l = true := by
  unfold classOfStatus VbmLlm.ErrorClass.ofStatus at h
  by_cases h1 : n = 401 ∨ n = 403
  · simp [h1] at h
  by_cases h2 : n = 402
  · simp [h2] at h
  by_cases h3 : n = 408
  · simp [h3] at h
  by_cases h4 : n = 429
  · simp [h4] at h
  by_cases h5 : n = 525 ∨ n = 526
  · simp [h1, h2, h3, h4, h5] at h
  by_cases h6 : 500 ≤ n
  · simp [h1, h2, h3, h4, h5, h6] at h
  by_cases h7 : overflowText l = true
  · exact ⟨by omega, h7⟩
  · simp [h1, h2, h3, h4, h5, h6, h7] at h

/-- The class of a substrate tag: the four named ones, else `httpNNN` by its status; anything else is a transport failure. -/
def classOfTag (tag lower : String) : ProviderClass :=
  match tag with
  | "timeout" => .timeout
  | "output" => .output
  | "transport" => .transport
  | "interrupted" => .interrupted
  | _ =>
    match (tag.drop 4).toNat? with
    | some n => classOfStatus n lower
    | none => .transport

theorem classOfTag_timeout (l : String) : classOfTag "timeout" l = .timeout := rfl
theorem classOfTag_output (l : String) : classOfTag "output" l = .output := rfl
theorem classOfTag_transport (l : String) : classOfTag "transport" l = .transport := rfl
theorem classOfTag_interrupted (l : String) : classOfTag "interrupted" l = .interrupted := rfl

/-- Any other tag is read by the status after its four-letter prefix. -/
theorem classOfTag_http (tag l : String) (n : Nat) (h1 : tag ≠ "timeout") (h2 : tag ≠ "output") (h3 : tag ≠ "transport") (h4 : tag ≠ "interrupted")
    (h : (tag.drop 4).toNat? = some n) : classOfTag tag l = classOfStatus n l := by
  unfold classOfTag
  split <;> first | (simp_all; done) | (simp [h])

theorem classOfTag_unknown (tag l : String) (h1 : tag ≠ "timeout") (h2 : tag ≠ "output") (h3 : tag ≠ "transport") (h4 : tag ≠ "interrupted")
    (h : (tag.drop 4).toNat? = none) : classOfTag tag l = .transport := by
  unfold classOfTag
  split <;> first | (simp_all; done) | (simp [h])

/-! ### The text -/

/-- The substrate's error text as a classified failure and its message. -/
def classify (e : String) : ProviderFailure × String :=
  match e.splitOn ":" with
  | "lung" :: tag :: ra :: rest =>
    let msg := ":".intercalate rest
    (⟨classOfTag tag msg.toLower, retryOf ra⟩, msg)
  | _ => (⟨.transport, none⟩, e)

theorem classify_lung (e tag ra : String) (rest : List String) (h : e.splitOn ":" = "lung" :: tag :: ra :: rest) :
    classify e = (⟨classOfTag tag (":".intercalate rest).toLower, retryOf ra⟩, ":".intercalate rest) := by
  simp [classify, h]

/-- **A text that is not the substrate's is a transport failure, whole.** -/
theorem classify_other (e : String) (h : ∀ tag ra rest, e.splitOn ":" ≠ "lung" :: tag :: ra :: rest) :
    classify e = (⟨.transport, none⟩, e) := by
  unfold classify
  split
  · rename_i tag ra rest hs; exact absurd hs (h tag ra rest)
  · rfl

/-! ### What lung raises itself, and when a bearer is refreshed -/

/-- The text of a call the machine-wide breaker refused (a quota failure: never retried). -/
def breakerRefusal (why : String) : String := s!"lung:http402:-1:{why}"

/-- The text of a Copilot exchange that failed (an `auth` failure: it names the fix). -/
def exchangeRefusal (why : String) : String := s!"lung:http401:-1:{why}"

/-- A stale bearer is refused as 401, or as a malformed Authorization header: refresh once. -/
def refreshes (f : ProviderFailure) (msg : String) : Bool :=
  f.cls == .auth || (f.cls == .invalid && msg.contains "uthorization")

theorem refreshes_auth (f : ProviderFailure) (m : String) (h : f.cls = .auth) : refreshes f m = true := by simp [refreshes, h]

theorem refreshes_only (f : ProviderFailure) (m : String) (h : refreshes f m = true) : f.cls = .auth ∨ f.cls = .invalid := by
  unfold refreshes at h
  cases hc : f.cls <;> simp_all

theorem refreshes_not_quota (f : ProviderFailure) (m : String) (h : f.cls = .quota) : refreshes f m = false := by simp [refreshes, h]

/-! ### Recorded substrate error witnesses -/

/-- The 24 recorded `lung:<tag>:<retry_ms>:<message>` substrate errors classify to their expected
`ProviderClass` and retry-after delay. -/
example :
    [ ("lung:http429:5000:Rate limit exceeded", .rateLimit, some 5000),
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
      ("lung:weird:-1:something", .transport, none)
    ].all (fun (e, cls, ra) =>
      let f := (classify e).1
      f.cls == cls && f.retryAfterMs == ra) = true := by native_decide

end LungSpec.WireError
