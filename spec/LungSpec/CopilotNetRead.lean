import LungSpec.Actor
import LungSpec.CopilotLogin
import LungSpec.DeviceFlow
/-! # What the Copilot network exchanges decide, as functions (decision 0043)

`Lung.CopilotNet` (the token exchange against GitHub and the device-code login) is an interpreter: it sends requests, sleeps, stores a token. What it DECIDED is here, as total functions of typed data:

* **The refusal of a failed exchange** (`mintFailure`): the message names the failure class and never the token; only an `auth` or `invalid` failure adds the way out (`mintFailure_relogin`, `mintFailure_plain`).
* **The form a request carries** (`form`, `deviceCodeBody`, `pollBody`): `key=value` pairs joined by `&`, in the order given (`form_nil`, `form_single`); the poll names the device code and the device-code grant type (`pollBody_names_device_code`).
* **The reply read as JSON** (`parsedOf`): a reply that does not parse is the spec's "not JSON" (`parsedOf_error`), a parsed value is kept (`parsedOf_ok`).
* **The flow's clock** (`withinLife`, `sleepMs`, `lifeMs`): the flow runs while less than the grant's lifetime has passed (`withinLife_start`, `withinLife_expired`); a sleep is the interval in milliseconds.
* **What one poll leaves** (`tokenOf`, `intervalOf`): a token ends the flow, a wait carries the next interval (`tokenOf_inl`, `tokenOf_inr`, `intervalOf_inl`, `intervalOf_inr`).

Not proved: that the interpreter sends these requests and sleeps this long (it needs the real service). The wording and the bodies are the old interpreter text, moved. -/
namespace LungSpec.CopilotNetRead
open LungSpec LungSpec.CopilotLogin

/-! ## The token exchange -/

def tokenUrl : String := "https://api.github.com/copilot_internal/v2/token"

/-- Does a failure of this class mean the stored login must be redone? -/
def needsRelogin (c : ProviderClass) : Bool := c == .auth || c == .invalid

/-- The refusal of a failed exchange: the class, and the fix when logging in again is it. Never a token. -/
def mintFailure (c : ProviderClass) : String :=
  s!"copilot token exchange failed ({repr c})" ++ (if needsRelogin c then "; log in again: lung-agent auth login" else "")

theorem mintFailure_relogin (c : ProviderClass) (h : needsRelogin c = true) :
    mintFailure c = s!"copilot token exchange failed ({repr c})" ++ "; log in again: lung-agent auth login" := by
  simp [mintFailure, h]

theorem mintFailure_plain (c : ProviderClass) (h : needsRelogin c = false) : mintFailure c = s!"copilot token exchange failed ({repr c})" := by
  simp [mintFailure, h]

example : needsRelogin .auth = true ∧ needsRelogin .invalid = true ∧ needsRelogin .timeout = false := by decide

/-! ## The device-code login -/

def deviceCodeUrl : String := "https://github.com/login/device/code"
def accessTokenUrl : String := "https://github.com/login/oauth/access_token"
def agentHeader : String := "User-Agent: GitHubCopilotChat/0.35.0"
def jsonHeaders : String := agentHeader ++ "\nAccept: application/json"
def formType : String := "application/x-www-form-urlencoded"
def deviceGrantType : String := "urn:ietf:params:oauth:grant-type:device_code"

/-- A form body: `key=value` pairs joined by `&`. -/
def form (kv : List (String × String)) : String := "&".intercalate (kv.map fun (k, v) => k ++ "=" ++ v)

theorem form_nil : form [] = "" := by simp [form]
theorem form_single (k v : String) : form [(k, v)] = k ++ "=" ++ v := by simp [form]

example : form [("a", "1"), ("b", "2")] = "a=1&b=2" := by decide +kernel

/-- The body asking for a device code. -/
def deviceCodeBody : String := form [("client_id", clientId), ("scope", "read:user")]

/-- The body of one poll for the access token. -/
def pollBody (deviceCode : String) : String :=
  form [("client_id", clientId), ("device_code", deviceCode), ("grant_type", deviceGrantType)]

theorem pollBody_names_device_code (d : String) : pollBody d = "client_id" ++ ("=" ++ (clientId ++ ("&" ++ ("device_code" ++ ("=" ++ (d ++ ("&" ++ ("grant_type" ++ ("=" ++ deviceGrantType)))))))))  := by
  simp [pollBody, form, String.intercalate_cons_cons, String.intercalate_singleton, String.append_assoc]

/-- A reply read by the pinned parser, whatever its error: its value, or the spec's "not JSON". -/
def parsedOf {ε : Type} (r : Except ε LeanJson.Value) : Except String LeanJson.Value :=
  match r with
  | .ok v => .ok v
  | .error _ => .error DeviceFlow.notJson

theorem parsedOf_error {ε : Type} (e : ε) : parsedOf (.error e) = .error DeviceFlow.notJson := rfl
theorem parsedOf_ok {ε : Type} (v : LeanJson.Value) : parsedOf (ε := ε) (.ok v) = .ok v := rfl

example : parsedOf (ε := String) (.error "x") = .error DeviceFlow.notJson := rfl

/-- What the user is told to do. -/
def promptLine (uri code : String) : String := s!"Open {uri} and enter the code: {code}"

/-- The flow runs while less than the grant's lifetime (seconds) has passed since it began (monotonic milliseconds). -/
def withinLife (t0 now expiresIn : Nat) : Bool := decide (now - t0 < expiresIn * 1000)

theorem withinLife_start (t : Nat) (e : Nat) (h : 0 < e) : withinLife t t e = true := by simp [withinLife]; omega
theorem withinLife_expired (t0 now e : Nat) (h : e * 1000 ≤ now - t0) : withinLife t0 now e = false := by
  have : ¬ now - t0 < e * 1000 := by omega
  simp [withinLife, this]

example : withinLife 100 100 900 = true ∧ withinLife 100 900100 900 = false := by decide

/-- A sleep, in milliseconds, of an interval in seconds. -/
def sleepMs (interval : Nat) : UInt32 := (interval * 1000).toUInt32

example : sleepMs 5 = 5000 := by decide

/-- The token a poll ended the flow with, if it did. -/
def tokenOf : String ⊕ Nat → Option String
  | .inl t => some t
  | .inr _ => none

/-- The interval in force after a poll: the one it asked for, else the one there was. -/
def intervalOf (cur : Nat) : String ⊕ Nat → Nat
  | .inl _ => cur
  | .inr i => i

theorem tokenOf_inl (t : String) : tokenOf (.inl t) = some t := rfl
theorem tokenOf_inr (i : Nat) : tokenOf (.inr i) = none := rfl
theorem intervalOf_inl (cur : Nat) (t : String) : intervalOf cur (.inl t) = cur := rfl
theorem intervalOf_inr (cur i : Nat) : intervalOf cur (.inr i) = i := rfl

example : tokenOf (.inl "t") = some "t" ∧ intervalOf 5 (.inr 10) = 10 := by decide

end LungSpec.CopilotNetRead
