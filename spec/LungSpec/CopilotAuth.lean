import LeanJson.Parse
import LungSpec.CopilotNetFlow
import LungSpec.WireError
/-! # CopilotNet OAuth JSON parsing and polling decisions

Pure specification of the JSON decoding, error classification, and polling-step
decisions previously inlined in `Lung.CopilotNet`:

* **`parseReply` / `decodeGrant` / `decodePoll`**: parses raw HTTP reply text with
  `LeanJson.parseFast` via `CopilotNetRead.parsedOf` and decodes the device-code grant
  (`DeviceFlow.grant`) or poll step (`DeviceFlow.step`), returning `String ⊕ Nat`
  (token or next interval).
* **`nextSleep`**: wraps `CopilotNetFlow.nap` to return `Except String UInt32`,
  using `CopilotNetFlow.expiredMessage` when the grant's lifetime has elapsed.
* **`mintError`**: maps a substrate HTTP error string through `WireError.classify` and
  `CopilotNetRead.mintFailure`.

incubating: none (specific to lung's Copilot OAuth exchange). -/
namespace LungSpec.CopilotAuth
open LungSpec LungSpec.CopilotLogin LungSpec.CopilotNetRead LungSpec.CopilotNetFlow LungSpec.DeviceFlow

/-- Parse raw JSON text from an OAuth endpoint using `LeanJson.parseFast`, mapping any parse error to `DeviceFlow.notJson`. -/
def parseReply (text : String) : Except String LeanJson.Value :=
  parsedOf (LeanJson.parseFast text.toUTF8)

/-- Decode the device-code grant from a raw HTTP response body. -/
def decodeGrant (text : String) : Except String Grant :=
  (parseReply text).bind grant

/-- Decode a poll response body at the current polling `interval` (`Sum.inl token` or `Sum.inr nextInterval`). -/
def decodePoll (text : String) (interval : Nat) : Except String (String ⊕ Nat) :=
  (parseReply text).bind (step · interval)

/-- Compute the sleep duration (ms) for the next poll, or fail with `expiredMessage` when the grant has expired. -/
def nextSleep (t0 now expiresIn interval : Nat) : Except String UInt32 :=
  match nap t0 now expiresIn interval with
  | some ms => .ok ms
  | none => .error expiredMessage

/-- Format the refusal message for a failed Copilot token exchange from the raw error string. -/
def mintError (err : String) : String :=
  mintFailure (WireError.classify err).1.cls

/-! ### Theorems and witnesses -/

theorem parseReply_error {text : String} {e : LeanJson.Error}
    (h : LeanJson.parseFast text.toUTF8 = .error e) :
    parseReply text = .error notJson := by
  unfold parseReply
  change parsedOf (LeanJson.parseFast text.toUTF8) = .error notJson
  rw [h, parsedOf_error]

theorem parseReply_ok {text : String} {v : LeanJson.Value}
    (h : LeanJson.parseFast text.toUTF8 = .ok v) :
    parseReply text = .ok v := by
  unfold parseReply
  change parsedOf (LeanJson.parseFast text.toUTF8) = .ok v
  rw [h, parsedOf_ok]

theorem decodeGrant_bad_json {text : String} {e : LeanJson.Error}
    (h : LeanJson.parseFast text.toUTF8 = .error e) :
    decodeGrant text = .error notJson := by
  simp [decodeGrant, parseReply_error h, Except.bind]

theorem decodePoll_bad_json {text : String} {e : LeanJson.Error}
    (h : LeanJson.parseFast text.toUTF8 = .error e) (interval : Nat) :
    decodePoll text interval = .error notJson := by
  simp [decodePoll, parseReply_error h, Except.bind]

theorem decodePoll_token {text : String} {v : LeanJson.Value} {tok : String}
    (hp : parseReply text = .ok v) (hs : VbmLlm.str? (VbmLlm.get v "access_token") = some tok) (interval : Nat) :
    decodePoll text interval = .ok (.inl tok) := by
  simp [decodePoll, hp, step_token hs, Except.bind]

theorem decodePoll_wait {text : String} {v : LeanJson.Value} {next : Nat} {interval : Nat}
    (hp : parseReply text = .ok v) (hs : step v interval = .ok (.inr next)) :
    decodePoll text interval = .ok (.inr next) := by
  simp [decodePoll, hp, hs, Except.bind]

theorem nextSleep_alive {t0 now e i : Nat} (h : withinLife t0 now e = true) :
    nextSleep t0 now e i = .ok (sleepMs i) := by
  simp [nextSleep, nap_alive h]

theorem nextSleep_expired {t0 now e i : Nat} (h : withinLife t0 now e = false) :
    nextSleep t0 now e i = .error expiredMessage := by
  simp [nextSleep, nap_expired h]

theorem mintError_relogin {err : String} (h : needsRelogin (WireError.classify err).1.cls = true) :
    mintError err = s!"copilot token exchange failed ({repr (WireError.classify err).1.cls})" ++ "; log in again: lung-agent auth login" := by
  simp [mintError, mintFailure_relogin _ h]

theorem mintError_plain {err : String} (h : needsRelogin (WireError.classify err).1.cls = false) :
    mintError err = s!"copilot token exchange failed ({repr (WireError.classify err).1.cls})" := by
  simp [mintError, mintFailure_plain _ h]

/-! ### Non-vacuity witnesses -/

example : (parseReply "not json").toOption.isNone = true := by native_decide
example : (match decodeGrant r#"{"device_code":"dc","user_code":"UC","verification_uri":"https://github.com/login/device"}"# with
    | .ok g => (g.deviceCode, g.userCode, g.uri, g.interval, g.expiresIn) == ("dc", "UC", "https://github.com/login/device", 5, 900)
    | .error _ => false) = true := by
  native_decide
example : (match decodePoll r#"{"error":"slow_down"}"# 5 with | .ok (.inr 10) => true | _ => false) = true := by native_decide
example : (match decodePoll r#"{"access_token":"tok"}"# 5 with | .ok (.inl "tok") => true | _ => false) = true := by native_decide
example : (match nextSleep 100 100 900 5 with | .ok 5000 => true | _ => false) = true := by decide
example : (match nextSleep 100 900100 900 5 with | .error _ => true | _ => false) = true := by decide
example : mintError (WireError.exchangeRefusal "bad") = mintFailure .auth := by native_decide
example : mintError "connection refused" = mintFailure .transport := by native_decide

end LungSpec.CopilotAuth
