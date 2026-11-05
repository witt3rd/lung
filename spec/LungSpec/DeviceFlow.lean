import LungSpec.WireUsage
/-! # The GitHub device-flow replies, read from a parsed JSON value (lane E2: the second decoder on the pinned verified parser)

`Lung.CopilotNet.login` asks GitHub for a device code, shows the user a code and a URL, then polls for the access token. It read both replies with `Lean.Json` and chose what to do with
string-keyed lookups and a match on the error text. Here the reading and the choosing are functions of a `LeanJson.Value` (the pinned library `vbm-json`, decision 0015; the parse is
`LeanJson.parseFast`), so the handler is left with the I/O: the two requests, the sleep, the store.

* **A grant needs three strings** (`grant_missing_device_code`, `grant_missing_user_code`, `grant_missing_uri`), and **its URL must be https** (`grant_untrusted_uri`): a user is never told to open
  anything else. The interval defaults to 5 seconds and the lifetime to 900 when absent or not a natural (`grant_defaults`).
* **A poll answers one of four things** (`step_token`, `step_pending`, `step_slow_down`, `step_refused`, `step_bad`): a token ends the flow; `authorization_pending` waits the same interval;
  `slow_down` adds 5 seconds; any other `error` ends the flow naming it; a reply with neither is a bad reply. An access token beats an error in the same reply (`step_token_first`).

What is **not** proved: that the handler sends these two requests and sleeps the interval it is given; `impl/Lung/DeviceFlowCheck.lean` pins the functions against the `Lean.Json` code they replaced
(error wording aside: a reply with a missing field now says "bad response" where `Lean.Json` named the property). -/
namespace LungSpec.DeviceFlow
open LeanJson LungSpec.WireUsage

/-- What a device-code reply grants: the code the program polls with, the code and URL the user is shown, the polling interval and the lifetime (seconds). -/
structure Grant where
  deviceCode : String
  userCode : String
  uri : String
  interval : Nat
  expiresIn : Nat

def badReply : String := "device flow: bad response"
def notJson : String := "device flow: the reply is not JSON"
def untrustedUri : String := "untrusted verification_uri"

/-- A string value, else none. -/
def str? (v : Value) : Option String :=
  match v with
  | .str s => some s
  | _ => none

/-- The reply to the device-code request. -/
def grant (v : Value) : Except String Grant :=
  match str? (get v "device_code"), str? (get v "user_code"), str? (get v "verification_uri") with
  | some d, some u, some r =>
    if r.startsWith "https://" then
      .ok { deviceCode := d, userCode := u, uri := r, interval := natD (get v "interval") 5, expiresIn := natD (get v "expires_in") 900 }
    else .error untrustedUri
  | _, _, _ => .error badReply

/-- The reply to one poll of the token endpoint, with the interval in force: the token (done), or the interval to wait next, or the reason the flow ends. -/
def step (v : Value) (interval : Nat) : Except String (String ⊕ Nat) :=
  match str? (get v "access_token") with
  | some t => .ok (.inl t)
  | none =>
    match str? (get v "error") with
    | some "authorization_pending" => .ok (.inr interval)
    | some "slow_down" => .ok (.inr (interval + 5))
    | some e => .error s!"device flow failed: {e}"
    | none => .error badReply

theorem grant_missing_device_code {v : Value} (h : str? (get v "device_code") = none) : grant v = .error badReply := by simp [grant, h]
theorem grant_missing_user_code {v : Value} (h : str? (get v "user_code") = none) : grant v = .error badReply := by
  simp [grant, h]
theorem grant_missing_uri {v : Value} (h : str? (get v "verification_uri") = none) : grant v = .error badReply := by
  simp [grant, h]

theorem grant_untrusted_uri {v : Value} {d u r : String} (hd : str? (get v "device_code") = some d) (hu : str? (get v "user_code") = some u)
    (hr : str? (get v "verification_uri") = some r) (h : r.startsWith "https://" = false) : grant v = .error untrustedUri := by
  simp [grant, hd, hu, hr, h]

theorem grant_defaults {v : Value} {d u r : String} (hd : str? (get v "device_code") = some d) (hu : str? (get v "user_code") = some u)
    (hr : str? (get v "verification_uri") = some r) (h : r.startsWith "https://" = true)
    (hi : nat? (get v "interval") = none) (he : nat? (get v "expires_in") = none) :
    grant v = .ok { deviceCode := d, userCode := u, uri := r, interval := 5, expiresIn := 900 } := by
  simp [grant, hd, hu, hr, h, natD_eq, hi, he]

theorem step_token {v : Value} {t : String} (h : str? (get v "access_token") = some t) (i : Nat) : step v i = .ok (.inl t) := by simp [step, h]
theorem step_token_first {v : Value} {t e : String} (h : str? (get v "access_token") = some t) (_ : str? (get v "error") = some e) (i : Nat) : step v i = .ok (.inl t) := step_token h i
theorem step_pending {v : Value} (h : str? (get v "access_token") = none) (he : str? (get v "error") = some "authorization_pending") (i : Nat) : step v i = .ok (.inr i) := by
  simp [step, h, he]
theorem step_slow_down {v : Value} (h : str? (get v "access_token") = none) (he : str? (get v "error") = some "slow_down") (i : Nat) : step v i = .ok (.inr (i + 5)) := by
  simp [step, h, he]
theorem step_refused {v : Value} {e : String} (h : str? (get v "access_token") = none) (he : str? (get v "error") = some e)
    (h1 : e ≠ "authorization_pending") (h2 : e ≠ "slow_down") (i : Nat) : step v i = .error s!"device flow failed: {e}" := by
  simp only [step, h, he]
theorem step_bad {v : Value} (h : str? (get v "access_token") = none) (he : str? (get v "error") = none) (i : Nat) : step v i = .error badReply := by simp [step, h, he]

end LungSpec.DeviceFlow
