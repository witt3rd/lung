import Lung.Copilot
import LungSpec.DeviceFlow
import LeanJson.Parse
/-! The Copilot network exchanges (decision 0007): the token exchange against GitHub and the device-code login. These need the real
service and cannot run offline: they are the trust-boundary part of the credential port that no automated suite can cover, kept as
small as possible (the parsing, the store and the cache are in `Lung.Copilot` with a suite). A token is never printed or logged. -/
open Lean

namespace Lung.CopilotNet
open Lung.Copilot

/-- Exchange the GitHub token for a Copilot token. An auth failure names the fix and never the token. -/
def mint (refresh : String) : IO (String × Nat) := do
  let body ← try
      Lung.httpRequest "GET" "https://api.github.com/copilot_internal/v2/token" refresh
        editorHeaders "" ""
    catch e =>
      let (f, _) := Lung.classifyError (toString e)
      throw (IO.userError (s!"copilot token exchange failed ({repr f.cls})" ++
        (if f.cls == .auth || f.cls == .invalid then "; log in again: lung-agent auth login" else "")))
  IO.ofExcept (parseMint body)

/-- A reply read by the pinned parser (decision 0015: `LeanJson.parseFast`, proved equal to the RFC 8259 reference): its value, or the spec's "not JSON". -/
def parsed (text : String) : Except String LeanJson.Value :=
  match LeanJson.parseFast text.toUTF8 with
  | .ok v => .ok v
  | .error _ => .error LungSpec.DeviceFlow.notJson

/-- Device-code login (works over SSH: the code and URL go to stderr). -/
def login (profile : String) : IO Unit := do
  let hdr := "User-Agent: GitHubCopilotChat/0.35.0"
  let form (kv : List (String × String)) : String :=
    "&".intercalate (kv.map fun (k, v) => k ++ "=" ++ v)
  let dev ← Lung.httpRequest "POST" "https://github.com/login/device/code" "" (hdr ++ "\nAccept: application/json")
    "application/x-www-form-urlencoded" (form [("client_id", clientId), ("scope", "read:user")])
  let g ← IO.ofExcept ((parsed dev).bind LungSpec.DeviceFlow.grant)   -- what a reply grants, and the refusal of a URL that is not https, are the spec's (`LungSpec.DeviceFlow`)
  let deviceCode := g.deviceCode
  let mut interval := g.interval
  IO.eprintln s!"Open {g.uri} and enter the code: {g.userCode}"
  let t0 ← IO.monoMsNow
  while (← IO.monoMsNow) - t0 < g.expiresIn * 1000 do
    IO.sleep (interval * 1000).toUInt32
    let r ← Lung.httpRequest "POST" "https://github.com/login/oauth/access_token" ""
      (hdr ++ "\nAccept: application/json") "application/x-www-form-urlencoded"
      (form [("client_id", clientId), ("device_code", deviceCode),
             ("grant_type", "urn:ietf:params:oauth:grant-type:device_code")])
    match ← IO.ofExcept ((parsed r).bind (LungSpec.DeviceFlow.step · interval)) with
    | .inl tok =>
      save profile { refresh := tok, access := "", expires := 0 }
      IO.eprintln "Logged in."
      return
    | .inr i => interval := i
  throw (IO.userError "device code expired; try again")

end Lung.CopilotNet
