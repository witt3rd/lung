import Lung.Copilot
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

/-- Device-code login (works over SSH: the code and URL go to stderr). -/
def login (profile : String) : IO Unit := do
  let hdr := "User-Agent: GitHubCopilotChat/0.35.0"
  let form (kv : List (String × String)) : String :=
    "&".intercalate (kv.map fun (k, v) => k ++ "=" ++ v)
  let dev ← Lung.httpRequest "POST" "https://github.com/login/device/code" "" (hdr ++ "\nAccept: application/json")
    "application/x-www-form-urlencoded" (form [("client_id", clientId), ("scope", "read:user")])
  let j ← IO.ofExcept (Json.parse dev)
  let deviceCode ← IO.ofExcept ((j.getObjVal? "device_code").bind (·.getStr?))
  let userCode ← IO.ofExcept ((j.getObjVal? "user_code").bind (·.getStr?))
  let uri ← IO.ofExcept ((j.getObjVal? "verification_uri").bind (·.getStr?))
  let mut interval := ((j.getObjVal? "interval").toOption.bind fun v => v.getNat?.toOption).getD 5
  let expiresIn := ((j.getObjVal? "expires_in").toOption.bind fun v => v.getNat?.toOption).getD 900
  unless uri.startsWith "https://" do throw (IO.userError "untrusted verification_uri")
  IO.eprintln s!"Open {uri} and enter the code: {userCode}"
  let t0 ← IO.monoMsNow
  while (← IO.monoMsNow) - t0 < expiresIn * 1000 do
    IO.sleep (interval * 1000).toUInt32
    let r ← Lung.httpRequest "POST" "https://github.com/login/oauth/access_token" ""
      (hdr ++ "\nAccept: application/json") "application/x-www-form-urlencoded"
      (form [("client_id", clientId), ("device_code", deviceCode),
             ("grant_type", "urn:ietf:params:oauth:grant-type:device_code")])
    let rj ← IO.ofExcept (Json.parse r)
    if let .ok tok := (rj.getObjVal? "access_token").bind (·.getStr?) then
      save profile { refresh := tok, access := "", expires := 0 }
      IO.eprintln "Logged in."
      return
    match (rj.getObjVal? "error").bind (·.getStr?) with
    | .ok "authorization_pending" => pure ()
    | .ok "slow_down" => interval := interval + 5
    | .ok e => throw (IO.userError s!"device flow failed: {e}")
    | .error _ => throw (IO.userError "device flow: bad response")
  throw (IO.userError "device code expired; try again")

end Lung.CopilotNet
