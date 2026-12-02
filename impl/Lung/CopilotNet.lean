import Lung.Copilot
import LungSpec.CopilotAuth
/-! The Copilot network exchanges (decision 0007): the token exchange against GitHub and the device-code login. These need the real
service and cannot run offline: they are the trust-boundary part of the credential port that no automated suite can cover, kept as
small as possible (the parsing, the store and the cache are in `Lung.Copilot` with a suite; the OAuth JSON/polling decisions are
in `LungSpec.CopilotAuth`).
A token is never printed or logged. -/
namespace Lung.CopilotNet
open Lung.Copilot LungSpec.CopilotNetRead LungSpec.CopilotNetFlow LungSpec.CopilotAuth

/-- Exchange the GitHub token for a Copilot token. An auth failure names the fix and never the token. -/
def mint (refresh : String) : IO (String × Nat) := do
  let body ← try
      Lung.httpRequest "GET" tokenUrl refresh editorHeaders "" ""
    catch e =>
      throw (IO.userError (mintError (toString e)))
  IO.ofExcept (parseMint body)

/-- A reply read by the pinned parser (decision 0015: `LeanJson.parseFast`, proved equal to the RFC 8259 reference): its value, or the spec's "not JSON". -/
def parsed (text : String) : Except String LeanJson.Value := parseReply text

private partial def pollLoop (profile : String) (t0 : Nat) (g : LungSpec.DeviceFlow.Grant) (interval : Nat) : IO Unit := do
  let ms ← IO.ofExcept (nextSleep t0 (← IO.monoMsNow) g.expiresIn interval)
  IO.sleep ms
  let r ← Lung.httpRequest "POST" accessTokenUrl "" jsonHeaders formType (pollBody g.deviceCode)
  match ← IO.ofExcept (decodePoll r interval) with
  | .inr next => pollLoop profile t0 g next
  | .inl tok =>
    save profile (LungSpec.CopilotLogin.Login.fresh tok)
    IO.eprintln loggedInMessage

/-- Device-code login (works over SSH: the code and URL go to stderr). -/
def login (profile : String) : IO Unit := do
  let dev ← Lung.httpRequest "POST" deviceCodeUrl "" jsonHeaders formType deviceCodeBody
  let g ← IO.ofExcept (decodeGrant dev)
  IO.eprintln (promptLine g.uri g.userCode)
  pollLoop profile (← IO.monoMsNow) g g.interval

end Lung.CopilotNet
