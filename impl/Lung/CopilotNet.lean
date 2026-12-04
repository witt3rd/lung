import Lung.Copilot
import LungSpec.CopilotAuth
/-! The Copilot network exchanges (decision 0007): the token exchange against GitHub and the device-code login. These need the real
service and cannot run offline: they are the trust-boundary part of the credential port that no automated suite can cover, kept as
small as possible (the parsing, the store and the cache are in `Lung.Copilot` with a suite; the OAuth JSON/polling decisions and
monadic orchestration are in `LungSpec.CopilotAuth` and `LungSpec.CopilotNetFlow`).
A token is never printed or logged. -/
namespace Lung.CopilotNet
open Lung.Copilot LungSpec.CopilotNetFlow LungSpec.CopilotAuth

private def httpGetExcept (url tok hdrs : String) : IO (Except String String) :=
  try
    pure (.ok (← Lung.httpRequest "GET" url tok hdrs "" ""))
  catch e =>
    pure (.error (toString e))

private def httpPostForm (url hdrs ctype body : String) : IO String :=
  Lung.httpRequest "POST" url "" hdrs ctype body

private def failIO {α : Type} (msg : String) : IO α :=
  throw (IO.userError msg)

/-- Exchange the GitHub token for a Copilot token. An auth failure names the fix and never the token. -/
def mint (refresh : String) : IO (String × Nat) :=
  mintM httpGetExcept failIO refresh

/-- A reply read by the pinned parser (decision 0015: `LeanJson.parseFast`, proved equal to the RFC 8259 reference): its value, or the spec's "not JSON". -/
def parsed (text : String) : Except String LeanJson.Value := parseReply text

/-- Device-code login (works over SSH: the code and URL go to stderr). -/
def login (profile : String) : IO Unit :=
  loginM IO.monoMsNow (fun ms => IO.sleep ms) httpPostForm (fun p l => save p l) IO.eprintln failIO profile

end Lung.CopilotNet
