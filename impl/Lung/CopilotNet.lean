import Lung.Copilot
import LungSpec.DeviceFlow
import LungSpec.CopilotNetRead
import LungSpec.CopilotNetFlow
import LeanJson.Parse
/-! The Copilot network exchanges (decision 0007): the token exchange against GitHub and the device-code login. These need the real
service and cannot run offline: they are the trust-boundary part of the credential port that no automated suite can cover, kept as
small as possible (the parsing, the store and the cache are in `Lung.Copilot` with a suite; what the exchanges decide is `LungSpec.CopilotNetRead`).
A token is never printed or logged. -/
open Lean

namespace Lung.CopilotNet
open Lung.Copilot LungSpec.CopilotNetRead LungSpec.CopilotNetFlow

/-- Exchange the GitHub token for a Copilot token. An auth failure names the fix and never the token. -/
def mint (refresh : String) : IO (String × Nat) := do
  let body ← try
      Lung.httpRequest "GET" tokenUrl refresh editorHeaders "" ""
    catch e =>
      let (f, _) := Lung.classifyError (toString e)
      throw (IO.userError (mintFailure f.cls))
  IO.ofExcept (parseMint body)

/-- A reply read by the pinned parser (decision 0015: `LeanJson.parseFast`, proved equal to the RFC 8259 reference): its value, or the spec's "not JSON". -/
def parsed (text : String) : Except String LeanJson.Value := parsedOf (LeanJson.parseFast text.toUTF8)

/-- Device-code login (works over SSH: the code and URL go to stderr). -/
def login (profile : String) : IO Unit := do
  let dev ← Lung.httpRequest "POST" deviceCodeUrl "" jsonHeaders formType deviceCodeBody
  let g ← IO.ofExcept ((parsed dev).bind LungSpec.DeviceFlow.grant)   -- what a reply grants, and the refusal of a URL that is not https, are the spec's (`LungSpec.DeviceFlow`)
  let mut interval := g.interval
  IO.eprintln (promptLine g.uri g.userCode)
  let t0 ← IO.monoMsNow
  repeat
    let some ms := nap t0 (← IO.monoMsNow) g.expiresIn interval | break   -- the spec says how long to sleep, or that the grant has run out
    IO.sleep ms
    let r ← Lung.httpRequest "POST" accessTokenUrl "" jsonHeaders formType (pollBody g.deviceCode)
    let st ← IO.ofExcept ((parsed r).bind (LungSpec.DeviceFlow.step · interval))
    interval := intervalOf interval st
    if let some tok := tokenOf st then
      save profile { refresh := tok, access := "", expires := 0 }
      IO.eprintln loggedInMessage
      return
  throw (IO.userError expiredMessage)

end Lung.CopilotNet
