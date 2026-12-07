import Lung.Clock
import Lung.Http
import LungSpec.CopilotRead
/-! GitHub Copilot as an OAuth credential source (the same approach as rung and pi).

A login is a long-lived GitHub token (from a device-code login, or imported from pi). It is exchanged on
demand for a short-lived Copilot bearer (renewed five minutes before expiry) that also names the API host.
Everything past this seam is unchanged: the agent loop sees "an OpenAI-compatible route plus a bearer".
Unverified: part of the trust boundary (docs/trust-boundary.md). A token is never printed or logged. -/
namespace Lung.Copilot

/-- The public editor-client app id (rung, pi use the same): `LungSpec.CopilotLogin.clientId`. -/
abbrev clientId : String := LungSpec.CopilotLogin.clientId

/-- Editor identity the service expects. Versions go stale. -/
abbrev editorHeaders : String := LungSpec.CopilotLogin.editorHeaders

/-- A login (`LungSpec.CopilotLogin.Login`): the GitHub token, the latest minted Copilot token and when to replace it. Its text shows no token. -/
abbrev Login := LungSpec.CopilotLogin.Login

/-- Unix time in ms. -/
abbrev nowMs : IO Nat := Lung.Clock.nowMs

/-- The file of a profile's login (`LungSpec.CopilotLogin.loginFile`): in `dir` when one is given (a test's), else in the store directory `LUNG_OAUTH_DIR` names, else `<lung home>/oauth`.
A login is the operator's on this host, so it does not follow a run's `LUNG_HOME`. -/
abbrev storePath (profile : String) (dir : Option String := none) : IO System.FilePath :=
  LungSpec.CopilotRead.ioStorePath nowMs profile dir

/-- A profile name is a path component (`LungSpec.CopilotLogin.validProfile`). -/
abbrev validProfile := LungSpec.CopilotLogin.validProfile

abbrev save (profile : String) (l : Login) (dir : Option String := none) : IO Unit :=
  LungSpec.CopilotRead.ioSave nowMs profile l dir

abbrev load (profile : String) (dir : Option String := none) : IO (Option Login) :=
  LungSpec.CopilotRead.ioLoad nowMs profile dir

/-- `https://api.<tier>.githubcopilot.com` from the token's `proxy-ep`. -/
abbrev baseOfToken := LungSpec.CopilotLogin.baseOfToken

abbrev defaultBase := LungSpec.CopilotLogin.defaultBase

/-- Read the token endpoint's answer: the Copilot token and when to replace it (five minutes before it expires). -/
abbrev parseMint := LungSpec.CopilotLogin.parseMint

/-- The bearer and API base for a request: the stored one if it has more than five minutes left, else a
freshly minted one (written back). `force` mints regardless (after a 401). -/
abbrev bearer (profile : String) (force : Bool := false) (mint : String → IO (String × Nat)) (dir : Option String := none) :
    IO (String × String) :=
  LungSpec.CopilotRead.ioBearer nowMs profile force mint dir

/-- Per-request headers: the editor identity plus who initiated the turn and the intent. -/
abbrev requestHeaders := LungSpec.CopilotLogin.requestHeaders

/-- Import the GitHub token from pi's store (`~/.pi/agent/auth.json`), read-only. -/
abbrev importFromPi (profile : String) (path : String) (dir : Option String := none) : IO Unit :=
  LungSpec.CopilotRead.ioImportFromPi nowMs profile path dir

end Lung.Copilot
