import Lung.Clock
import Lung.Http
import LungSpec.CopilotLogin
import LungSpec.Policy
/-! GitHub Copilot as an OAuth credential source (the same approach as rung and pi).

A login is a long-lived GitHub token (from a device-code login, or imported from pi). It is exchanged on
demand for a short-lived Copilot bearer (renewed five minutes before expiry) that also names the API host.
Everything past this seam is unchanged: the agent loop sees "an OpenAI-compatible route plus a bearer".
Unverified: part of the trust boundary (docs/trust-boundary.md). A token is never printed or logged. -/
namespace Lung.Copilot

/-- The public editor-client app id (rung, pi use the same): `LungSpec.CopilotLogin.clientId`. -/
def clientId : String := LungSpec.CopilotLogin.clientId

/-- Editor identity the service expects. Versions go stale. -/
def editorHeaders : String := LungSpec.CopilotLogin.editorHeaders

/-- A login (`LungSpec.CopilotLogin.Login`): the GitHub token, the latest minted Copilot token and when to replace it. Its text shows no token. -/
abbrev Login := LungSpec.CopilotLogin.Login

/-- The file of a profile's login (`LungSpec.CopilotLogin.loginFile`): in `dir` when one is given (a test's), else in the store directory `LUNG_OAUTH_DIR` names, else `<lung home>/oauth`.
A login is the operator's on this host, so it does not follow a run's `LUNG_HOME`. -/
def storePath (profile : String) (dir : Option String := none) : IO System.FilePath := do
  IO.ofExcept (LungSpec.CopilotLogin.loginFile dir (← IO.getEnv "LUNG_OAUTH_DIR") (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME") profile)

/-- A profile name is a path component (`LungSpec.CopilotLogin.validProfile`). -/
def validProfile (p : String) : Bool := LungSpec.CopilotLogin.validProfile p

/-- Unix time in ms. -/
def nowMs : IO Nat := do
  pure (← Lung.Clock.nowMs)

/-- Owner-only rights (0700 for a directory, 0600 for a file). -/
def ownerOnly (dir : Bool) : IO.FileRight :=
  { user := { read := true, write := true, execution := dir } }

def save (profile : String) (l : Login) (dir : Option String := none) : IO Unit := do
  let path ← storePath profile dir
  let dir := path.parent.getD "."
  IO.FS.createDirAll dir
  IO.setAccessRights dir (ownerOnly true)
  -- many agents of one host share this file and each refreshes the bearer into it: the temporary file is this writer's own
  -- (`tmpFile`: beside the file, named by pid and clock), owner-only before the secret is written, renamed over the old one (one atomic step): a reader sees the old file or the new, never a torn one
  let tmp := LungSpec.CopilotLogin.tmpFile path.toString (← IO.Process.getPID).toNat (← IO.monoNanosNow)
  IO.FS.writeFile tmp ""                       -- create, restrict, only then write the secret
  IO.setAccessRights tmp (ownerOnly false)
  IO.FS.writeFile tmp (LungSpec.CopilotLogin.Login.toJson l).compress
  IO.FS.rename tmp path          -- replaced whole

def load (profile : String) (dir : Option String := none) : IO (Option Login) := do
  let path ← storePath profile dir
  if !(← path.pathExists) then return none
  match LungSpec.CopilotLogin.readLogin (← IO.FS.readFile path) with
  | some l => pure (some l)
  | none => throw (IO.userError LungSpec.CopilotLogin.unreadableMsg)

/-- `https://api.<tier>.githubcopilot.com` from the token's `proxy-ep`. -/
def baseOfToken (tok : String) : Option String := LungSpec.CopilotLogin.baseOfToken tok

def defaultBase : String := LungSpec.CopilotLogin.defaultBase

/-- Read the token endpoint's answer: the Copilot token and when to replace it (five minutes before it expires). -/
def parseMint (body : String) : Except String (String × Nat) := LungSpec.CopilotLogin.parseMint body

/-- The bearer and API base for a request: the stored one if it has more than five minutes left, else a
freshly minted one (written back). `force` mints regardless (after a 401). -/
def bearer (profile : String) (force : Bool := false) (mint : String → IO (String × Nat)) (dir : Option String := none) :
    IO (String × String) := do
  let some l ← load profile dir | throw (IO.userError s!"no copilot login for profile '{profile}'; run: lung-agent auth login")
  match LungSpec.CopilotLogin.storedBearer force l (← nowMs) with
  | some tok => return (tok, LungSpec.CopilotLogin.baseFor tok)
  | none => pure ()
  let (tok, exp) ← mint l.refresh
  save profile (LungSpec.CopilotLogin.Login.renew l tok exp) dir
  pure (tok, LungSpec.CopilotLogin.baseFor tok)

/-- Per-request headers: the editor identity plus who initiated the turn and the intent. -/
def requestHeaders (agentInitiated : Bool) : String := LungSpec.CopilotLogin.requestHeaders agentInitiated

/-- Import the GitHub token from pi's store (`~/.pi/agent/auth.json`), read-only. -/
def importFromPi (profile : String) (path : String) (dir : Option String := none) : IO Unit := do
  match LungSpec.CopilotLogin.piRefresh (← IO.FS.readFile path) with
  | .ok refresh => save profile (LungSpec.CopilotLogin.Login.fresh refresh) dir
  | .error e => throw (IO.userError e)

end Lung.Copilot
