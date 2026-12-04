import Lung.Clock
import Lung.Http
import LungSpec.CopilotRead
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
def storePath (profile : String) (dir : Option String := none) : IO System.FilePath :=
  LungSpec.CopilotRead.storePathM (fun k => IO.getEnv k) (fun msg => throw (IO.userError msg)) profile dir

/-- A profile name is a path component (`LungSpec.CopilotLogin.validProfile`). -/
def validProfile (p : String) : Bool := LungSpec.CopilotLogin.validProfile p

/-- Unix time in ms. -/
def nowMs : IO Nat := Lung.Clock.nowMs

/-- Owner-only rights (0700 for a directory, 0600 for a file). -/
def ownerOnly (dir : Bool) : IO.FileRight :=
  { user := { read := true, write := true, execution := dir } }

def save (profile : String) (l : Login) (dir : Option String := none) : IO Unit :=
  LungSpec.CopilotRead.saveM
    (fun p d => storePath p d)
    IO.FS.createDirAll
    (fun p isDir => IO.setAccessRights p (ownerOnly isDir))
    (do pure (← IO.Process.getPID).toNat)
    IO.monoNanosNow
    IO.FS.writeFile
    IO.FS.rename
    profile l dir

def load (profile : String) (dir : Option String := none) : IO (Option Login) :=
  LungSpec.CopilotRead.loadM
    (fun p d => storePath p d)
    (fun p => p.pathExists)
    IO.FS.readFile
    (fun msg => throw (IO.userError msg))
    profile dir

/-- `https://api.<tier>.githubcopilot.com` from the token's `proxy-ep`. -/
def baseOfToken (tok : String) : Option String := LungSpec.CopilotLogin.baseOfToken tok

def defaultBase : String := LungSpec.CopilotLogin.defaultBase

/-- Read the token endpoint's answer: the Copilot token and when to replace it (five minutes before it expires). -/
def parseMint (body : String) : Except String (String × Nat) := LungSpec.CopilotLogin.parseMint body

/-- The bearer and API base for a request: the stored one if it has more than five minutes left, else a
freshly minted one (written back). `force` mints regardless (after a 401). -/
def bearer (profile : String) (force : Bool := false) (mint : String → IO (String × Nat)) (dir : Option String := none) :
    IO (String × String) :=
  LungSpec.CopilotRead.bearerM
    (fun p d => load p d)
    (fun p l d => save p l d)
    nowMs
    (fun msg => throw (IO.userError msg))
    profile force mint dir

/-- Per-request headers: the editor identity plus who initiated the turn and the intent. -/
def requestHeaders (agentInitiated : Bool) : String := LungSpec.CopilotLogin.requestHeaders agentInitiated

/-- Import the GitHub token from pi's store (`~/.pi/agent/auth.json`), read-only. -/
def importFromPi (profile : String) (path : String) (dir : Option String := none) : IO Unit :=
  LungSpec.CopilotRead.importFromPiM
    IO.FS.readFile
    (fun p l d => save p l d)
    (fun msg => throw (IO.userError msg))
    profile path dir

end Lung.Copilot
