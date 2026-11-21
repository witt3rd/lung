import Lung.Clock
import Lung.Http
import LungSpec.CopilotLogin
import LungSpec.Policy
import Lean.Data.Json
/-! GitHub Copilot as an OAuth credential source (the same approach as rung and pi).

A login is a long-lived GitHub token (from a device-code login, or imported from pi). It is exchanged on
demand for a short-lived Copilot bearer (renewed five minutes before expiry) that also names the API host.
Everything past this seam is unchanged: the agent loop sees "an OpenAI-compatible route plus a bearer".
Unverified: part of the trust boundary (docs/trust-boundary.md). A token is never printed or logged. -/
open Lean

namespace Lung.Copilot

/-- The public editor-client app id (rung, pi use the same): `LungSpec.CopilotLogin.clientId`. -/
def clientId : String := LungSpec.CopilotLogin.clientId

/-- Editor identity the service expects. Versions go stale. -/
def editorHeaders : String := LungSpec.CopilotLogin.editorHeaders

/-- A login (`LungSpec.CopilotLogin.Login`): the GitHub token, the latest minted Copilot token and when to replace it. Its text shows no token. -/
abbrev Login := LungSpec.CopilotLogin.Login

/-- The store directory: `dir` when one is given (a test's), else `LUNG_OAUTH_DIR` when set and non-empty, else `<lung home>/oauth`
(`LungSpec.CopilotLogin.storeDir`). A login is the operator's on this host, so it does not follow a run's `LUNG_HOME`. -/
def storeDir (dir : Option String := none) : IO String := do
  match dir with
  | some d => pure d
  | none => pure (LungSpec.CopilotLogin.storeDir (← IO.getEnv "LUNG_OAUTH_DIR") (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME"))

def storePath (profile : String) (dir : Option String := none) : IO System.FilePath := do
  pure (LungSpec.CopilotLogin.storeFileIn (← storeDir dir) profile)

/-- A profile name is a path component (`LungSpec.CopilotLogin.validProfile`). -/
def validProfile (p : String) : Bool := LungSpec.CopilotLogin.validProfile p

/-- Unix time in ms. -/
def nowMs : IO Nat := do
  pure (← Lung.Clock.nowMs)

/-- Owner-only rights (0700 for a directory, 0600 for a file). -/
def ownerOnly (dir : Bool) : IO.FileRight :=
  { user := { read := true, write := true, execution := dir } }

def save (profile : String) (l : Login) (dir : Option String := none) : IO Unit := do
  if let some e := LungSpec.CopilotLogin.profileError profile then throw (IO.userError e)
  let path ← storePath profile dir
  let dir := path.parent.getD "."
  IO.FS.createDirAll dir
  IO.setAccessRights dir (ownerOnly true)
  -- many agents of one host share this file and each refreshes the bearer into it: the temporary file is this writer's own
  -- (`tmpFile`: beside the file, named by pid and clock), owner-only before the secret is written, renamed over the old one (one atomic step): a reader sees the old file or the new, never a torn one
  let tmp := LungSpec.CopilotLogin.tmpFile path.toString (← IO.Process.getPID).toNat (← IO.monoNanosNow)
  try
    IO.FS.writeFile tmp ""                       -- create, restrict, only then write the secret
    IO.setAccessRights tmp (ownerOnly false)
    IO.FS.writeFile tmp (LungSpec.CopilotLogin.Login.toJson l).compress
    IO.FS.rename tmp path          -- replaced whole
  catch e =>
    try IO.FS.removeFile tmp catch _ => pure ()
    throw e

def load (profile : String) (dir : Option String := none) : IO (Option Login) := do
  if let some e := LungSpec.CopilotLogin.profileError profile then throw (IO.userError e)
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

/-! ## The conformance suite (the credential store and the bearer cache; the network exchange is `Lung.CopilotNet`) -/

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[copilot conformance] FAILED: {what}"
    pure c
  let d := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-copilot-{← IO.monoNanosNow}"
  ok := (← chk "profile names are path components only" (validProfile "default" && validProfile "a.b_c-d" && !validProfile "../x" && !validProfile ".hidden" && !validProfile "" && !validProfile "a/b")) && ok
  ok := (← chk "the API host comes from the token's proxy-ep" (baseOfToken "tid=1;proxy-ep=proxy.enterprise.githubcopilot.com;exp=9" == some "https://api.enterprise.githubcopilot.com" && (baseOfToken "no-endpoint").isNone)) && ok
  ok := (← chk "a mint answer is read, expiring five minutes early" (match parseMint "{\"token\":\"T\",\"expires_at\":2000}" with | .ok (t, e) => t == "T" && e == 2000 * 1000 - 300000 | .error _ => false)) && ok
  ok := (← chk "a bad mint answer is refused" ((parseMint "{}").toOption.isNone && (parseMint "nope").toOption.isNone)) && ok
  ok := (← chk "the editor identity and who started the turn are in the request headers" ((requestHeaders true).contains "X-Initiator: agent" && (requestHeaders false).contains "X-Initiator: user" && (requestHeaders true).contains "Editor-Version")) && ok
  ok := (← chk "a login never prints a token" (!(toString ({ refresh := "SECRET", access := "ALSO", expires := 0 } : Login)).contains "SECRET")) && ok
  -- the store: owner-only rights, written whole
  let d := s!"{d}/oauth"
  save "p1" { refresh := "gh-token", access := "", expires := 0 } (some d)
  let path ← storePath "p1" (some d)
  let mode := (← path.metadata).type
  ok := (← chk "a saved login round-trips" ((← load "p1" (some d)).map (·.refresh) == some "gh-token")) && ok
  let st := (← System.FilePath.mk d |>.metadata)
  ok := (← chk "the store is a file in a directory only the owner can use" (mode == .file && st.type == .dir)) && ok
  let perm := (← IO.Process.output { cmd := "stat", args := #["-c", "%a", path.toString] }).stdout.trimAscii.toString
  ok := (← chk "the login file is mode 600" (perm == "600")) && ok
  -- the bearer cache: no exchange while the token is good, one when it is not or when forced
  let calls ← IO.mkRef 0
  let mint (_ : String) : IO (String × Nat) := do
    calls.modify (· + 1)
    pure ("tid=1;proxy-ep=proxy.individual.githubcopilot.com;fresh", (← nowMs) + 3600000)
  save "p2" { refresh := "r", access := "cached-token", expires := (← nowMs) + 3600000 } (some d)
  let (t1, _) ← bearer "p2" false mint (some d)
  ok := (← chk "a good cached token is used without an exchange" (t1 == "cached-token" && (← calls.get) == 0)) && ok
  let (t2, b2) ← bearer "p2" true mint (some d)
  ok := (← chk "force exchanges, and the answer names the API host" ((← calls.get) == 1 && t2.contains "fresh" && b2 == "https://api.individual.githubcopilot.com")) && ok
  save "p3" { refresh := "r", access := "old", expires := 1 } (some d)
  let (t3, _) ← bearer "p3" false mint (some d)
  ok := (← chk "an expired token is exchanged and the new one stored" (t3.contains "fresh" && (← load "p3" (some d)).map (·.access.contains "fresh") == some true)) && ok
  let none_ ← (bearer "nobody" false mint (some d)).toBaseIO
  ok := (← chk "no login names the fix" (match none_ with | .error e => (toString e).contains "auth login" | .ok _ => false)) && ok
  let failing ← (bearer "p3" true (fun _ => throw (IO.userError "copilot token exchange failed (auth); log in again")) (some d)).toBaseIO
  ok := (← chk "an exchange failure reaches the caller" (match failing with | .error e => (toString e).contains "exchange failed" | .ok _ => false)) && ok
  -- importing pi's login (read-only on its file)
  IO.FS.writeFile s!"{d}/pi.json" "{\"github-copilot\":{\"refresh\":\"pi-token\"}}"
  importFromPi "p4" s!"{d}/pi.json" (some d)
  ok := (← chk "pi's GitHub token is imported" ((← load "p4" (some d)).map (·.refresh) == some "pi-token")) && ok
  if ok then IO.println "copilot conformance: the credential store (owner-only, whole writes), the bearer cache (no exchange while good; one on expiry or force), request headers and pi import keep the contract: ok"; return 0
  else return 1

end Lung.Copilot
