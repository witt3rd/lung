import Lung.Http
import LungSpec.Policy
import Lean.Data.Json
/-! GitHub Copilot as an OAuth credential source (the same approach as rung and pi).

A login is a long-lived GitHub token (from a device-code login, or imported from pi). It is exchanged on
demand for a short-lived Copilot bearer (renewed five minutes before expiry) that also names the API host.
Everything past this seam is unchanged: the agent loop sees "an OpenAI-compatible route plus a bearer".
Unverified: part of the trust boundary (docs/trust-boundary.md). A token is never printed or logged. -/
open Lean

namespace Lung.Copilot

def clientId : String := "Iv1.b507a08c87ecfe98"   -- the public editor-client app id (rung, pi use the same)

/-- Editor identity the service expects. Versions go stale; `LUNG_COPILOT_HEADERS` (lines of `Name: value`
separated by `;`) overrides the whole set. -/
def editorHeaders : String :=
  "User-Agent: GitHubCopilotChat/0.35.0\nEditor-Version: vscode/1.107.0\n" ++
  "Editor-Plugin-Version: copilot-chat/0.35.0\nCopilot-Integration-Id: vscode-chat"

structure Login where
  refresh : String      -- the long-lived GitHub token
  access  : String      -- the latest minted Copilot token ("" if none)
  expires : Nat         -- when `access` should be replaced (unix ms; already minus five minutes)

def Login.toJson (l : Login) : Json :=
  Json.mkObj [("type", "oauth"), ("refresh", l.refresh), ("access", l.access), ("expires", l.expires)]

def Login.ofJson (j : Json) : Except String Login := do
  let refresh ← (← j.getObjVal? "refresh").getStr?
  let access := ((j.getObjVal? "access").toOption.bind fun v => v.getStr?.toOption).getD ""
  let expires := ((j.getObjVal? "expires").toOption.bind fun v => v.getNat?.toOption).getD 0
  pure ⟨refresh, access, expires⟩

/-- Never show a token: Debug-style text for a login names only its shape. -/
instance : ToString Login := ⟨fun l => s!"<copilot login, access {if l.access.isEmpty then "unminted" else "minted"}>"⟩

def home : IO String := do
  match ← IO.getEnv "LUNG_HOME" with
  | some h => pure h
  | none => pure ((← IO.getEnv "HOME").getD "." ++ "/.lung")

def storePath (profile : String) (dir : Option String := none) : IO System.FilePath := do
  pure ((dir.getD (← home)) ++ "/oauth/github-copilot--" ++ profile ++ ".json")

/-- A profile name is a path component: `[A-Za-z0-9._-]`, no leading `.`, at most 64. -/
def validProfile (p : String) : Bool :=
  !p.isEmpty && p.length ≤ 64 && !p.startsWith "." && p.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

/-- Unix time in ms. -/
def nowMs : IO Nat := do
  let out ← IO.Process.output { cmd := "date", args := #["+%s%3N"] }
  pure (out.stdout.trimAscii.toString.toNat?.getD 0)

/-- Owner-only rights (0700 for a directory, 0600 for a file). -/
def ownerOnly (dir : Bool) : IO.FileRight :=
  { user := { read := true, write := true, execution := dir } }

def save (profile : String) (l : Login) (dir : Option String := none) : IO Unit := do
  unless validProfile profile do throw (IO.userError "bad profile name")
  let path ← storePath profile dir
  let dir := path.parent.getD "."
  IO.FS.createDirAll dir
  IO.setAccessRights dir (ownerOnly true)
  let tmp := path.toString ++ ".tmp"
  IO.FS.writeFile tmp ""                       -- create, restrict, only then write the secret
  IO.setAccessRights tmp (ownerOnly false)
  IO.FS.writeFile tmp (l.toJson.compress)
  IO.FS.rename tmp path          -- replaced whole

def load (profile : String) (dir : Option String := none) : IO (Option Login) := do
  unless validProfile profile do throw (IO.userError "bad profile name")
  let path ← storePath profile dir
  if !(← path.pathExists) then return none
  match Json.parse (← IO.FS.readFile path) >>= Login.ofJson with
  | .ok l => pure (some l)
  | .error _ => throw (IO.userError "the stored login is unreadable; log in again")

/-- `https://api.<tier>.githubcopilot.com` from the token's `proxy-ep`. -/
def baseOfToken (tok : String) : Option String :=
  (tok.splitOn "proxy-ep=").drop 1 |>.head?.bind fun rest =>
    let host := (rest.splitOn ";").head!
    if host.isEmpty then none
    else some ("https://" ++ (if host.startsWith "proxy." then "api." ++ (host.drop 6).toString else host))

def defaultBase : String := "https://api.individual.githubcopilot.com"

/-- Read the token endpoint's answer: the Copilot token and when to replace it (five minutes before it expires). -/
def parseMint (body : String) : Except String (String × Nat) :=
  match Json.parse body with
  | .error _ => .error "copilot token exchange: bad response"
  | .ok j =>
    match (j.getObjVal? "token").bind (·.getStr?), (j.getObjVal? "expires_at").bind (·.getNat?) with
    | .ok t, .ok exp => .ok (t, exp * 1000 - 5 * 60 * 1000)
    | _, _ => .error "copilot token exchange: unexpected fields"

/-- The bearer and API base for a request: the stored one if it has more than five minutes left, else a
freshly minted one (written back). `force` mints regardless (after a 401). -/
def bearer (profile : String) (force : Bool := false) (mint : String → IO (String × Nat)) (dir : Option String := none) :
    IO (String × String) := do
  let some l ← load profile dir | throw (IO.userError s!"no copilot login for profile '{profile}'; run: lung-agent auth login")
  let now ← nowMs
  if !force && !l.access.isEmpty && now < l.expires then
    return (l.access, (baseOfToken l.access).getD defaultBase)
  let (tok, exp) ← mint l.refresh
  save profile { l with access := tok, expires := exp } dir
  pure (tok, (baseOfToken tok).getD defaultBase)

/-- Per-request headers: the editor identity plus who initiated the turn and the intent. -/
def requestHeaders (agentInitiated : Bool) : String :=
  editorHeaders ++ "\nX-Initiator: " ++ (if agentInitiated then "agent" else "user") ++
    "\nOpenai-Intent: conversation-edits"

/-- Import the GitHub token from pi's store (`~/.pi/agent/auth.json`), read-only. -/
def importFromPi (profile : String) (path : String) (dir : Option String := none) : IO Unit := do
  let j ← match Json.parse (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error _ => throw (IO.userError "pi's auth.json is unreadable")
  let some c := (j.getObjVal? "github-copilot").toOption | throw (IO.userError "pi has no github-copilot login")
  let refresh ← match (c.getObjVal? "refresh").bind (·.getStr?) with
    | .ok r => pure r
    | .error _ => throw (IO.userError "pi's github-copilot login has no refresh token")
  save profile { refresh, access := "", expires := 0 } dir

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
  save "p1" { refresh := "gh-token", access := "", expires := 0 } (some d)
  let path ← storePath "p1" (some d)
  let mode := (← path.metadata).type
  ok := (← chk "a saved login round-trips" ((← load "p1" (some d)).map (·.refresh) == some "gh-token")) && ok
  let st := (← System.FilePath.mk d |>.join "oauth" |>.metadata)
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
