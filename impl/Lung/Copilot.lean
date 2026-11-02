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

def storePath (profile : String) : IO System.FilePath := do
  pure ((← home) ++ "/oauth/github-copilot--" ++ profile ++ ".json")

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

def save (profile : String) (l : Login) : IO Unit := do
  unless validProfile profile do throw (IO.userError "bad profile name")
  let path ← storePath profile
  let dir := path.parent.getD "."
  IO.FS.createDirAll dir
  IO.setAccessRights dir (ownerOnly true)
  let tmp := path.toString ++ ".tmp"
  IO.FS.writeFile tmp ""                       -- create, restrict, only then write the secret
  IO.setAccessRights tmp (ownerOnly false)
  IO.FS.writeFile tmp (l.toJson.compress)
  IO.FS.rename tmp path          -- replaced whole

def load (profile : String) : IO (Option Login) := do
  unless validProfile profile do throw (IO.userError "bad profile name")
  let path ← storePath profile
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

/-- Exchange the GitHub token for a Copilot token. An auth failure names the fix and never the token. -/
def mint (refresh : String) : IO (String × Nat) := do
  let body ← try
      Lung.httpRequest "GET" "https://api.github.com/copilot_internal/v2/token" refresh
        editorHeaders "" ""
    catch e =>
      let (f, _) := Lung.classifyError (toString e)
      throw (IO.userError (s!"copilot token exchange failed ({repr f.cls})" ++
        (if f.cls == .auth || f.cls == .invalid then "; log in again: lung-agent auth login" else "")))
  match Json.parse body with
  | .error _ => throw (IO.userError "copilot token exchange: bad response")
  | .ok j =>
    match (j.getObjVal? "token").bind (·.getStr?), (j.getObjVal? "expires_at").bind (·.getNat?) with
    | .ok t, .ok exp => pure (t, exp * 1000 - 5 * 60 * 1000)
    | _, _ => throw (IO.userError "copilot token exchange: unexpected fields")

/-- The bearer and API base for a request: the stored one if it has more than five minutes left, else a
freshly minted one (written back). `force` mints regardless (after a 401). -/
def bearer (profile : String) (force : Bool := false) : IO (String × String) := do
  let some l ← load profile | throw (IO.userError s!"no copilot login for profile '{profile}'; run: lung-agent auth login")
  let now ← nowMs
  if !force && !l.access.isEmpty && now < l.expires then
    return (l.access, (baseOfToken l.access).getD defaultBase)
  let (tok, exp) ← mint l.refresh
  save profile { l with access := tok, expires := exp }
  pure (tok, (baseOfToken tok).getD defaultBase)

/-- Per-request headers: the editor identity plus who initiated the turn and the intent. -/
def requestHeaders (agentInitiated : Bool) : String :=
  editorHeaders ++ "\nX-Initiator: " ++ (if agentInitiated then "agent" else "user") ++
    "\nOpenai-Intent: conversation-edits"

/-- Import the GitHub token from pi's store (`~/.pi/agent/auth.json`), read-only. -/
def importFromPi (profile : String) : IO Unit := do
  let path := (← IO.getEnv "HOME").getD "." ++ "/.pi/agent/auth.json"
  let j ← match Json.parse (← IO.FS.readFile path) with
    | .ok j => pure j
    | .error _ => throw (IO.userError "pi's auth.json is unreadable")
  let some c := (j.getObjVal? "github-copilot").toOption | throw (IO.userError "pi has no github-copilot login")
  let refresh ← match (c.getObjVal? "refresh").bind (·.getStr?) with
    | .ok r => pure r
    | .error _ => throw (IO.userError "pi's github-copilot login has no refresh token")
  save profile { refresh, access := "", expires := 0 }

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

end Lung.Copilot
