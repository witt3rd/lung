import Lean.Data.Json
import LungSpec.CopilotLogin
/-! # The Copilot credential store as the handler read it before the spec did (`LungSpec.CopilotLogin`)

The theorems say a login reads back, a profile is a path component, a stored bearer is used only while good and a mint answer is read exactly. They do not say the file's words and fields, the host rule and
pi's messages are those of `Lung.Copilot` before. This suite writes the old code out as it stood (`old*`: the oracle) and compares the spec over logins, profiles, tokens, answers and pi stores of every shape that matters.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.CopilotLoginCheck
open Lean LungSpec.CopilotLogin

def oldValid (p : String) : Bool :=
  !p.isEmpty && p.length ≤ 64 && !p.startsWith "." && p.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

def oldBase (tok : String) : Option String :=
  (tok.splitOn "proxy-ep=").drop 1 |>.head?.bind fun rest =>
    let host := (rest.splitOn ";").head!
    if host.isEmpty then none
    else some ("https://" ++ (if host.startsWith "proxy." then "api." ++ (host.drop 6).toString else host))

def oldMint (body : String) : Except String (String × Nat) :=
  match Json.parse body with
  | .error _ => .error "copilot token exchange: bad response"
  | .ok j =>
    match (j.getObjVal? "token").bind (·.getStr?), (j.getObjVal? "expires_at").bind (·.getNat?) with
    | .ok t, .ok exp => .ok (t, exp * 1000 - 5 * 60 * 1000)
    | _, _ => .error "copilot token exchange: unexpected fields"

def oldLoginOfJson (j : Json) : Except String Login := do
  let refresh ← (← j.getObjVal? "refresh").getStr?
  let access := ((j.getObjVal? "access").toOption.bind fun v => v.getStr?.toOption).getD ""
  let expires := ((j.getObjVal? "expires").toOption.bind fun v => v.getNat?.toOption).getD 0
  pure ⟨refresh, access, expires⟩

/-- `load`'s reading of the file's text as it was. -/
def oldRead (text : String) : Option Login :=
  match Json.parse text >>= oldLoginOfJson with
  | .ok l => some l
  | .error _ => none

/-- `importFromPi`'s reading of pi's file as it was (the error text, or the token). -/
def oldPi (text : String) : Except String String :=
  match Json.parse text with
  | .error _ => .error "pi's auth.json is unreadable"
  | .ok j =>
    match (j.getObjVal? "github-copilot").toOption with
    | none => .error "pi has no github-copilot login"
    | some c =>
      match (c.getObjVal? "refresh").bind (·.getStr?) with
      | .ok r => .ok r
      | .error _ => .error "pi's github-copilot login has no refresh token"

def oldHeaders (agentInitiated : Bool) : String :=
  "User-Agent: GitHubCopilotChat/0.35.0\nEditor-Version: vscode/1.107.0\n" ++
  "Editor-Plugin-Version: copilot-chat/0.35.0\nCopilot-Integration-Id: vscode-chat" ++ "\nX-Initiator: " ++ (if agentInitiated then "agent" else "user") ++
    "\nOpenai-Intent: conversation-edits"

def sameE : Except String (String × Nat) → Except String (String × Nat) → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def sameS : Except String String → Except String String → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def profiles : List String :=
  ["default", "a.b_c-d", "../x", ".hidden", "", "a/b", "a b", "é", String.ofList (List.replicate 64 'a'), String.ofList (List.replicate 65 'a'), "A1", "-", "_", ".", "a\n", "x.json"]

def tokens : List String :=
  ["tid=1;proxy-ep=proxy.enterprise.githubcopilot.com;exp=9", "no-endpoint", "proxy-ep=", "proxy-ep=;x", "proxy-ep=api.x.com", "a;proxy-ep=proxy.individual.githubcopilot.com", "proxy-ep=proxy.", "proxy-ep=proxy.a;proxy-ep=proxy.b",
   "", "proxy-ep=host;exp=1", "tid=1;proxy-ep=proxy.a.b.c"]

def answers : List String :=
  ["{\"token\":\"T\",\"expires_at\":2000}", "{}", "nope", "", "{\"token\":\"T\"}", "{\"expires_at\":5}", "{\"token\":5,\"expires_at\":2000}", "{\"token\":\"T\",\"expires_at\":\"2000\"}", "{\"token\":\"T\",\"expires_at\":-1}",
   "{\"token\":\"T\",\"expires_at\":0}", "{\"token\":\"T\",\"expires_at\":1}", "{\"token\":\"T\",\"expires_at\":1.5}", "[]", "null"]

def logins : List String :=
  ["{\"type\":\"oauth\",\"refresh\":\"r\",\"access\":\"a\",\"expires\":5}", "{\"refresh\":\"r\"}", "{\"access\":\"a\"}", "{}", "nope", "", "{\"refresh\":5}", "{\"refresh\":\"r\",\"access\":5,\"expires\":\"x\"}",
   "{\"refresh\":\"r\",\"expires\":-3}", "[]", "{\"refresh\":\"\",\"access\":\"\",\"expires\":0}"]

def pis : List String :=
  ["{\"github-copilot\":{\"refresh\":\"pi-token\"}}", "{}", "nope", "{\"github-copilot\":{}}", "{\"github-copilot\":5}", "{\"github-copilot\":{\"refresh\":7}}", "", "{\"other\":{\"refresh\":\"x\"}}", "[]"]

/-- `lung-agent auth status` at the process boundary, no network: with `LUNG_HOME` at an empty directory, a fixture login (not a token) in the directory `LUNG_OAUTH_DIR` names is found;
without `LUNG_OAUTH_DIR` it is not. The scratch directory is made here and removed here. -/
def statusAtBoundary : IO Nat := do
  let root := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-oauth-check-{← IO.monoNanosNow}"
  let store := root ++ "/store"
  let emptyHome := root ++ "/home"
  IO.FS.createDirAll store
  IO.FS.createDirAll emptyHome
  let r ← (do
    IO.FS.writeFile (storeFileIn store "default") (Login.toJson (Login.fresh "fixture-not-a-token")).compress
    let bin := (← IO.currentDir).toString ++ "/.lake/build/bin/lung-agent"
    let run (oauth : Option String) : IO IO.Process.Output :=
      IO.Process.output { cmd := bin, args := #["auth", "status"], env := #[("LUNG_HOME", some emptyHome), ("HOME", some emptyHome), ("LUNG_OAUTH_DIR", oauth), ("LUNG_AUTH_PROFILE", none)] }
    let withDir ← run (some store)
    let without ← run none
    let ok := withDir.exitCode == 0 && withDir.stdout.contains "profile 'default'" && !withDir.stdout.contains "fixture" && without.exitCode != 0
    unless ok do IO.eprintln s!"[copilot login check] FAILED: auth status at the boundary: with {withDir.exitCode} {withDir.stdout} {withDir.stderr}; without {without.exitCode} {without.stderr}"
    pure (if ok then 0 else 1)).toBaseIO
  try IO.FS.removeDirAll root catch _ => pure ()
  match r with
  | .ok n => pure n
  | .error e => IO.eprintln s!"[copilot login check] FAILED: auth status at the boundary: {e}"; pure 1

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let chk (what : String) (c : Bool) : IO Nat := do
    unless c do IO.eprintln s!"[copilot login check] FAILED: {what}"
    pure (if c then 0 else 1)
  for p in profiles do
    n := n + 1
    bad := bad + (← chk s!"profile {repr p}" (validProfile p == oldValid p && (profileError p).isNone == oldValid p))
  for t in tokens do
    n := n + 1
    bad := bad + (← chk s!"base of {repr t}" (baseOfToken t == oldBase t && baseFor t == (oldBase t).getD "https://api.individual.githubcopilot.com"))
  for a in answers do
    n := n + 1
    bad := bad + (← chk s!"mint answer {repr a}" (sameE (parseMint a) (oldMint a)))
  for l in logins do
    n := n + 1
    bad := bad + (← chk s!"login file {repr l}" (readLogin l == oldRead l))
  for p in pis do
    n := n + 1
    bad := bad + (← chk s!"pi store {repr p}" (sameS (piRefresh p) (oldPi p)))
  for b in [true, false] do
    bad := bad + (← chk s!"request headers {b}" (requestHeaders b == oldHeaders b))
  bad := bad + (← chk "the home" (homeDir (some "/h") (some "/u") == "/h" && homeDir none (some "/u") == "/u/.lung" && homeDir none none == "./.lung"))
  bad := bad + (← chk "the store file" (storeFile "/h" "p" == "/h/oauth/github-copilot--p.json"))
  bad := bad + (← chk "the clock" (parseNow "1730000000123\n" == 1730000000123 && parseNow "" == 0 && parseNow "x" == 0 && parseNow " 7 " == 7))
  bad := bad + (← chk "the store directory" (storeDir (some "/o") (some "/h") (some "/u") == "/o" && storeDir none (some "/h") (some "/u") == "/h/oauth" && storeDir (some "") none (some "/u") == "/u/.lung/oauth"
    && storeFileIn (storeDir none (some "/h") none) "p" == storeFile "/h" "p"))
  bad := bad + (← statusAtBoundary)
  let l : Login := ⟨"gh", "tok", 1000⟩
  bad := bad + (← chk "a stored bearer is used only while good" (storedBearer false l 999 == some "tok" && (storedBearer false l 1000).isNone && (storedBearer true l 0).isNone
    && (storedBearer false (Login.fresh "gh") 0).isNone && (storedBearer false ⟨"gh", "", 99⟩ 0).isNone))
  bad := bad + (← chk "a renewed login keeps the GitHub token" ((l.renew "new" 5) == ⟨"gh", "new", 5⟩ && Login.fresh "gh" == ⟨"gh", "", 0⟩))
  bad := bad + (← chk "a login never prints a token" (!(toString (⟨"SECRET", "ALSO", 0⟩ : Login)).contains "SECRET" && !(toString (⟨"SECRET", "ALSO", 0⟩ : Login)).contains "ALSO"
    && toString (Login.fresh "x") == "<copilot login, access unminted>"))
  bad := bad + (← chk "a login's file reads back" (readLogin (l.toJson.compress) == some l))
  if bad == 0 then IO.println s!"copilot login check: the spec reads {n} profiles, tokens, answers, files and stores exactly as the handler did: ok"; return 0
  else return 1

end Lung.CopilotLoginCheck
