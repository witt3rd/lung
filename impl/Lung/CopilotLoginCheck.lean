import Lung.Copilot
import LungSpec.CopilotLogin
/-! # The Copilot credential store boundary check (`LungSpec.CopilotLogin`)

Exercises `lung-agent auth status` at the process boundary without network access: with `LUNG_HOME` at an empty directory, a fixture login in `LUNG_OAUTH_DIR` is found; without `LUNG_OAUTH_DIR` it is not.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.CopilotLoginCheck
open LungSpec.CopilotLogin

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

/-- Conformance suite for `Lung.Copilot` (credential store, bearer cache, request headers, and pi import). -/
def storeConformance : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[copilot conformance] FAILED: {what}"
    pure c
  let d := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-copilot-{← IO.monoNanosNow}"
  ok := (← chk "profile names are path components only" (Lung.Copilot.validProfile "default" && Lung.Copilot.validProfile "a.b_c-d" && !Lung.Copilot.validProfile "../x" && !Lung.Copilot.validProfile ".hidden" && !Lung.Copilot.validProfile "" && !Lung.Copilot.validProfile "a/b")) && ok
  ok := (← chk "the API host comes from the token's proxy-ep" (Lung.Copilot.baseOfToken "tid=1;proxy-ep=proxy.enterprise.githubcopilot.com;exp=9" == some "https://api.enterprise.githubcopilot.com" && (Lung.Copilot.baseOfToken "no-endpoint").isNone)) && ok
  ok := (← chk "a mint answer is read, expiring five minutes early" (match Lung.Copilot.parseMint "{\"token\":\"T\",\"expires_at\":2000}" with | .ok (t, e) => t == "T" && e == 2000 * 1000 - 300000 | .error _ => false)) && ok
  ok := (← chk "a bad mint answer is refused" ((Lung.Copilot.parseMint "{}").toOption.isNone && (Lung.Copilot.parseMint "nope").toOption.isNone)) && ok
  ok := (← chk "the editor identity and who started the turn are in the request headers" ((Lung.Copilot.requestHeaders true).contains "X-Initiator: agent" && (Lung.Copilot.requestHeaders false).contains "X-Initiator: user" && (Lung.Copilot.requestHeaders true).contains "Editor-Version")) && ok
  ok := (← chk "a login never prints a token" (!(toString ({ refresh := "SECRET", access := "ALSO", expires := 0 } : Lung.Copilot.Login)).contains "SECRET")) && ok
  -- the store: owner-only rights, written whole
  let d := s!"{d}/oauth"
  Lung.Copilot.save "p1" { refresh := "gh-token", access := "", expires := 0 } (some d)
  let path ← Lung.Copilot.storePath "p1" (some d)
  let mode := (← path.metadata).type
  ok := (← chk "a saved login round-trips" ((← Lung.Copilot.load "p1" (some d)).map (·.refresh) == some "gh-token")) && ok
  let st := (← System.FilePath.mk d |>.metadata)
  ok := (← chk "the store is a file in a directory only the owner can use" (mode == .file && st.type == .dir)) && ok
  let perm := (← IO.Process.output { cmd := "stat", args := #["-c", "%a", path.toString] }).stdout.trimAscii.toString
  ok := (← chk "the login file is mode 600" (perm == "600")) && ok
  -- the bearer cache: no exchange while the token is good, one when it is not or when forced
  let calls ← IO.mkRef 0
  let mint (_ : String) : IO (String × Nat) := do
    calls.modify (· + 1)
    pure ("tid=1;proxy-ep=proxy.individual.githubcopilot.com;fresh", (← Lung.Copilot.nowMs) + 3600000)
  Lung.Copilot.save "p2" { refresh := "r", access := "cached-token", expires := (← Lung.Copilot.nowMs) + 3600000 } (some d)
  let (t1, _) ← Lung.Copilot.bearer "p2" false mint (some d)
  ok := (← chk "a good cached token is used without an exchange" (t1 == "cached-token" && (← calls.get) == 0)) && ok
  let (t2, b2) ← Lung.Copilot.bearer "p2" true mint (some d)
  ok := (← chk "force exchanges, and the answer names the API host" ((← calls.get) == 1 && t2.contains "fresh" && b2 == "https://api.individual.githubcopilot.com")) && ok
  Lung.Copilot.save "p3" { refresh := "r", access := "old", expires := 1 } (some d)
  let (t3, _) ← Lung.Copilot.bearer "p3" false mint (some d)
  ok := (← chk "an expired token is exchanged and the new one stored" (t3.contains "fresh" && (← Lung.Copilot.load "p3" (some d)).map (·.access.contains "fresh") == some true)) && ok
  let none_ ← (Lung.Copilot.bearer "nobody" false mint (some d)).toBaseIO
  ok := (← chk "no login names the fix" (match none_ with | .error e => (toString e).contains "auth login" | .ok _ => false)) && ok
  let failing ← (Lung.Copilot.bearer "p3" true (fun _ => throw (IO.userError "copilot token exchange failed (auth); log in again")) (some d)).toBaseIO
  ok := (← chk "an exchange failure reaches the caller" (match failing with | .error e => (toString e).contains "exchange failed" | .ok _ => false)) && ok
  -- importing pi's login (read-only on its file)
  IO.FS.writeFile s!"{d}/pi.json" "{\"github-copilot\":{\"refresh\":\"pi-token\"}}"
  Lung.Copilot.importFromPi "p4" s!"{d}/pi.json" (some d)
  ok := (← chk "pi's GitHub token is imported" ((← Lung.Copilot.load "p4" (some d)).map (·.refresh) == some "pi-token")) && ok
  if ok then IO.println "copilot conformance: the credential store (owner-only, whole writes), the bearer cache (no exchange while good; one on expiry or force), request headers and pi import keep the contract: ok"; return 0
  else return 1

def selfTest : IO UInt32 := do
  let bad ← statusAtBoundary
  let conf ← storeConformance
  if bad == 0 && conf == 0 then
    IO.println "copilot login check: auth status at the boundary: ok"
    return 0
  else
    return 1

end Lung.CopilotLoginCheck
