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

def selfTest : IO UInt32 := do
  let bad ← statusAtBoundary
  if bad == 0 then
    IO.println "copilot login check: auth status at the boundary: ok"
    return 0
  else
    return 1

end Lung.CopilotLoginCheck
