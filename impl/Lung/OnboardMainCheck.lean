import Lung.OnboardMain
/-! # `Lung.OnboardMainCheck`: CLI parsing and fail-closed routing suite for `Lung.OnboardMain`

Verifies `Lung.OnboardMain.parseArgs`, `Lung.OnboardMain.usageText`, and fail-closed `Lung.OnboardMain.main`
exit codes without requiring a live Postgres database:
1. Help flags (`--help`, `-h`, `help`) parse to `.help` and `main` exits `0`.
2. Empty args and unknown subcommands fail with `usageText`.
3. `preflight`, `apply`, and `deactivate` parse valid positional + flag combinations (in any order).
4. Subcommand-disallowed flags (`--dry-run` / `--allow-non-additive` on `preflight`, `--migrations` /
   `--allow-non-additive` on `deactivate`), missing flag values, unknown flags, and wrong positional
   arities (0 or 2+) are refused with descriptive errors.
5. `main` fails closed with exit code `2` on usage errors, missing/invalid `service.json` in `preflight`,
   and missing `--profile` in `apply` / `deactivate`.

Test code: run by `lung-check` in Tier 1, never linked into `lung-agent`. -/
namespace Lung.OnboardMainCheck
open Lung.OnboardMain

private def expectOk (label : String) (got : Except String Command) (want : Command) : Option String :=
  match got with
  | .ok c => if c == want then none else some s!"{label}: got {reprStr c}, want {reprStr want}"
  | .error e => some s!"{label}: unexpected error: {e}"

private def expectErrContains (label : String) (got : Except String Command) (needle : String) : Option String :=
  match got with
  | .ok c => some s!"{label}: expected error containing '{needle}', got {reprStr c}"
  | .error e =>
    if (e.splitOn needle).length > 1 then none
    else some s!"{label}: error '{e}' does not contain '{needle}'"

def selfTest : IO UInt32 := do
  let mut failures : List String := []
  let check (r : Option String) : IO (List String) :=
    pure (match r with | some m => [m] | none => [])

  -- 1. usageText & help
  for sub in ["usage:", "lung-onboard preflight", "lung-onboard apply", "lung-onboard deactivate", "lung-onboard --help"] do
    if (usageText.splitOn sub).length <= 1 then
      failures := failures ++ [s!"usageText missing '{sub}'"]

  for h in [["--help"], ["-h"], ["help"]] do
    failures := failures ++ (← check (expectOk s!"help {h}" (parseArgs h) .help))

  -- 2. empty & unknown subcommand
  failures := failures ++ (← check (expectErrContains "empty args" (parseArgs []) "usage:"))
  failures := failures ++ (← check (expectErrContains "unknown subcommand" (parseArgs ["bogus"]) "unknown subcommand: bogus"))

  -- 3. preflight valid & invalid
  failures := failures ++ (← check (expectOk "preflight minimal"
    (parseArgs ["preflight", "svc.json"])
    (.preflight "svc.json" none none false)))
  failures := failures ++ (← check (expectOk "preflight full flags"
    (parseArgs ["preflight", "--migrations", "migs", "--profile", "host.json", "--json", "svc.json"])
    (.preflight "svc.json" (some "migs") (some "host.json") true)))
  failures := failures ++ (← check (expectOk "preflight flags after positional"
    (parseArgs ["preflight", "svc.json", "--json", "--migrations", "migs"])
    (.preflight "svc.json" (some "migs") none true)))
  failures := failures ++ (← check (expectErrContains "preflight no positional"
    (parseArgs ["preflight"]) "preflight requires <service.json>"))
  failures := failures ++ (← check (expectErrContains "preflight two positionals"
    (parseArgs ["preflight", "a.json", "b.json"]) "preflight accepts exactly one <service.json> argument"))
  failures := failures ++ (← check (expectErrContains "preflight rejects --dry-run"
    (parseArgs ["preflight", "svc.json", "--dry-run"]) "unexpected flag: --dry-run"))
  failures := failures ++ (← check (expectErrContains "preflight rejects --allow-non-additive"
    (parseArgs ["preflight", "svc.json", "--allow-non-additive"]) "unexpected flag: --allow-non-additive"))

  -- 4. apply valid & invalid
  failures := failures ++ (← check (expectOk "apply minimal"
    (parseArgs ["apply", "svc.json"])
    (.apply "svc.json" none false false none false)))
  failures := failures ++ (← check (expectOk "apply all flags"
    (parseArgs ["apply", "svc.json", "--migrations", "migs", "--dry-run", "--allow-non-additive", "--profile", "host.json", "--json"])
    (.apply "svc.json" (some "migs") true true (some "host.json") true)))
  failures := failures ++ (← check (expectErrContains "apply no positional"
    (parseArgs ["apply", "--dry-run"]) "apply requires <service.json>"))
  failures := failures ++ (← check (expectErrContains "apply two positionals"
    (parseArgs ["apply", "a.json", "b.json"]) "apply accepts exactly one <service.json> argument"))

  -- 5. deactivate valid & invalid
  failures := failures ++ (← check (expectOk "deactivate minimal"
    (parseArgs ["deactivate", "my-svc"])
    (.deactivate "my-svc" false none false)))
  failures := failures ++ (← check (expectOk "deactivate all flags"
    (parseArgs ["deactivate", "--dry-run", "--profile", "host.json", "--json", "my-svc"])
    (.deactivate "my-svc" true (some "host.json") true)))
  failures := failures ++ (← check (expectErrContains "deactivate no positional"
    (parseArgs ["deactivate"]) "deactivate requires <project_slug>"))
  failures := failures ++ (← check (expectErrContains "deactivate two positionals"
    (parseArgs ["deactivate", "a", "b"]) "deactivate accepts exactly one <project_slug> argument"))
  failures := failures ++ (← check (expectErrContains "deactivate rejects --migrations"
    (parseArgs ["deactivate", "my-svc", "--migrations", "migs"]) "unexpected flag: --migrations"))
  failures := failures ++ (← check (expectErrContains "deactivate rejects --allow-non-additive"
    (parseArgs ["deactivate", "my-svc", "--allow-non-additive"]) "unexpected flag: --allow-non-additive"))

  -- 6. common flag errors
  failures := failures ++ (← check (expectErrContains "missing --migrations value"
    (parseArgs ["preflight", "svc.json", "--migrations"]) "missing value for --migrations"))
  failures := failures ++ (← check (expectErrContains "missing --profile value"
    (parseArgs ["apply", "svc.json", "--profile"]) "missing value for --profile"))
  failures := failures ++ (← check (expectErrContains "unknown flag"
    (parseArgs ["apply", "svc.json", "--unknown"]) "unknown flag: --unknown"))
  failures := failures ++ (← check (expectErrContains "unknown short flag"
    (parseArgs ["deactivate", "my-svc", "-x"]) "unknown flag: -x"))

  -- 7. main fail-closed routing (offline, no DB)
  let rcHelp ← Lung.OnboardMain.main ["--help"]
  if rcHelp != 0 then failures := failures ++ [s!"main --help exited {rcHelp}, expected 0"]
  let rcEmpty ← Lung.OnboardMain.main []
  if rcEmpty != 2 then failures := failures ++ [s!"main [] exited {rcEmpty}, expected 2"]
  let rcUnknown ← Lung.OnboardMain.main ["bogus"]
  if rcUnknown != 2 then failures := failures ++ [s!"main [bogus] exited {rcUnknown}, expected 2"]

  let tmp := (← IO.FS.createTempDir).toString
  try
    let rcMissing ← Lung.OnboardMain.main ["preflight", s!"{tmp}/missing.json"]
    if rcMissing != 2 then failures := failures ++ [s!"main preflight missing exited {rcMissing}, expected 2"]
    IO.FS.writeFile s!"{tmp}/bad.json" "{not json"
    let rcBadJson ← Lung.OnboardMain.main ["preflight", s!"{tmp}/bad.json"]
    if rcBadJson != 2 then failures := failures ++ [s!"main preflight bad json exited {rcBadJson}, expected 2"]
    let rcApplyProf ← Lung.OnboardMain.main ["apply", s!"{tmp}/missing.json", "--profile", s!"{tmp}/no-profile.json"]
    if rcApplyProf != 2 then failures := failures ++ [s!"main apply missing profile exited {rcApplyProf}, expected 2"]
    let rcDeactProf ← Lung.OnboardMain.main ["deactivate", "slug", "--profile", s!"{tmp}/no-profile.json"]
    if rcDeactProf != 2 then failures := failures ++ [s!"main deactivate missing profile exited {rcDeactProf}, expected 2"]
  catch e =>
    failures := failures ++ [s!"main check threw: {e}"]
  IO.FS.removeDirAll tmp

  for f in failures do
    IO.eprintln s!"[onboard-main-check] {f}"
  if failures.isEmpty then
    IO.println "onboard-main-check: ok (27 cases)"
    pure 0
  else
    pure 1

end Lung.OnboardMainCheck
