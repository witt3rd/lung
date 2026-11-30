import LeanJson.Compat
import Lung.OrchestrateLander
/-! # The lander port against the lander's real summaries

The fixtures are summaries captured from the real lander (vbm-land v0.18.0) in each case it has: validated, red Tier 1, conflict, held, moved, unvalidated, a push the remote refused, a push that landed.
(`refused`, exit 12, is built by hand: the real one needs a failing hook.) The mapping from a summary to the machine's event is checked against them; the process boundary is checked against fake
landers that misbehave in each way (no summary, not JSON, a result it does not document, an exit code that disagrees with the summary); and the suite shows it can fail by running mutants of the
mapping. Test code: not part of what `lung-agent` executes. -/
namespace Lung.OrchestrateLanderCheck
open LeanJson.Compat VbmOrchestrator Lung.OrchestrateLander

def passed := "{\"sha\":\"d9a9ea5ce99b12516c44ff59c9a8325f357475b5\",\"commits\":1,\"tier1_seconds\":0,\"result\":\"validated\",\"exit\":0}"
def landed := "{\"sha\":\"d9a9ea5ce99b12516c44ff59c9a8325f357475b5\",\"commits\":1,\"tier1_seconds\":null,\"result\":\"landed\",\"exit\":0}"
def unvalidated := "{\"sha\":null,\"commits\":null,\"tier1_seconds\":null,\"result\":\"unvalidated\",\"exit\":2,\"reason\":\"no validated commit 77db1fdf: only a commit that land-direct --validate returned can be pushed\"}"
def moved := "{\"sha\":\"4bc3951940fa5936ec5bd5e97e23cb6156772456\",\"commits\":1,\"tier1_seconds\":null,\"result\":\"moved\",\"exit\":16,\"reason\":\"main moved since 4bc3951940fa was validated: validate again (nothing was pushed)\",\"base\":\"5ec4810b37829ffa7cda1f23f6402e2922dc5802\"}"
def held := "{\"sha\":null,\"commits\":null,\"tier1_seconds\":null,\"result\":\"held\",\"exit\":14,\"reason\":\"HOLD in force: stop; not landing. land-direct --release lifts it.\"}"
def tier1 := "{\"sha\":null,\"commits\":1,\"tier1_seconds\":null,\"result\":\"tier1\",\"exit\":13,\"reason\":\"Tier 1 (tests) fails on the rebased commits; nothing lands.\",\"log\":\"@LOG@\",\"base\":\"18accdc7d5477d6cd42b8c15eca8d6c4e6d1d78a\"}"
def conflict := "{\"sha\":null,\"commits\":1,\"tier1_seconds\":null,\"result\":\"conflict\",\"exit\":11,\"reason\":\"your commit(s) conflict with main in files that are not generated: same.txt.\",\"files\":[\"same.txt\"],\"base\":\"af964aa8f1d5a68d64a84a369bca5f86ca9c5c7b\"}"
def pushRefused := "{\"sha\":\"a6beb99a45e9101b272e5599675f33e9ae3c1642\",\"commits\":1,\"tier1_seconds\":null,\"result\":\"error\",\"exit\":1,\"reason\":\"the push of a6beb99a45e9 to main was refused and main has not moved\",\"base\":\"af964aa8f1d5a68d64a84a369bca5f86ca9c5c7b\"}"
def refused12 := "{\"sha\":null,\"commits\":1,\"tier1_seconds\":null,\"result\":\"refused\",\"exit\":12,\"reason\":\"the prepare hook failed\"}"

def summary (s : String) : Option Summary := (Json.parse s >>= Summary.ofJson).toOption

/-- How many of the mapping's expectations the given mapping fails. -/
def mappingFailures (toV : Summary → Option String → String → ValidateResult) (toP : Summary → String → PushResult) : Nat := Id.run do
  let mut bad := 0
  let v (s : String) (log : Option String := none) (err : String := "") : Option ValidateResult := (summary s).map fun x => toV x log err
  let p (s : String) (err : String := "") : Option PushResult := (summary s).map fun x => toP x err
  if v passed != some (.passed "d9a9ea5ce99b12516c44ff59c9a8325f357475b5") then bad := bad + 1
  if v tier1 (some "the whole log\nline two") != some (.failed "the whole log\nline two") then bad := bad + 1
  if v tier1 none != some (.failed "Tier 1 (tests) fails on the rebased commits; nothing lands.") then bad := bad + 1
  if v conflict != some (.conflict "your commit(s) conflict with main in files that are not generated: same.txt.\nconflicted files: same.txt") then bad := bad + 1
  if v refused12 != some (.refused "the prepare hook failed") then bad := bad + 1
  if v refused12 none "hook said: no" != some (.refused "the prepare hook failed\nhook said: no") then bad := bad + 1
  if v held != some (.unavailable "HOLD in force: stop; not landing. land-direct --release lifts it.") then bad := bad + 1
  if v held none "stderr words" != some (.unavailable "HOLD in force: stop; not landing. land-direct --release lifts it.\nstderr words") then bad := bad + 1
  if v moved != some .moved then bad := bad + 1   -- a base that outran the lander's attempts is `moved`: validate again, nothing was judged wrong
  if p landed != some (.landed "d9a9ea5ce99b12516c44ff59c9a8325f357475b5") then bad := bad + 1
  if p moved != some .baseMoved then bad := bad + 1
  if p unvalidated != some (.refused "no validated commit 77db1fdf: only a commit that land-direct --validate returned can be pushed") then bad := bad + 1
  if p pushRefused "remote says no" != some (.refused "the push of a6beb99a45e9 to main was refused and main has not moved\nremote says no") then bad := bad + 1
  if p held != some (.refused "HOLD in force: stop; not landing. land-direct --release lifts it.") then bad := bad + 1
  pure bad

/-- A fake lander in a fresh directory: it prints `stdout` and exits `code`. -/
def withFake {α : Type} (stdout : String) (code : Nat) (act : String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/orch-lander-{← IO.monoNanosNow}"
  IO.FS.createDirAll s!"{dir}/.land"
  IO.FS.writeFile s!"{dir}/.land/stdout.txt" stdout
  IO.FS.writeFile s!"{dir}/.land/land-direct" s!"#!/bin/sh\ncat \"$(dirname \"$0\")/stdout.txt\"\nexit {code}\n"
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  let rx : IO.AccessRight := { read := true, execution := true }
  IO.setAccessRights s!"{dir}/.land/land-direct" { user := rwx, group := rx, other := rx }
  try act dir finally IO.FS.removeDirAll dir

/-- Events carry no equality (a reviewer's answer is an `Except`): compare them by their printed form. -/
def same (a b : Event) : Bool := toString (repr a) == toString (repr b)

def selfTest : IO UInt32 := do
  let mut bad := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[orchestrate-lander] {m}"
  -- the mapping against the real summaries
  let n := mappingFailures toValidate toPush
  if n != 0 then fail s!"the mapping fails {n} expectation(s)"; bad := bad + 1
  -- the suite can fail: a mapping that closes a held lander as a refusal, and one that treats a moved base as a refused push, are each caught
  let heldAsRefused (s : Summary) (log : Option String) (err : String) : ValidateResult := if s.result == .held then .refused "held" else toValidate s log err
  if mappingFailures heldAsRefused toPush == 0 then fail "a mapping that turns held into refused passes (the suite cannot fail)"; bad := bad + 1
  let movedAsRefused (s : Summary) (err : String) : PushResult := if s.result == .moved then .refused "moved" else toPush s err
  if mappingFailures toValidate movedAsRefused == 0 then fail "a mapping that turns a moved base into a refused push passes (the suite cannot fail)"; bad := bad + 1
  -- the process boundary
  let okConflict ← withFake (conflict ++ "\n") 11 fun dir => validatePort dir "c1"
  if !same okConflict (.validated (.conflict "your commit(s) conflict with main in files that are not generated: same.txt.\nconflicted files: same.txt")) then fail s!"a conflict through the process: {repr okConflict}"; bad := bad + 1
  let tmpLog := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/orch-lander-log-{← IO.monoNanosNow}"
  IO.FS.writeFile tmpLog "WHOLE LOG\nline two"
  let red ← withFake ((tier1.replace "@LOG@" tmpLog) ++ "\n") 13 fun dir => validatePort dir "c1"
  IO.FS.removeFile tmpLog
  if !same red (.validated (.failed "WHOLE LOG\nline two")) then fail s!"a red Tier 1 through the process: {repr red}"; bad := bad + 1
  let landedP ← withFake (landed ++ "\n") 0 fun dir => pushPort dir "d9a9ea5ce99b12516c44ff59c9a8325f357475b5"
  if !same landedP (.pushed (.landed "d9a9ea5ce99b12516c44ff59c9a8325f357475b5")) then fail s!"a landed push through the process: {repr landedP}"; bad := bad + 1
  for (what, out, code) in [("an exit code that disagrees with the summary", conflict ++ "\n", 0), ("no summary at all", "", 0), ("a last line that is not JSON", "it broke\n", 1),
      ("a result the lander does not document", "{\"sha\":null,\"commits\":null,\"tier1_seconds\":null,\"result\":\"banana\",\"exit\":1}\n", 1)] do
    let e ← withFake out code fun dir => validatePort dir "c1"
    match e with
    | .validated (.unavailable _) => pure ()
    | other => fail s!"{what}: wanted the lander unavailable, got {repr other}"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateLanderCheck
