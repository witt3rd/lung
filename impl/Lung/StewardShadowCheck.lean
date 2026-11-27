import Lung.StewardShadow
/-! # Offline roundtrip and refusal checks for `Lung.StewardShadow` (against a fake `psql`)

Checks that:
* `writeShadowProposal` and `writeStewardReport` pass all values via `-v` variables (never spliced into SQL) and emit the expected SQL.
* `readShadowProposals` and `readStewardReports` decode JSON rows back into typed `ShadowProposal` and `StewardReportRow` values.
* Unreachable store (`exit 2`), refused query (`exit 3`), and mismatched `actual_outcome`/`actual_at` are refused cleanly.
-/
namespace Lung.StewardShadowCheck
open LeanJson.Compat Lung.PoolQueue LungSpec.StewardShadow Lung.StewardShadow

private def has (s sub : String) : Bool := (s.splitOn sub).length > 1

private def withFake {α : Type} (out err : String) (code : Nat) (act : Conn → String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/steward-shadow-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/out" out
  IO.FS.writeFile s!"{dir}/err" err
  IO.FS.writeFile s!"{dir}/psql" s!"#!/bin/sh\nprintf '%s\\n' \"$@\" > {dir}/args\ncat > {dir}/stdin\ncat {dir}/out\ncat {dir}/err >&2\nexit {code}\n"
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
  try act { psql := #[s!"{dir}/psql"] } dir finally IO.FS.removeDirAll dir

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef (0 : Nat)
  let note (m : String) : IO Unit := do
    IO.eprintln s!"[steward-shadow-check] {m}"
    badR.modify (· + 1)

  -- 1. writeShadowProposal binds vars and sends insertProposalSql
  withFake "" "" 0 fun c d => do
    match ← writeShadowProposal c sampleProposal with
    | .ok () =>
      let args ← IO.FS.readFile s!"{d}/args"
      let sql ← IO.FS.readFile s!"{d}/stdin"
      unless has sql "insert into lung.steward_shadow_proposals" do
        note "writeShadowProposal did not emit insert into lung.steward_shadow_proposals"
      unless has args s!"wake_id={sampleProposal.wakeId}" && has args "wake_kind=outcome_wake" && has args "action_kind=submit" do
        note s!"writeShadowProposal missing expected -v args: {args}"
    | .error e => note s!"writeShadowProposal failed: {e}"

  -- 2. mismatched actual_outcome/actual_at refused before touching psql
  withFake "" "" 0 fun c d => do
    let badProp := { sampleProposal with actualOutcome := some (Json.mkObj []) }
    match ← writeShadowProposal c badProp with
    | .error _ =>
      if ← System.FilePath.pathExists s!"{d}/stdin" then
        note "mismatched actual_outcome/actual_at still invoked psql"
    | .ok () => note "mismatched actual_outcome/actual_at was accepted"

  -- 3. readShadowProposals decodes JSON line
  match encodeShadowProposal sampleProposal with
  | .error e => note s!"encodeShadowProposal failed: {e}"
  | .ok j =>
    withFake (j.compress ++ "\n") "" 0 fun c _ => do
      match ← readShadowProposals c sampleProposal.projectId with
      | .ok [p] => unless p == sampleProposal do note "readShadowProposals roundtrip mismatch"
      | .ok ps => note s!"readShadowProposals expected 1 row, got {ps.length}"
      | .error e => note s!"readShadowProposals failed: {e}"

  -- 4. writeStewardReport & readStewardReports roundtrip
  withFake "" "" 0 fun c d => do
    match ← writeStewardReport c sampleReport with
    | .ok () =>
      let sql ← IO.FS.readFile s!"{d}/stdin"
      unless has sql "insert into lung.steward_reports" do
        note "writeStewardReport did not emit insert into lung.steward_reports"
    | .error e => note s!"writeStewardReport failed: {e}"

  let rj := encodeStewardReport sampleReport
  withFake (rj.compress ++ "\n") "" 0 fun c _ => do
    match ← readStewardReports c sampleReport.projectId with
    | .ok [r] => unless r == sampleReport do note "readStewardReports roundtrip mismatch"
    | .ok rs => note s!"readStewardReports expected 1 row, got {rs.length}"
    | .error e => note s!"readStewardReports failed: {e}"

  -- 5. unreachable store (exit 2) and refused query (exit 3) fail closed
  withFake "" "down" 2 fun c _ => do
    match ← readShadowProposals c sampleProposal.projectId with
    | .error _ => pure ()
    | .ok _ => note "unreachable store did not fail"
  withFake "" "constraint" 3 fun c _ => do
    match ← writeStewardReport c sampleReport with
    | .error _ => pure ()
    | .ok () => note "refused query did not fail"

  let bad ← badR.get
  if bad == 0 then IO.println "steward-shadow conformance: ok"; return 0 else return 1

end Lung.StewardShadowCheck
