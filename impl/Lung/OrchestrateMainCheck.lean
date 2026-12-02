import LeanJson.Compat
import Lung.OrchestrateMain
import Lung.OrchestrateWorkspaceCheck
/-! # The entry point's run spec, and the entry point itself on a task that cannot start

The spec decodes, and every way it can be wrong is refused by name (a missing field, an environment value that is neither a string nor null, a command that is not a list of strings): never defaulted. `main` on a
spec whose worktree does not exist drives the real machine through its real ports (no network, no money): the machine closes the task, asks for cleanup and reports, and the trace records each of the three steps.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.OrchestrateMainCheck
open LeanJson.Compat Lung.OrchestrateMain Lung.OrchestrateWorkspaceCheck

def good (workdir : String) (scratch : String) : Json :=
  Json.mkObj [("fuse", 5000000000000), ("reviewers", Json.arr #[]), ("deadlineMs", Json.null), ("workdir", workdir), ("journal", s!"{scratch}/j"), ("scratch", scratch),
    ("taskId", "t-1"), ("prompt", "do it"), ("lander", Json.arr #["mise", "exec", "--", ".land/land-direct"]),
    ("agent", Json.mkObj [("command", Json.arr #["bash", "-c", "true"]), ("cwd", "/"), ("session", true), ("env", Json.mkObj [("A", "1"), ("B", Json.null)])])]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[orchestrate-main] {m}"
  -- decoding
  match RunSpec.ofJson (good "/w" "/s") with
  | .error e => fail s!"a good spec did not decode: {e}"; bad := bad + 1
  | .ok s =>
    if s.cfg.fuse != 5000000000000 || s.agent.taskId != "t-1" || s.lander != #["mise", "exec", "--", ".land/land-direct"] || s.agent.env != #[("A", some "1"), ("B", none)] || s.agent.command != #["bash", "-c", "true"] || s.deadlineMs.isSome then
      fail "a good spec decoded to the wrong values"; bad := bad + 1
  let drop (k : String) (j : Json) : Json := match j with | .obj o => Json.mkObj (o.toList.filter (·.1 ≠ k)) | x => x
  for k in ["fuse", "reviewers", "lander", "workdir", "journal", "scratch", "taskId", "prompt", "agent"] do
    if (RunSpec.ofJson (drop k (good "/w" "/s"))).toOption.isSome then fail s!"a spec with no {k} decoded"; bad := bad + 1
  let badEnv := (good "/w" "/s").setObjVal! "agent" (Json.mkObj [("command", Json.arr #["x"]), ("cwd", "/"), ("session", true), ("env", Json.mkObj [("A", (3 : Nat))])])
  if (RunSpec.ofJson badEnv).toOption.isSome then fail "an environment value that is a number decoded"; bad := bad + 1
  -- main on a worktree that does not exist: prepare fails, the machine cleans up and reports; the trace has the three steps
  let tmp := (← IO.FS.createTempDir).toString
  try
    let scratch := s!"{tmp}/scratch"
    IO.FS.writeFile s!"{tmp}/spec.json" (good s!"{tmp}/no-worktree" scratch).compress
    let rc ← Lung.OrchestrateMain.main [s!"{tmp}/spec.json"]
    if rc != 0 then fail s!"main exited {rc}"; bad := bad + 1
    let trace ← (IO.FS.readFile s!"{scratch}/trace.jsonl") <|> pure ""
    let lines := (trace.splitOn "\n").filter (· ≠ "")
    unless lines.length == 3 && has trace "preparedFailed" && has trace "cleaned" do fail s!"the trace of a task that could not start is not prepare, cleanup, report: {trace}"; bad := bad + 1
    if (← Lung.OrchestrateMain.main []) != 2 || (← Lung.OrchestrateMain.main [s!"{tmp}/nope.json"]).toNat == 0 then fail "main accepted no spec, or a missing file"; bad := bad + 1
    -- CloudLander wiring: off when LUNG_BROKER_URL or LUNG_LAND_REPO is unset/blank; selected when both are set
    match RunSpec.ofJson (good s!"{tmp}/wt" scratch) with
    | .error e => fail s!"cloudLander fixture failed to decode: {e}"; bad := bad + 1
    | .ok sp =>
      let noEnv : String → Option String := fun _ => none
      if (cloudLanderConfigOfEnv noEnv sp).isSome then
        fail "cloudLanderConfigOfEnv must be none when LUNG_BROKER_URL/LUNG_LAND_REPO are unset"; bad := bad + 1
      let onlyBroker : String → Option String
        | "LUNG_BROKER_URL" => some "http://127.0.0.1:8787"
        | _ => none
      if (cloudLanderConfigOfEnv onlyBroker sp).isSome then
        fail "cloudLanderConfigOfEnv must be none when LUNG_LAND_REPO is unset"; bad := bad + 1
      let cloudEnv : String → Option String
        | "LUNG_BROKER_URL" => some "http://127.0.0.1:8787/"
        | "LUNG_LAND_REPO" => some "org/repo-a"
        | "LUNG_LAND_APP_ID" => some "12345"
        | "LUNG_LAND_INSTALLATION_ID" => some "67890"
        | "LUNG_LAND_PEM_REF" => some "secrets-store:forge-app-pem"
        | "LUNG_LAND_BOT_IDENTITY" => some "forge-lander[bot]"
        | "LUNG_LAND_BOT_EMAIL" => some "lander@example.invalid"
        | "LUNG_PROJECT" => some "proj-a"
        | "LUNG_RUN_ID" => some "run-42"
        | _ => none
      match cloudLanderConfigOfEnv cloudEnv sp with
      | none => fail "cloudLanderConfigOfEnv returned none when broker and repo were set"; bad := bad + 1
      | some cfg =>
        unless cfg.appConfig.brokerEndpoint == "http://127.0.0.1:8787/" &&
            cfg.repo == "org/repo-a" &&
            cfg.appConfig.appId == "12345" &&
            cfg.appConfig.installationId == "67890" &&
            cfg.appConfig.pemSecretRef == "secrets-store:forge-app-pem" &&
            cfg.appConfig.botIdentity == "forge-lander[bot]" &&
            cfg.botEmail == "lander@example.invalid" &&
            cfg.project == "proj-a" &&
            cfg.runId == "run-42" &&
            cfg.command == sp.lander &&
            cfg.tokenEnvVar == "LUNG_LAND_TOKEN" &&
            cfg.bearerEnvVar == "LUNG_BROKER_TOKEN" do
          fail s!"cloudLanderConfigOfEnv decoded unexpected config: {repr cfg}"; bad := bad + 1
        -- Exercise portsOf with cloudLander = some cfg: validate strips push tokens without calling broker; push fails closed without bearer
        let trace ← IO.FS.Handle.mk s!"{scratch}/cloud-trace.jsonl" .append
        let prev ← IO.mkRef 0
        let rounds ← IO.mkRef 0
        let commit ← IO.mkRef none
        IO.FS.createDirAll s!"{tmp}/wt"
        let fakeLander := s!"{tmp}/fake-lander.sh"
        IO.FS.writeFile fakeLander "#!/bin/sh
echo '{\"sha\":\"abc123\",\"commits\":1,\"tier1_seconds\":0,\"result\":\"validated\",\"exit\":0}'
"
        let rwx : IO.AccessRight := { read := true, write := true, execution := true }
        IO.setAccessRights fakeLander { user := rwx, group := rwx, other := rwx }
        let cfgWithFake := { cfg with command := #[fakeLander], bearerEnvVar := "LUNG_MISSING_CLOUD_BEARER_TEST" }
        let ports ← portsOf sp prev rounds commit trace (some cfgWithFake)
        let evVal ← ports.validate "deadbeef"
        match evVal with
        | .validated (.passed "abc123") => pure ()
        | other => fail s!"portsOf.validate with CloudLander expected passed abc123, got {repr other}"; bad := bad + 1
        let evPush ← ports.push "abc123"
        match evPush with
        | .pushed (.refused _) => pure ()
        | other => fail s!"portsOf.push with missing bearer expected pushed refused, got {repr other}"; bad := bad + 1
  catch e => fail s!"threw: {e}"; bad := bad + 1
  IO.FS.removeDirAll tmp
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateMainCheck
