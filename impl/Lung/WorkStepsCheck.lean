import LungSpec.WorkSteps
import LungSpec.ProviderProfile
import LungSpec.ProviderResolve
/-! # WorkStepsCheck: conformance checks for `WorkSteps.resolveFromProfile` (slice 3a)

Verifies that `LungSpec.WorkSteps.resolveFromProfile` matches `LungSpec.ProviderResolve.resolve`
across primary (`login`), failover (`scope`), and default-class (`none` -> `routeDefault`)
resolutions, emits the expected credential env vars (`LUNG_PROVIDER`, `LUNG_OAUTH_DIR`,
`LUNG_CREDENTIAL_FILE`), and fails closed on missing class, missing DB profile, and
unreachable DB. Test code: not part of what `lung-agent` executes. -/
namespace Lung.WorkStepsCheck
open LungSpec LungSpec.WorkSteps

private def scopeExact : String → Option (List String)
  | "openrouter-dev-work" => some ["OPENROUTER_API_KEY"]
  | _ => none

private def healthyObs : String → ProviderFailover.ProviderObs
  | _ => ⟨none, .ok⟩

private def primaryRefusedObs : String → ProviderFailover.ProviderObs
  | "copilot-sub" => ⟨some .refused, .ok⟩
  | _ => ⟨none, .ok⟩

private def profileFromW : Except String ProviderProfile.ProviderProfile :=
  (ProviderProfile.decode ProviderProfile.wLungJson).mapError (fun r => toString (repr r))

def selfTest : IO UInt32 := do
  let mut bad := 0
  let prof ← match profileFromW with
    | .error e => IO.eprintln s!"[work-steps] decode wLungJson failed: {e}"; return 1
    | .ok p => pure p
  -- Normalize provider ref/cred names to match `HostCredentials.ownerHost`
  let host : HostCredentials.HostFacts :=
    { repos := ["lung", "vbm"]
      defaultLauncher := some ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"]
      credentials :=
        [ ⟨"lung-copilot", "lung", .login "/var/lib/lung/copilot-oauth"⟩
        , ⟨"dev_work", "lung",
            .scope ["doppler", "run", "-p", "fleet", "-c", "dev_work", "--"]
                   ["doppler", "secrets", "names", "-p", "fleet", "-c", "dev_work"]⟩ ] }
  let sn : String → Option (List String) := fun r => if r == "dev_work" then some ["OPENROUTER_API_KEY"] else none
  -- 1. Primary login route resolves and matches ProviderResolve
  match resolveFromProfile "lung" (.ok (some prof)) (some "fast") .low host healthyObs sn with
  | .ok (some rr) =>
    if rr.cls != "fast" || rr.route.model != "copilot:gemini-4-hydrogen" then
      IO.eprintln s!"[work-steps] unexpected primary route: {repr rr.route}"; bad := bad + 1
    if rr.credEnv != [("LUNG_PROVIDER", "copilot"), ("LUNG_OAUTH_DIR", "/var/lib/lung/copilot-oauth")] then
      IO.eprintln s!"[work-steps] unexpected primary credEnv: {repr rr.credEnv}"; bad := bad + 1
    match projectForClass prof "fast" .low with
    | none => IO.eprintln "[work-steps] projectForClass fast returned none"; bad := bad + 1
    | some pp =>
      if ProviderResolve.resolve "lung" (some (.ok pp)) host healthyObs sn != .use rr.resolved then
        IO.eprintln "[work-steps] primary did not match ProviderResolve.resolve"; bad := bad + 1
  | other => IO.eprintln s!"[work-steps] primary failed: {repr other}"; bad := bad + 1
  -- 2. Default class (`none`) resolves to `routeDefault` ("everyday")
  match resolveFromProfile "lung" (.ok (some prof)) none .low host healthyObs sn with
  | .ok (some rr) =>
    if rr.cls != "everyday" then
      IO.eprintln s!"[work-steps] default class was {rr.cls}, want everyday"; bad := bad + 1
  | other => IO.eprintln s!"[work-steps] default class failed: {repr other}"; bad := bad + 1
  -- 3. Failover to scope backend matches ProviderResolve and omits LUNG_OAUTH_DIR
  let failObs : String → ProviderFailover.ProviderObs := fun r =>
    if r == "copilot-primary" then ⟨some .refused, .ok⟩ else ⟨none, .ok⟩
  match resolveFromProfile "lung" (.ok (some prof)) (some "frontier") .low host failObs sn with
  | .ok (some rr) =>
    if rr.route.model != "google/gemini-4-hydrogen" then
      IO.eprintln s!"[work-steps] failover model was {rr.route.model}"; bad := bad + 1
    if rr.credEnv != [("LUNG_PROVIDER", "openrouter")] then
      IO.eprintln s!"[work-steps] failover credEnv was {repr rr.credEnv}"; bad := bad + 1
    match projectForClass prof "frontier" .low with
    | none => IO.eprintln "[work-steps] projectForClass frontier returned none"; bad := bad + 1
    | some pp =>
      if ProviderResolve.resolve "lung" (some (.ok pp)) host failObs sn != .use rr.resolved then
        IO.eprintln "[work-steps] failover did not match ProviderResolve.resolve"; bad := bad + 1
  | other => IO.eprintln s!"[work-steps] failover failed: {repr other}"; bad := bad + 1
  -- 4. Missing class fails closed
  match resolveFromProfile "lung" (.ok (some prof)) (some "nonexistent") .low host healthyObs sn with
  | .error _ => pure ()
  | other => IO.eprintln s!"[work-steps] missing class did not fail closed: {repr other}"; bad := bad + 1
  -- 5. Unreachable DB fails closed
  match resolveFromProfile "lung" (.error "db unreachable") (some "fast") .low host healthyObs sn with
  | .error _ => pure ()
  | other => IO.eprintln s!"[work-steps] unreachable DB did not fail closed: {repr other}"; bad := bad + 1
  -- 6. Missing DB profile (`none`) returns `.ok none`
  match resolveFromProfile "lung" (.ok none) (some "fast") .low host healthyObs sn with
  | .ok none => pure ()
  | other => IO.eprintln s!"[work-steps] missing DB profile returned {repr other}"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.WorkStepsCheck
