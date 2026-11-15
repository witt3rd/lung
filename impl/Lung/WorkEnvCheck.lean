import LungSpec.WorkEnv
/-! # WorkEnv: the spec's environment against the bash `pool/claim` builds

`pool/claim` builds the agent's environment in shell: `aenv=(...)` after the comment "TWO environments (S1 finding)", the router's members, the class's cache word, the
session switch and the fuse members, up to `launch="env ${aenv[*]}$ltail"`. This suite compares `LungSpec.WorkEnv.agentEnv` with a bash replica of exactly that assignment
sequence (minus the two pieces decision 0043 deletes: the "budget follows the route" block and the mock worker's members), on a fixed corpus of inputs covering route
none/some, session on/off, orchestrated on/off, window none/some, agent_env entries admitted / rejected by the pattern / naming a harness LUNG_TASK_ key, cache words
breakpoint / another / none, and prices present/absent.

The bash script prints KEY=VALUE per assignment, in order, so the comparison is byte for byte on what `env` would receive. ONE difference is intended and is expected: a profile
entry naming LUNG_TASK_X is DROPPED by the spec's filter and KEPT by the shell's `^LUNG_[A-Z_]+$` (the latent bug decision 0043's slice 2 closes); that fixture carries its
expected difference explicitly. Two mutants must be caught by this suite (it fails when they are not): route members appended BEFORE the profile's model, and the fuse members
emitted when the run is not orchestrated. Test code: not part of what `lung-agent` executes. -/
namespace Lung.WorkEnvCheck
open LungSpec.WorkEnv

/-- One case: a name, the spec's input, the switches the shell reads, and whether a deliberate difference is expected. -/
structure Case where
  /-- The name, for the report. -/
  name : String
  /-- The input the spec reads. -/
  input : Input
  /-- `true` when the spec is expected to drop a member the shell keeps (the LUNG_TASK_ fixture). -/
  intendedDiff : Bool

/-- The bash replica of the claim's assignment sequence, minus the deleted pieces: prints KEY=VALUE per assignment. It reads its arguments and the environment the suite sets. -/
def bashScript : String := "aenv=(LUNG_POOL=pool LUNG_INSTANCE=\"$tid\" LUNG_MESH=\"$meshh\" PYTHONDONTWRITEBYTECODE=1 LUNG_HOME=\"$scratch/home\" LUNG_PY_STATE=\"$scratch/state\" LUNG_MAX_TASKS=1 LUNG_CALLS_PER_HOUR=\"$calls\" LUNG_VERIFY_ROUNDS=\"$rounds\")
[ -z \"$window\" ] || aenv+=(LUNG_WINDOW=\"$window\")
while IFS= read -r line; do k=${line%%=*}; [[ $k =~ ^LUNG_[A-Z_]+$ ]] || continue; aenv+=(\"$line\"); done <<< \"$agentenv\"
aenv+=(LUNG_MODEL=\"$modele\")
if [ \"$route_on\" = 1 ]; then
  aenv+=(LUNG_MODEL=\"$rmodel\")
  [ -z \"$rreason\" ] || aenv+=(LUNG_REASONING=\"$rreason\")
  case \"${rcach:-}\" in \"\") : ;; breakpoint) aenv+=(LUNG_CACHE=\"$rcach\") ;; *) : ;; esac
fi
[ \"$ses\" != 1 ] || aenv+=(LUNG_SESSION=1)
[ \"$orch\" != 1 ] || { aenv+=(LUNG_SPEND=1 LUNG_ALLOWANCE_USD=\"$fuse\" LUNG_FUSE_USD=\"$fuse\"); [ -z \"$pin\" ] || aenv+=(LUNG_PRICE_IN=\"$pin\"); [ -z \"$pcached\" ] || aenv+=(LUNG_PRICE_CACHED=\"$pcached\"); [ -z \"$pout\" ] || aenv+=(LUNG_PRICE_OUT=\"$pout\"); }
for m in \"${aenv[@]}\"; do printf '%s\n' \"$m\"; done
"

/-- The spec's environment as KEY=VALUE lines, in the spec's order (a later assignment of a key wins, as `env` reads it). -/
def render (env : List (String × String)) : String :=
  String.intercalate "
" (env.map (fun kv => kv.1 ++ "=" ++ kv.2))

/-- The environment the bash replica reads: the switches and the profile's members as the shell has them (a switch is `1`, else a word that is not `1`). -/
def shellEnv (c : Case) : Array (String × Option String) :=
  let p := c.input.profile
  let r := c.input.route.getD { model := "", reasoning := none, cache := none }
  let envvars := p.agentEnv.map (fun kv => kv.1 ++ "=" ++ kv.2)
  #[("tid", c.input.tid), ("meshh", c.input.mesh), ("scratch", c.input.scratch),
    ("calls", toString p.callsPerHour), ("rounds", toString p.verifyRounds),
    ("window", (p.window.map toString).getD ""), ("modele", p.model),
    ("agentenv", String.intercalate "
" envvars),
    ("route_on", if c.input.route.isSome then "1" else "0"), ("rmodel", r.model),
    ("rreason", r.reasoning.getD ""), ("rcach", r.cache.getD ""),
    ("ses", if c.input.session then "1" else "0"), ("orch", if c.input.orchestrated then "1" else "0"),
    ("fuse", p.fuseUsd), ("pin", p.priceIn.getD ""), ("pcached", p.priceCached.getD ""), ("pout", p.priceOut.getD "")]

/-- Run the bash replica for a case. -/
def bashRuns (c : Case) : IO (List String) := do
  let o ← IO.Process.output { cmd := "bash", args := #["-c", bashScript], env := shellEnv c }
  if o.exitCode != 0 then throw (IO.userError s!"bash failed on {c.name}: {o.stderr}")
  pure ((o.stdout.splitOn "\n").filter (fun l => !l.isEmpty))

/-- The profiles of the corpus. -/
def profileOf : String × Profile → Profile := fun p => p.2

/-- The corpus: the combinations the decision names. -/
def profiles : List (String × Profile) :=
  [("plain", { model := "p-model", callsPerHour := 60, verifyRounds := 6 }),
   ("window", { model := "p-model", callsPerHour := 120, verifyRounds := 3, window := some 200000 }),
   ("env-admitted", { model := "p-model", callsPerHour := 60, verifyRounds := 6,
                      agentEnv := [("LUNG_REASONING", "high"), ("LUNG_EXCERPT_BYTES", "4096"), ("NOT_A_LUNG_KEY", "x")] }),
   ("env-task", { model := "p-model", callsPerHour := 60, verifyRounds := 6,
                  agentEnv := [("LUNG_TASK_OUTCOME", "1"), ("LUNG_REASONING", "low")] }),
   ("fuse-prices", { model := "p-model", callsPerHour := 60, verifyRounds := 6, fuseUsd := "2.50",
                     priceIn := some "0.27", priceCached := some "0.07", priceOut := some "1.10" }),
   ("fuse-only", { model := "p-model", callsPerHour := 60, verifyRounds := 6, fuseUsd := "5" })]

def profileAt (n : String) : Profile :=
  (profiles.find? (fun p => p.1 == n)).map (fun p => p.2) |>.getD { model := "p-model", callsPerHour := 60, verifyRounds := 6 }

/-- One case per combination the decision names (route none/some, session on/off, orchestrated on/off, window none/some, admitted/rejected/task agent_env entries, cache words, prices). -/
def cases : List Case :=
  [⟨"plain", { profile := profileAt "plain", tid := "item-1", mesh := "/m/mesh.json", scratch := "/s/x", session := false, orchestrated := false }, false⟩,
   ⟨"session", { profile := profileAt "plain", tid := "item-1", mesh := "/m/mesh.json", scratch := "/s/x", session := true, orchestrated := false }, false⟩,
   ⟨"orchestrated", { profile := profileAt "fuse-prices", tid := "item-2", mesh := "/m/mesh.json", scratch := "/s/y", session := false, orchestrated := true }, false⟩,
   ⟨"session-orchestrated", { profile := profileAt "fuse-only", tid := "item-3", mesh := "/m/mesh.json", scratch := "/s/z", session := true, orchestrated := true }, false⟩,
   ⟨"window", { profile := profileAt "window", tid := "item-4", mesh := "/m/mesh.json", scratch := "/s/w", session := false, orchestrated := false }, false⟩,
   ⟨"env-admitted", { profile := profileAt "env-admitted", tid := "item-5", mesh := "/m/mesh.json", scratch := "/s/v", session := false, orchestrated := false }, false⟩,
   ⟨"env-task", { profile := profileAt "env-task", tid := "item-6", mesh := "/m/mesh.json", scratch := "/s/u", session := false, orchestrated := false }, true⟩,
   ⟨"route-breakpoint", { profile := profileAt "plain", tid := "item-8", mesh := "/m/mesh.json", scratch := "/s/s", session := false, orchestrated := false,
                          route := some { model := "r-model", reasoning := some "high", cache := some "breakpoint" } }, false⟩,
   ⟨"route-othercache", { profile := profileAt "plain", tid := "item-9", mesh := "/m/mesh.json", scratch := "/s/r", session := false, orchestrated := false,
                          route := some { model := "r-model", reasoning := some "low", cache := some "on" } }, false⟩,
   ⟨"route-nocache", { profile := profileAt "plain", tid := "item-10", mesh := "/m/mesh.json", scratch := "/s/q", session := false, orchestrated := false,
                       route := some { model := "r-model", reasoning := none, cache := none } }, false⟩,
   ⟨"route-session-fuse", { profile := profileAt "fuse-prices", tid := "item-11", mesh := "/m/mesh.json", scratch := "/s/p", session := true, orchestrated := true,
                            route := some { model := "r-model", reasoning := some "medium", cache := some "breakpoint" } }, false⟩,
   ⟨"route-window", { profile := profileAt "window", tid := "item-12", mesh := "/m/mesh.json", scratch := "/s/o", session := false, orchestrated := false,
                      route := some { model := "r-model", reasoning := some "high", cache := none } }, false⟩,
   ⟨"route-prices-no-reasoning", { profile := profileAt "fuse-prices", tid := "item-13", mesh := "/m/mesh.json", scratch := "/s/n", session := false, orchestrated := true,
                                   route := some { model := "r-model", reasoning := none, cache := some "breakpoint" } }, false⟩]

/-- A variant of the spec that appends the route's members BEFORE the profile's model: the mutant the suite must catch. -/
def mutantRouteBefore (i : Input) : List (String × String) :=
  baseHead i ++ windowMembers i.profile ++ agentEnvOf i.profile ++ (match i.route with | some r => routeMembers r | none => []) ++
    [("LUNG_MODEL", i.profile.model)] ++ sessionMembers i.session ++ (if i.orchestrated then fuseMembers i else [])

/-- A variant that emits the fuse members whether or not the run is orchestrated: the second mutant. -/
def mutantAlwaysFuse (i : Input) : List (String × String) :=
  baseHead i ++ windowMembers i.profile ++ agentEnvOf i.profile ++ [("LUNG_MODEL", i.profile.model)] ++
    (match i.route with | some r => routeMembers r | none => []) ++ sessionMembers i.session ++ fuseMembers i

/-- Compare the spec (and a variant) with bash on one case: the disagreements, and whether a deliberate difference was seen. -/
def check (f : Input → List (String × String)) (c : Case) : IO (List String) := do
  let want ← bashRuns c
  let got := (render (f c.input)).splitOn "
" |>.filter (fun l => !l.isEmpty)
  if got == want then pure []
  else
    let missing := want.filter (fun w => !got.contains w)
    let extra := got.filter (fun g => !want.contains g)
    pure [s!"{c.name}: bash only {missing}, spec only {extra}"]

/-- The corpus the spec must reproduce exactly (every case but the intended difference). -/
def exactCases : List Case := cases.filter (fun c => !c.intendedDiff)

/-- The one intended difference, stated: the shell keeps the profile entry that names a harness key, and the spec drops it. -/
def intendedDifference : IO (List String) := do
  let c := cases.find? (fun c => c.intendedDiff) |>.getD ⟨"none", { profile := profileAt "plain", tid := "t", mesh := "m", scratch := "s", session := false, orchestrated := false }, true⟩
  let want ← bashRuns c
  let got := (render (agentEnv c.input)).splitOn "
" |>.filter (fun l => !l.isEmpty)
  let dropped := want.filter (fun w => w.startsWith "LUNG_TASK_")
  if dropped == ["LUNG_TASK_OUTCOME=1"] && !got.contains "LUNG_TASK_OUTCOME=1" then pure []
  else pure [s!"{c.name}: the intended LUNG_TASK_ difference is not exactly one dropped member (bash {want}, spec {got})"]

def selfTest : IO UInt32 := do
  let mut bad := 0
  if exactCases.length < 12 then IO.eprintln s!"[work-env] {exactCases.length} exact cases: fewer than 12"; bad := bad + 1
  for c in exactCases do
    for d in (← check agentEnv c) do IO.eprintln s!"[work-env] {d}"; bad := bad + 1
  for d in (← intendedDifference) do IO.eprintln s!"[work-env] {d}"; bad := bad + 1
  -- the suite can fail: the two mutants must be caught
  let mut caughtRoute := false
  let mut caughtFuse := false
  for c in exactCases do
    let d1 ← check mutantRouteBefore c
    let d2 ← check mutantAlwaysFuse c
    if !d1.isEmpty then caughtRoute := true
    if c.input.route.isSome && !c.input.orchestrated && !d2.isEmpty then caughtFuse := true
  if !caughtRoute then IO.eprintln "[work-env] a spec that appends the route before the profile's model passes (the suite cannot fail)"; bad := bad + 1
  if !caughtFuse then IO.eprintln "[work-env] a spec that emits the fuse members when not orchestrated passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.WorkEnvCheck
