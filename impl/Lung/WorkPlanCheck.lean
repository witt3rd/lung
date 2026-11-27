import LeanJson.Compat
import LungSpec.JsonBridge
import LungSpec.WorkPlan
/-! # WorkPlan: the plan against the landed functions called one by one

`LungSpec.WorkPlan.plan` composes `WorkItem.decode`, `WorkProfile.profileOfClass`, `WorkPrompt.picoOfUsd`, `WorkBranch.pick`, `WorkEnv.agentEnv`, `WorkPrompt.prompt` and `WorkSpec.spec`. This suite is a differential
against the same composition written out by hand in the test (`byHand`, with the pieces called one by one and each field named), on a FIXED corpus of 14 (item, profile, class, facts) triples (items with and without
files, with trailing newlines, with unknown members, with unicode; profiles with a class fuse, a host fuse, a fuse written as a number, agent_env entries, prices, a window; facts with taken branches, a route, no session)
plus 4 refusal cases (an item that is not an object, an item without an intent, a profile without `calls_per_hour`, a fuse that is not an exact decimal), each compared with the typed refusal it must be.

Two mutants must be caught (the suite fails when they are not): a plan that takes the branch from the wrong id (the host name), and one that swallows an item refusal into a default item. Test code: not part of what
`lung-agent` executes. -/
namespace Lung.WorkPlanCheck
open LungSpec LungSpec.WorkPlan LeanJson.Compat

/-- One case: a name, the item, the profile, the routed class and the host's facts. -/
structure Case where
  /-- The name, for the report. -/
  name : String
  /-- The pool item. -/
  item : Json
  /-- The host profile. -/
  profile : Json
  /-- The routed class. -/
  cls : Option String
  /-- The host's facts. -/
  facts : Facts

/-- The facts of the corpus, with the three things the cases vary. -/
def facts (tid : String) (taken : List String) (session : Bool) (route : Option WorkEnv.Route) : Facts :=
  { taskId := tid, host := "/h/mesh.json", scratch := "/s/" ++ tid, workdir := "/w/" ++ tid, journal := "/s/" ++ tid ++ "/j.jsonl", lungBin := "/b/lung",
    landCmd := ".land/land-direct", agentCommand := ["bash", "-c", "run", "_", "/tools/lung", "900"], agentCwd := "/tools/lung", taken, session, route, deadlineMs := 1794000000000 }

/-- An item with the three required members and the named optional ones. -/
def item (intent doneWhen project : String) (more : List (String × Json)) : Json :=
  Json.mkObj ([("intent", Json.str intent), ("done_when", Json.str doneWhen), ("project", Json.str project)] ++ more)

/-- A profile with the required members, the host fuse and the named extras. -/
def profile (fuse : Json) (more : List (String × Json)) : Json :=
  Json.mkObj ([("model", Json.str "m1"), ("calls_per_hour", (60 : Nat)), ("verify_rounds", (6 : Nat)), ("orchestrate_fuse_usd", fuse)] ++ more)

/-- The profile with a class that has its own fuse. -/
def classed : Json :=
  profile (Json.str "5") [("classes", Json.mkObj [("deep", Json.mkObj [("fuse_usd", Json.str "7.5")]), ("plain", Json.mkObj [])])]

/-- A route for the cases. -/
def route1 : WorkEnv.Route := { model := "r-model", reasoning := some "high", cache := some "breakpoint" }

/-- The corpus the plan must reproduce exactly. -/
def cases : List Case :=
  [⟨"plain", item "fix it" "it builds" "lung" [], profile (Json.str "2") [], none, facts "t1" [] true none⟩,
   ⟨"taken-once", item "fix it" "it builds" "lung" [], profile (Json.str "2") [], none, facts "t1" ["agent/t1"] true none⟩,
   ⟨"taken-gap", item "fix it" "it builds" "lung" [], profile (Json.str "2") [], none, facts "t1" ["agent/t1-2", "agent/t1"] false none⟩,
   ⟨"taken-other-task", item "fix it" "it builds" "lung" [], profile (Json.str "2") [], none, facts "t1" ["agent/t2", "agent/t1-3"] true none⟩,
   ⟨"trailing-newlines", item "fix it\n\n" "it builds\n" "lung" [("files", Json.str "a.lean,b.lean\n")], profile (Json.str "2") [], none, facts "t3" [] true none⟩,
   ⟨"files-false", item "fix it" "done" "lung" [("files", Json.bool false)], profile (Json.str "2") [], none, facts "t4" [] true none⟩,
   ⟨"unknown-members", item "fix it" "done" "lung" [("class", Json.str "impl"), ("priority", (3 : Nat)), ("deps", Json.arr #[])], profile (Json.str "2") [], none, facts "t5" [] true none⟩,
   ⟨"unicode", item "héllo wörld ✓ 日本語" "ça marche" "lung" [], profile (Json.str "2") [], none, facts "t-é" [] true none⟩,
   ⟨"fuse-number", item "i" "d" "lung" [], profile (Json.num (JsonNumber.fromNat 3)) [], none, facts "t6" [] true none⟩,
   ⟨"fuse-fraction", item "i" "d" "lung" [], profile (Json.str "0.35") [], none, facts "t7" [] false none⟩,
   ⟨"class-fuse", item "i" "d" "lung" [("route_class", Json.str "deep")], classed, some "deep", facts "t8" [] true (some route1)⟩,
   ⟨"class-no-fuse", item "i" "d" "lung" [], classed, some "plain", facts "t9" [] true none⟩,
   ⟨"agent-env-prices-window", item "i" "d" "lung" [],
      profile (Json.str "2") [("window", (200000 : Nat)), ("usd_per_mtok_in", Json.str "0.5"), ("usd_per_mtok_cached", Json.str "0.05"), ("usd_per_mtok_out", Json.str "2"),
        ("agent_env", Json.mkObj [("LUNG_REASONING", Json.str "low"), ("LUNG_TASK_BIN", Json.str "/x"), ("other", Json.str "x")])],
      none, facts "t10" ["agent/t10"] true none⟩,
   ⟨"route-no-session", item "i" "d" "lung" [("route_reasoning", Json.str "high")], profile (Json.str "2") [], none, facts "t11" [] false (some { model := "r2" })⟩]

/-- The refusal cases: an item that is not an object, one without an intent, a profile without `calls_per_hour`, a fuse that is not an exact decimal; each with the refusal it must be. -/
def refusals : List (Case × Refusal) :=
  [(⟨"item-not-object", Json.str "x", profile (Json.str "2") [], none, facts "r1" [] true none⟩, .item .notObject),
   (⟨"item-no-intent", Json.mkObj [("done_when", Json.str "d"), ("project", Json.str "lung")], profile (Json.str "2") [], none, facts "r2" [] true none⟩, .item (.missing "intent")),
   (⟨"profile-no-calls", item "i" "d" "lung" [], Json.mkObj [("model", Json.str "m"), ("verify_rounds", (6 : Nat)), ("orchestrate_fuse_usd", Json.str "2")], none, facts "r3" [] true none⟩,
      .profile (.missing "calls_per_hour")),
   (⟨"fuse-exponent", item "i" "d" "lung" [], profile (Json.str "1e3") [], none, facts "r4" [] true none⟩, .fuse "1e3")]

/-- The composition written out by hand, each landed function called on its own. The branch's id and the item's decoder are open, so the mutants are two instances of it. -/
def byHand (branchId : Facts → String) (decode : Lean.Json → Except WorkItem.Refusal WorkItem.Item) (c : Case) : Except Refusal Plan :=
  match decode (JsonBridge.toLean c.item) with
  | .error r => .error (.item r)
  | .ok it =>
    match WorkProfile.profileOfClass (JsonBridge.toLean c.profile) c.cls with
    | .error r => .error (.profile r)
    | .ok pr =>
      match WorkPrompt.picoOfUsd pr.fuseUsd with
      | none => .error (.fuse pr.fuseUsd)
      | some pico =>
        let f := c.facts
        let envIn : WorkEnv.Input :=
          { profile := pr, tid := f.taskId, mesh := f.host, scratch := f.scratch, session := f.session, orchestrated := true, route := f.route }
        let env := WorkEnv.agentEnv envIn
        let pr' := WorkPrompt.prompt it.intent it.doneWhen it.files
        let sp : WorkSpec.Plan :=
          { fusePico := pico, deadlineMs := f.deadlineMs, workdir := f.workdir, journal := f.journal, scratch := f.scratch, taskId := f.taskId, prompt := pr',
            landCmd := f.landCmd, agentCommand := f.agentCommand, agentCwd := f.agentCwd, agentEnv := env.map (fun kv => (kv.1, some kv.2)) }
        .ok { branch := WorkBranch.pick f.taken (branchId f), env, prompt := pr', spec := JsonBridge.ofLean (WorkSpec.spec sp) }

/-- The honest by-hand plan: the branch is `agent/<id>` and the item is `WorkItem.decode`. -/
def hand : Case → Except Refusal Plan := byHand (fun f => "agent/" ++ f.taskId) WorkItem.decode

/-- The mutant that takes the branch from the wrong id (the host name). -/
def mutantWrongId : Case → Except Refusal Plan := byHand (fun f => "agent/" ++ f.host) WorkItem.decode

/-- The item a swallowing mutant puts in place of a default item. -/
def defaultItem : WorkItem.Item := ⟨"", "", none, "lung", none, none, none⟩

/-- The mutant that swallows an item refusal into a default item. -/
def mutantSwallow : Case → Except Refusal Plan :=
  byHand (fun f => "agent/" ++ f.taskId) (fun j => match WorkItem.decode j with | .error _ => .ok defaultItem | .ok i => .ok i)

/-- How a plan is compared: its branch, environment, prompt and spec as sorted compact JSON. -/
def show' : Except Refusal Plan → String
  | .error r => "refused " ++ toString (repr r)
  | .ok p => s!"branch {p.branch}\nenv {repr p.env}\nprompt {repr p.prompt}\nspec {p.spec.compress}"

/-- The cases on which a candidate differs from the plan function under test. -/
def differs (cand : Case → Except Refusal Plan) (cs : List Case) : List String :=
  cs.filterMap fun c =>
    let got := show' (plan c.item c.profile c.cls c.facts)
    let want := show' (cand c)
    if got == want then none else some s!"{c.name}:\n  plan   {got}\n  by hand {want}"

def selfTest : IO UInt32 := do
  let mut bad := 0
  if cases.length < 12 then IO.eprintln s!"[work-plan] {cases.length} cases: fewer than 12"; bad := bad + 1
  if refusals.length < 4 then IO.eprintln s!"[work-plan] {refusals.length} refusal cases: fewer than 4"; bad := bad + 1
  for d in differs hand cases do IO.eprintln s!"[work-plan] {d}"; bad := bad + 1
  -- every corpus case must answer a plan (a corpus of refusals would prove nothing about the composition)
  for c in cases do
    match plan c.item c.profile c.cls c.facts with
    | .ok _ => pure ()
    | .error r => IO.eprintln s!"[work-plan] {c.name}: refused {repr r}"; bad := bad + 1
  -- the same inputs give the same plan
  for c in cases do
    if show' (plan c.item c.profile c.cls c.facts) != show' (plan c.item c.profile c.cls c.facts) then
      IO.eprintln s!"[work-plan] {c.name}: two runs differ"; bad := bad + 1
  -- the refusals are the typed ones, and the by-hand composition refuses alike
  for (c, r) in refusals do
    match plan c.item c.profile c.cls c.facts with
    | .error r' => if r' != r then IO.eprintln s!"[work-plan] {c.name}: refused {repr r'}, wanted {repr r}"; bad := bad + 1
    | .ok _ => IO.eprintln s!"[work-plan] {c.name}: a plan, wanted {repr r}"; bad := bad + 1
    for d in differs hand [c] do IO.eprintln s!"[work-plan] {d}"; bad := bad + 1
  -- the suite can fail: the two mutants must be caught
  if (differs mutantWrongId cases).isEmpty then
    IO.eprintln "[work-plan] a plan whose branch comes from the wrong id passes (the suite cannot fail)"; bad := bad + 1
  if (differs mutantSwallow (refusals.map (·.1))).isEmpty then
    IO.eprintln "[work-plan] a plan that swallows an item refusal into a default passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.WorkPlanCheck
