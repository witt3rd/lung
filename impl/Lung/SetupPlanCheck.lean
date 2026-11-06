import LungSpec
/-! # The role's plan and the recovery's words, byte for byte (the plan-record design: `LungSpec.RoleSetup`, `LungSpec.RecoverPlan`)

The proofs say a process builds one role and a settled recovery exits 0. They do not say the directories, the defaults and the words are what `Roles.setupFor`
and `CoreMain.recover` computed before the plans existed. This suite writes those out the way the handlers did (`old*`, the oracle: the `getD`s and the path split
as they stood in `setupFor`) and compares them with the spec's over environments that matter, and pins the recovery's lines against literals. Test code: not part of
what `lung-agent` executes. -/
namespace Lung.SetupPlanCheck
open LungSpec LungSpec.System LungSpec.RoleSetup
open LungSpec.CliPlan (Output)
open LungSpec.RecoverPlan (handleOf failedSay replayedSay endSay)

/-! ### the old code (the oracle) -/

def oldNat (v : Option String) (d : Nat) : Nat := (v.bind String.toNat?).getD d

def oldPaths (v : Option String) : List String := (v.getD "").splitOn ":" |>.filter (· != "")

def oldProtect (work : String) (p : String) : String := (System.FilePath.mk work / p).toString

def oldChief (g : String → Option String) (cwd : String) : ChiefSetup :=
  let home := (g "HOME").getD "."
  let project := oldNat (g "LUNG_PROJECT") 1
  { dir := (g "LUNG_CHIEF_DIR").getD (home ++ s!"/.lung/chief/{project}"), repo := (g "LUNG_REPO").getD cwd, project, maxItems := oldNat (g "LUNG_MAX_ITEMS") 8 }

def oldSteward (g : String → Option String) (cwd : String) : StewardSetup :=
  let home := (g "HOME").getD "."
  let project := oldNat (g "LUNG_PROJECT") 1
  { dir := (g "LUNG_FLEET_DIR").getD (home ++ s!"/.lung/fleet/{project}"), repo := (g "LUNG_REPO").getD cwd, project, request := oldNat (g "LUNG_REQUEST") 0,
    depth := oldNat (g "LUNG_DEPTH") 0, maxTasks := oldNat (g "LUNG_MAX_TASKS") 8 }

def oldSolo (g : String → Option String) (cwd : String) : SoloSetup :=
  let work := (g "LUNG_WORKDIR").getD cwd
  -- the store is the run's own, beside its journal (it was $HOME/.lung/py/core, shared by every run on the box)
  let journal := (g "LUNG_JOURNAL").getD "lung-agent.journal"
  { work, state := (g "LUNG_PY_STATE").getD ((if journal.startsWith "/" then journal else cwd ++ "/" ++ journal) ++ ".py"), readOnlyPaths := oldPaths (g "LUNG_JAIL_RO"),
    protect := (oldPaths (g "LUNG_JAIL_PROTECT")).map (oldProtect work), workReadOnly := (g "LUNG_JAIL_WORK_RO").isSome,
    pathExtra := (g "LUNG_JAIL_PATH").getD "", network := (g "LUNG_JAIL_NET").isSome, workNamed := g "LUNG_WORKDIR" }

def selfTest : IO UInt32 := do
  let mut bad := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[setup plan] {m}"
  -- environments that matter: each variable unset, set, not a number, with empty and absolute path entries
  let base : Env := vars.map (·, none)
  let set (e : Env) (k v : String) : Env := (k, some v) :: e
  let envs : List (String × Env) :=
    [("empty", base), ("home", set base "HOME" "/h"), ("project", set base "LUNG_PROJECT" "3"), ("project junk", set base "LUNG_PROJECT" "x"),
     ("dirs", set (set (set base "LUNG_CHIEF_DIR" "/c") "LUNG_FLEET_DIR" "/f") "LUNG_REPO" "/r"),
     ("caps", set (set (set base "LUNG_MAX_ITEMS" "2") "LUNG_MAX_TASKS" "5") "LUNG_REQUEST" "9"),
     ("work", set (set base "LUNG_WORKDIR" "/w") "LUNG_PY_STATE" "/s"),
     ("journal rel", set base "LUNG_JOURNAL" "j/run.journal"), ("journal abs", set base "LUNG_JOURNAL" "/x/run.journal"),
     ("journal and state", set (set base "LUNG_JOURNAL" "/x/run.journal") "LUNG_PY_STATE" "/s"),
     ("jail", set (set (set (set (set (set base "LUNG_WORKDIR" "/w") "LUNG_JAIL_RO" ":/a::b:") "LUNG_JAIL_PROTECT" ".git:/abs/p::q")
        "LUNG_JAIL_WORK_RO" "") "LUNG_JAIL_PATH" "/bin") "LUNG_JAIL_NET" "1")]
  for (name, e) in envs do
    let g := e.get
    for cwd in ["/cwd", "."] do
      if chiefOf e cwd != oldChief g cwd then fail s!"chief {name}"; bad := bad + 1
      if stewardOf e cwd != oldSteward g cwd then fail s!"steward {name}"; bad := bad + 1
      if soloOf e cwd != oldSolo g cwd then fail s!"solo {name}"; bad := bad + 1
  -- the store: beside the journal (absolute), its own per journal, and clean at a fresh start unless a resume is asked for
  if (soloOf (set base "LUNG_JOURNAL" "/x/run.journal") "/cwd").state != "/x/run.journal.py" || (soloOf base "/cwd").state != "/cwd/lung-agent.journal.py" then fail "store beside the journal"; bad := bad + 1
  if (soloOf (set (set base "LUNG_JOURNAL" "/x/run.journal") "LUNG_PY_STATE" "/s") "/cwd").state != "/s" then fail "store named"; bad := bad + 1
  if staleNamespace none "/s" != some "/s/namespace.pkl" || staleNamespace (some "1") "/s" != none then fail "stale namespace"; bad := bad + 1
  -- the jail's lists
  let jail := (envs.getLast!).2
  if (soloOf jail "/cwd").readOnlyPaths != ["/a", "b"] then fail "jail read-only split"; bad := bad + 1
  if (soloOf jail "/cwd").protect != ["/w/.git", "/abs/p", "/w/q"] then fail "jail protect"; bad := bad + 1
  -- the plan of each mode and the refusals, with their words
  let role (r : String) (d : String) : Env := set (set base "LUNG_ROLE" r) "LUNG_DEPTH" d
  let words := [("chief", "1", some "a chief cannot run below the top of the fleet (fleet depth >= 1): refusing"),
                ("steward", "2", some "a crew member cannot be a steward (fleet depth >= 2): refusing"), ("chief", "0", none), ("steward", "1", none), ("steward", "0", none),
                ("solo", "7", none), ("crew", "9", none)]
  for (r, d, why) in words do
    let p := RoleSetup.plan (role r d) "/cwd"
    if p.refusal != why then fail s!"refusal {r} {d}"; bad := bad + 1
    if p.asks != (if why.isSome then 0 else 1) then fail s!"asks {r} {d}"; bad := bad + 1
  if (RoleSetup.plan (role "chief" "0") "/cwd").chief.isNone then fail "chief at the top"; bad := bad + 1
  if (RoleSetup.plan (role "steward" "1") "/cwd").steward.map (·.depth) != some 1 then fail "steward depth"; bad := bad + 1
  if (RoleSetup.plan base "/cwd").solo.isNone then fail "no role is solo"; bad := bad + 1
  if chiefNeedsLedger != "chief mode needs LUNG_LEDGER=file:DIR or gh:OWNER/REPO#CHARTER" then fail "ledger words"; bad := bad + 1
  -- the recovery's words
  let eq (what : String) (got want : Output) : IO Nat := do
    if got != want then fail s!"{what}: {repr got.out} {repr got.err} {got.exit}"; pure 1 else pure 0
  bad := bad + (← eq "failed" (failedSay "bad header") { err := ["[recover] bad header"], exit := 1 })
  bad := bad + (← eq "report" (endSay (some "done")) { out := ["report from agent: done"] })
  bad := bad + (← eq "no report" (endSay none) { err := ["[recover] settled; no report"] })
  if replayedSay 3 "/j" != "[recover] 3 event(s) replayed from /j" then fail "replayed"; bad := bad + 1
  let idle : Turn := { agent := Agent.init 100 1 10 100 4 }
  let pi := RecoverPlan.plan idle 1 2
  bad := bad + (← eq "idle" pi.said { err := ["[recover] nothing in flight"] })
  if pi.drive.isSome then fail "idle drives"; bad := bad + 1
  let wait : Turn := { agent := { Agent.init 100 1 10 100 4 with phase := .awaitLlm } }
  let pw := RecoverPlan.plan wait 1 2
  bad := bad + (← eq "in flight" pw.said { err := ["[recover] 1 in-flight call(s) settled as interrupted; none is run again"] })
  let okDrive := match pw.drive with | some [(SEvent.llmFailed f, none)] => f.cls == .interrupted | _ => false
  if !okDrive then fail "in-flight drive"; bad := bad + 1
  if handleOf (.ref 4 5) != (4, 5) || handleOf (.failure .forbidden) != (0, 0) then fail "handle"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.SetupPlanCheck
