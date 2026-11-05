import LungSpec
/-! # What the chief's verbs ask of the handler, byte for byte (the plan-record design: `LungSpec.ChiefPlan`)

The proofs in `LungSpec.ChiefPlan` say the plan carries the machine's reply and asks for nothing when it refuses. They do not say the process a plan starts is the
one `Chief.call` started before: its command, arguments and environment are what the steward and the validator run with. This suite builds those the way the handler
did (`System.FilePath` joins, the unset list written out, the validator's default path) and compares them with the plan's, and runs the plan of each of the three verbs
over a state where it works and over states where it refuses. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ChiefPlanCheck
open LungSpec LungSpec.ChiefPlan LungSpec.ChiefCalls LungSpec.Records

/-- The environment of a steward as the handler built it before the plan existed. -/
def oldStewardEnv (dir : System.FilePath) (project n : Nat) : Array (String × Option String) :=
  #[("LUNG_ROLE", none), ("LUNG_FLEET_DIR", none), ("LUNG_JOURNAL", none), ("LUNG_PROJECT", none), ("LUNG_REQUEST", none), ("LUNG_DEPTH", none)] ++
  #[("LUNG_ROLE", some "steward"), ("LUNG_DEPTH", some (toString LungSpec.RoleGuard.chiefChildDepth)), ("LUNG_PROJECT", some (toString project)),
    ("LUNG_REQUEST", some (toString n)), ("LUNG_FLEET_DIR", some ((dir / "stewards" / toString n).toString)),
    ("LUNG_JOURNAL", some ((dir / s!"steward-{n}.journal").toString)), ("LUNG_INBOX", some ((dir / "inbox" / toString n).toString))]

def item (stage : Stage) (report : String) : Item := { issue := 3, title := "T", intent := "I", doneWhen := "D", stage, report }

def ctx (i : Option Item) (v : Option String) : Ctx :=
  { dir := "/work/chief", repo := "/work/repo", project := 9, stewardCmd := "/bin/steward", validateCmd := v, item := i }

def stateOf (i : Item) (running : List (Nat × String)) : Chief.State := Projection.chiefState 5 1 [i] running

def selfTest : IO UInt32 := do
  let mut bad := 0
  let fail (m : String) : IO Unit := IO.eprintln s!"[chief plan] {m}"
  -- start_steward: an assigned ask with a record
  let a := item .assigned ""
  match plan (stateOf a []) (ctx (some a) none) (.startSteward 3) with
  | some p =>
    if p.refusal.isSome || p.sync.isNone || p.save.isSome || p.inbox.isSome then fail "start_steward on an assigned ask: wrong effects"; bad := bad + 1
    match p.start with
    | some q =>
      if q.kind != "steward" || q.issue != 3 || q.cmd != "/bin/steward" then fail s!"steward process: {q.kind} {q.issue} {q.cmd}"; bad := bad + 1
      if q.args.toArray != #[ChiefSay.commission 3 "T" "I" "D"] then fail "the steward's commission changed"; bad := bad + 1
      if q.env.toArray != oldStewardEnv "/work/chief" 9 3 then fail "the steward's environment changed"; bad := bad + 1
    | none => fail "start_steward starts nothing"; bad := bad + 1
  | none => fail "start_steward has no plan"; bad := bad + 1
  -- start_steward: refused when the record has no ask, when it is running, and when the world has no record of an ask the machine has
  for (st, c, what) in [(Projection.chiefState 5 1 [] [], ctx none none, "no such ask"), (stateOf a [(3, "steward")], ctx (some a) none, "already running"),
                        (stateOf a [], ctx none none, "no record in the world")] do
    match plan st c (.startSteward 3) with
    | some p => if p.refusal.isNone || p.sync.isSome || p.start.isSome then fail s!"start_steward {what}: not a refusal"; bad := bad + 1
    | none => fail "start_steward has no plan"; bad := bad + 1
  -- verify_ask: an active ask that reported; the validator's default command and the ref
  let v := item .active "done"
  for (ref, vc, wantCmd, wantArgs) in [("", none, "/work/repo/scripts/validate_repo", #["D"]), ("agent/x", some "/bin/val", "/bin/val", #["D", "agent/x"])] do
    match plan (stateOf v []) (ctx (some v) vc) (.verify 3 ref "https://h/p/1") with
    | some p =>
      match p.start, p.save with
      | some q, some s =>
        if q.kind != "validator" || q.cmd != wantCmd || q.args.toArray != wantArgs || q.env.length != 6 then fail s!"validator process ({ref}): {q.cmd} {q.args}"; bad := bad + 1
        if s.ref != ref || s.pr != "https://h/p/1" || s.issue != 3 then fail "the record saved on verify changed"; bad := bad + 1
      | _, _ => fail "verify_ask starts or saves nothing"; bad := bad + 1
    | none => fail "verify_ask has no plan"; bad := bad + 1
  match plan (stateOf (item .active "") []) (ctx (some (item .active "")) none) (.verify 3 "" "") with
  | some p => if p.refusal.isNone || p.start.isSome || p.save.isSome then fail "verify_ask without a report is not a refusal"; bad := bad + 1
  | none => fail "verify_ask has no plan"; bad := bad + 1
  -- steer_steward: queued for a running active steward, refused otherwise (and with no message)
  match plan (stateOf v [(3, "steward")]) (ctx none none) (.steer 3 "go") with
  | some p => if p.refusal.isSome || p.inbox != some (3, "go") then fail "steer on a running steward is not queued"; bad := bad + 1
  | none => fail "steer has no plan"; bad := bad + 1
  for (st, m, what) in [(stateOf v [(3, "steward")], "", "no message"), (stateOf v [], "go", "not running")] do
    match plan st (ctx none none) (.steer 3 m) with
    | some p => if p.refusal.isNone || p.inbox.isSome then fail s!"steer {what}: not a refusal"; bad := bad + 1
    | none => fail "steer has no plan"; bad := bad + 1
  -- the verbs the handler still performs itself have no plan
  if (plan (stateOf v []) (ctx none none) (.take 3)).isSome || (plan (stateOf v []) (ctx none none) .listItems).isSome then fail "an unplanned verb has a plan"; bad := bad + 1
  if bad == 0 then IO.println "chief plan: the processes and effects of start_steward, verify_ask and steer_steward are what they were: ok"
  return if bad == 0 then 0 else 1

end Lung.ChiefPlanCheck
