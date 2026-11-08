import LungSpec
/-! # What the chief's verbs ask of the handler, byte for byte (the plan-record design: `LungSpec.ChiefPlan`)

The proofs in `LungSpec.ChiefPlan` say the plan carries the machine's reply and asks for nothing when it refuses. They do not say the process a plan starts is the
one `Chief.call` started before: its command, arguments and environment are what the steward and the validator run with. This suite builds those the way the handler
did (`System.FilePath` joins, the unset list written out, the validator's default path) and compares them with the plan's, and runs the plan of each of the nine verbs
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

def ctx (i : Option Item) (v : Option String) (ask : Option (String × String × String) := none) (landed : Bool := false) : Ctx :=
  { dir := "/work/chief", repo := "/work/repo", project := 9, stewardCmd := "/bin/steward", validateCmd := v.getD "/work/repo/scripts/validate_repo", item := i, ask, landed }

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
  -- take_ask: the record saved is the ledger's ask at the stage the machine gave it; refused for a missing ask, an incomplete one, one already taken, and a full record
  let ask := some ("T", "I", "D")
  match plan (Projection.chiefState 5 1 [] []) (ctx none none ask) (.take 3) with
  | some p =>
    match p.save with
    | some s => if p.refusal.isSome || s.issue != 3 || s.title != "T" || s.intent != "I" || s.doneWhen != "D" || s.stage != .assigned || p.start.isSome || p.sync.isSome then fail "take: the record saved changed"; bad := bad + 1
    | none => fail "take saves nothing"; bad := bad + 1
  | none => fail "take has no plan"; bad := bad + 1
  for (st, c, what) in [(Projection.chiefState 5 1 [] [], ctx none none, "no such ask"), (Projection.chiefState 5 1 [] [], ctx none none (some ("T", "", "D")), "no Intent"),
                        (Projection.chiefState 5 1 [] [], ctx none none (some ("T", "I", "")), "no Done when"), (stateOf a [], ctx none none ask, "already taken"),
                        (Projection.chiefState 0 1 [] [], ctx none none ask, "the record is full")] do
    match plan st c (.take 3) with
    | some p => if p.refusal.isNone || p.save.isSome then fail s!"take {what}: not a refusal"; bad := bad + 1
    | none => fail "take has no plan"; bad := bad + 1
  -- ask_principal: the hold is keyed by the machine, its text is the spec's, the decision posted is that text; refused with no question, no record, or a stage that cannot hold
  match plan (stateOf v []) (ctx (some v) none) (.askPrincipal 3 "Q?" "A or B" "A") with
  | some p =>
    let text := ChiefSay.holdText 3 "Q?" "A or B" "A" v.pr
    match p.save, p.decision with
    | some s, some (3, k, t) => if p.refusal.isSome || p.sync.isNone || t != text || s.holdText != text || s.holdKey != k || k != 1 || s.stage != .held then fail "ask_principal: the hold changed"; bad := bad + 1
    | _, _ => fail "ask_principal holds nothing"; bad := bad + 1
  | none => fail "ask_principal has no plan"; bad := bad + 1
  for (st, c, q, what) in [(stateOf v [], ctx (some v) none, "", "no question"), (Projection.chiefState 5 1 [] [], ctx none none, "Q", "no such ask"),
                           (stateOf (item .assigned "") [], ctx (some (item .assigned "")) none, "Q", "an assigned ask"), (stateOf v [], ctx none none, "Q", "no record in the world")] do
    match plan st c (.askPrincipal 3 q "o" "r") with
    | some p => if p.refusal.isNone || p.sync.isSome || p.save.isSome || p.decision.isSome then fail s!"ask_principal {what}: not a refusal"; bad := bad + 1
    | none => fail "ask_principal has no plan"; bad := bad + 1
  -- close_ask: a verified ask closes only with the proof; the note is the review notice with the validator's verdict
  let d : Item := { item .done "" with verdict := "ok: D met" }
  match plan (stateOf d []) (ctx (some d) none none true) (.close 3) with
  | some p => if p.refusal.isSome || p.sync.isNone || p.note != some (.review, 3, "done and verified: ok: D met") then fail "close_ask: the note changed"; bad := bad + 1
  | none => fail "close_ask has no plan"; bad := bad + 1
  for (st, c, what) in [(stateOf d [], ctx (some d) none, "not landed"), (stateOf v [], ctx (some v) none none true, "not verified"), (Projection.chiefState 5 1 [] [], ctx none none none true, "no such ask")] do
    match plan st c (.close 3) with
    | some p => if p.refusal.isNone || p.sync.isSome || p.note.isSome then fail s!"close_ask {what}: not a refusal"; bad := bad + 1
    | none => fail "close_ask has no plan"; bad := bad + 1
  -- what the proof of landing asks of `gh`: a verified ask with a pull request, and nothing otherwise
  if ghTarget (some { d with pr := "https://h/p/1" }) != some "https://h/p/1" || (ghTarget (some d)).isSome || (ghTarget (some v)).isSome || (ghTarget none).isSome then fail "ghTarget changed"; bad := bad + 1
  -- list_asks, list_items, read_item: the plan shows the spec's listing over what the handler read; a read of a missing record is refused and shows nothing
  let x := { ctx (some v) none with items := [v], asks := [{ issue := 3, title := "T", intent := "I", doneWhen := "D" }] }
  match plan (stateOf v []) x .listAsks, plan (stateOf v []) x .listItems, plan (stateOf v []) x (.read 3) with
  | some a, some l, some r =>
    if a.refusal.isSome || a.shown != some (ChiefShow.listAsks x.asks x.items) || a.save.isSome || a.sync.isSome || a.start.isSome then fail "list_asks: the listing changed"; bad := bad + 1
    if l.refusal.isSome || l.shown != some (ChiefShow.listItems x.items) || l.save.isSome || l.sync.isSome || l.start.isSome then fail "list_items: the listing changed"; bad := bad + 1
    if r.refusal.isSome || r.shown != some (ChiefShow.readItem v) || r.save.isSome || r.sync.isSome || r.start.isSome then fail "read_item: the reading changed"; bad := bad + 1
  | _, _, _ => fail "a listing verb has no plan"; bad := bad + 1
  match plan (stateOf v []) (ctx none none) (.read 3), plan (Projection.chiefState 5 1 [] []) (ctx none none) (.read 3) with
  | some a, some b => if a.refusal.isNone || a.shown.isSome || b.refusal.isNone || b.shown.isSome then fail "read_item: a missing record is not a refusal"; bad := bad + 1
  | _, _ => fail "read_item has no plan"; bad := bad + 1
  if bad == 0 then IO.println "chief plan: the processes and effects of start_steward, verify_ask, steer_steward, take_ask, ask_principal, close_ask, list_asks, list_items and read_item are what they were: ok"
  return if bad == 0 then 0 else 1

end Lung.ChiefPlanCheck
