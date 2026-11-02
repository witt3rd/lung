import Lean.Data.Json
import LungSpec.Delegation
import Lung.Ledger
import Lung.Fleet
import Lung.Inbox
/-! The chief: the principal's chief-of-staff (rung-fleet props 2.1, 7, 8).

It does no project work. It takes asks from the ledger into **its own record** (`items.jsonl`, append-only, the queue),
hands each to a steward (a separate `lung-agent` process, one level down), has the result verified by a validator that is
not the steward, and closes the ask. A decision only the principal can make is a *held item with a key*; only a resolution
carrying that key closes it (`lung-agent resolve KEY "answer"`, the principal's channel). Every state change goes through
the spec's `Task.step`, so an incomplete ask, an unverified "done" or an unlanded retirement is refused by the proved
function. Unverified glue: process handling and parsing of members' output. -/
open Lean LungSpec

namespace Lung.Chief

structure Item where
  issue    : Nat
  title    : String
  intent   : String
  doneWhen : String
  stage    : Stage
  steward  : Nat := 0
  holdKey  : Nat := 0
  holdText : String := ""
  report   : String := ""
  verdict  : String := ""
  restarts : Nat := 0        -- times the steward process was started again after it died
  ref      : String := ""   -- the branch that holds the delivered work (set when it is verified)

def Item.toJson (i : Item) : Json :=
  Json.mkObj [("issue", i.issue), ("title", i.title), ("intent", i.intent), ("done_when", i.doneWhen),
    ("stage", Fleet.stageToString i.stage), ("steward", i.steward), ("hold_key", i.holdKey), ("hold_text", i.holdText),
    ("report", i.report), ("verdict", i.verdict), ("restarts", i.restarts), ("ref", i.ref)]

def Item.ofJson (j : Json) : Option Item := do
  let s (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""
  let n (k : String) : Nat := ((j.getObjVal? k).toOption.bind (·.getNat?.toOption)).getD 0
  pure { issue := ← (j.getObjVal? "issue").toOption.bind (·.getNat?.toOption), title := s "title", intent := s "intent",
         doneWhen := s "done_when", stage := Fleet.stageOfString (s "stage"), steward := n "steward", holdKey := n "hold_key",
         holdText := s "hold_text", report := s "report", verdict := s "verdict", restarts := n "restarts", ref := s "ref" }

def Item.task (i : Item) : Task :=
  { stage := i.stage, key := if i.holdKey == 0 then none else some i.holdKey, author := if i.steward == 0 then none else some i.steward }

structure Chief where
  dir     : System.FilePath
  repo    : System.FilePath
  project : Nat
  ledger  : Ledger.Backend
  maxItems : Nat
  items   : IO.Ref (Array Item)
  procs   : IO.Ref (Array (Nat × String × IO.Process.Child { stdout := .piped, stdin := .null, stderr := .piped } × Task (Except IO.Error (UInt32 × String × String))))
  seen    : IO.Ref (List String)

def Chief.open (dir repo : System.FilePath) (project maxItems : Nat) (ledger : Ledger.Backend) : IO Chief := do
  IO.FS.createDirAll dir
  let mut items : Array Item := #[]
  let path := dir / "items.jsonl"
  if ← path.pathExists then
    for l in (← IO.FS.readFile path).splitOn "\n" do
      if let .ok j := Json.parse l then
        if let some i := Item.ofJson j then items := (items.filter (·.issue != i.issue)).push i
  pure { dir, repo, project, ledger, maxItems, items := ← IO.mkRef items, procs := ← IO.mkRef #[], seen := ← IO.mkRef [] }

def Chief.save (c : Chief) (i : Item) : IO Unit := do
  c.items.modify fun a => (a.filter (·.issue != i.issue)).push i
  let h ← IO.FS.Handle.mk (c.dir / "items.jsonl") .append
  h.putStr (i.toJson.compress ++ "\n"); h.flush

def Chief.get (c : Chief) (issue : Nat) : IO (Option Item) := do pure ((← c.items.get).find? (·.issue == issue))

def stepItem (i : Item) (ev : Ev) (what : String) : Except String Item :=
  match i.task.step ev with
  | some t => .ok { i with stage := t.stage, steward := (t.author.getD i.steward), holdKey := (t.key.getD 0) }
  | none => .error s!"refused: {what} is not a legal transition from '{Fleet.stageToString i.stage}'"

private def lastLines (s : String) (n : Nat) : String :=
  let ls := (s.splitOn "\n").filter (fun l => !l.trimAscii.isEmpty)
  "\n".intercalate (ls.drop (ls.length - n))

def Chief.start (c : Chief) (issue : Nat) (kind cmd : String) (args : Array String) (env : Array (String × Option String)) : IO Unit := do
  let unset : Array (String × Option String) := #[("LUNG_ROLE", none), ("LUNG_FLEET_DIR", none), ("LUNG_JOURNAL", none), ("LUNG_PROJECT", none), ("LUNG_REQUEST", none), ("LUNG_DEPTH", none)]
  let child ← IO.Process.spawn { cmd, args, cwd := some c.repo, stdout := .piped, stderr := .piped, stdin := .null, env := unset ++ env }
  let t ← IO.asTask (do
    let out ← child.stdout.readToEnd
    let err ← child.stderr.readToEnd
    let rc ← child.wait
    pure (rc, out, err))
  c.procs.modify (·.push (issue, kind, child, t))

def Chief.settle (c : Chief) (issue : Nat) (kind : String) (rc : UInt32) (out err : String) : IO String := do
  (IO.FS.writeFile (c.dir / s!"{kind}-{issue}.log") (out ++ "\n--- stderr ---\n" ++ err)) |>.catchExceptions fun _ => pure ()
  let some i ← c.get issue | pure s!"[#{issue}: a member finished, but the chief has no such item]"
  match kind with
  | "steward" =>
    let rep := lastLines out 12
    if rc != 0 && rep.isEmpty then
      -- the steward process died without reporting: it can be started again (bounded, like `Supervisor.supervise`)
      c.ledger.note issue s!"steward died (exit {rc}) without a report: {lastLines err 3}"
      pure s!"[the steward for #{issue} DIED (exit {rc}) without a report: {lastLines err 3}. Restarts used: {i.restarts} of 2. Start it again with start_steward {issue}, or ask_principal.]"
    else
      c.save { i with report := rep }
      c.ledger.note issue s!"steward finished (exit {rc}). Report:\n{rep}"
      pure s!"[steward for #{issue} finished (exit {rc}). Its report:\n{rep}\nNext: verify_ask {issue}, or ask_principal if a decision is needed.]"
  | _ =>   -- "validator"
    let line := (out.splitOn "\n").reverse.find? (·.contains "VERDICT:") |>.getD ""
    let pass := line.contains "VERDICT: PASS" || line.contains "VERDICT:PASS"
    let vid := issue * 10 + 7
    if pass then
      match stepItem i (.complete vid .validator true) "completing the ask" with
      | .ok i' => c.save { i' with verdict := line.trimAscii.toString }
                  pure s!"[#{issue}: a validator (#{vid}, not the steward) PASSED it. Next: close_ask {issue}.]"
      | .error e => pure s!"[#{issue}: {e}]"
    else
      c.save { i with verdict := if line.isEmpty then s!"no VERDICT line: {lastLines out 3}" else line.trimAscii.toString }
      pure s!"[#{issue}: the validator did NOT pass it: {if line.isEmpty then lastLines out 3 else line.trimAscii.toString}. Send it back (start_steward again with what is missing) or ask_principal.]"

/-- The principal's resolutions: `resolutions/KEY.txt`, written by `lung-agent resolve KEY "answer"`. Only a resolution
carrying a held item's key closes that hold (a later report that merely answers it does not). -/
def Chief.resolutions (c : Chief) : IO (Array String) := do
  let d := c.dir / "resolutions"
  let mut msgs := #[]
  if !(← d.pathExists) then return msgs
  for i in (← c.items.get) do
    if i.stage == .done && i.holdKey != 0 then
      let f := d / s!"{i.holdKey}.txt"
      if ← f.pathExists then
        let answer := (← IO.FS.readFile f).trimAscii.toString
        c.save { i with holdKey := 0, holdText := "" }
        c.ledger.note i.issue s!"decision {i.holdKey} resolved by the principal: {answer}"
        msgs := msgs.push s!"[decision {i.holdKey} for #{i.issue} was resolved by the principal: {answer}]"
    if i.stage == .held then
      let f := d / s!"{i.holdKey}.txt"
      if ← f.pathExists then
        let answer := (← IO.FS.readFile f).trimAscii.toString
        match stepItem i (.resolve i.holdKey) "resolving the hold" with
        | .ok i' => c.save { i' with holdText := "" }
                    c.ledger.note i.issue s!"decision {i.holdKey} resolved by the principal: {answer}"
                    msgs := msgs.push s!"[decision {i.holdKey} for #{i.issue} was resolved by the principal: {answer}]"
        | .error e => msgs := msgs.push s!"[{e}]"
  pure msgs

def Chief.poll (c : Chief) : IO (Array String) := do
  let mut msgs := #[]
  let mut keep := #[]
  for p@(issue, kind, _, t) in (← c.procs.get) do
    if ← IO.hasFinished t then
      match ← IO.wait t with
      | .ok (rc, out, err) => msgs := msgs.push (← c.settle issue kind rc out err)
      | .error e => msgs := msgs.push s!"[#{issue}: the {kind} process failed to run: {e}]"
    else keep := keep.push p
  c.procs.set keep
  pure (msgs ++ (← c.resolutions))

def Chief.awaitAll (c : Chief) : IO (Array String) := do
  let mut msgs := #[]
  for (issue, kind, _, t) in (← c.procs.get) do
    match ← IO.wait t with
    | .ok (rc, out, err) => msgs := msgs.push (← c.settle issue kind rc out err)
    | .error e => msgs := msgs.push s!"[#{issue}: the {kind} process failed to run: {e}]"
  c.procs.set #[]
  pure (msgs ++ (← c.resolutions))

/-- Items the chief may not finish past: assigned or active (held for the principal and done are settled enough to report). -/
def Chief.unsettled (c : Chief) : IO (Array Item) := do
  pure ((← c.items.get).filter fun i => i.stage == .assigned || i.stage == .active || i.stage == .stalled)

def Chief.pending (c : Chief) : IO Nat := do pure (← c.procs.get).size

def stewardCmd : IO String := do
  match ← IO.getEnv "LUNG_STEWARD_CMD" with
  | some c => pure c
  | none =>
    -- the binary may have been rebuilt while this chief runs (the path then reads "... (deleted)"): the running image is
    -- still reachable as /proc/self/exe, so a steward always starts from the same build as its chief
    let p := (← IO.appPath).toString
    pure (if p.endsWith " (deleted)" then "/proc/self/exe" else p)

def Chief.call (c : Chief) (name args : String) : IO String := do
  let some j := (Json.parse args).toOption | return "[tool error: the arguments are not valid JSON]"
  let key := name ++ "|" ++ args
  let times := (← c.seen.get).count key
  c.seen.modify (key :: ·)
  if times ≥ 2 && (name == "list_asks" || name == "list_items" || name == "read_item") then
    return "[refused: that exact call already ran twice and nothing has changed; wait for a message from a member, or answer]"
  let issueArg := Fleet.argNat j "issue"
  match name with
  | "list_asks" =>
    let asks ← c.ledger.list
    let items ← c.items.get
    if asks.isEmpty then return "(the ledger has no open asks)"
    return "\n".intercalate (asks.toList.map fun a =>
      let st := match items.find? (·.issue == a.issue) with | some i => Fleet.stageToString i.stage | none => "not taken"
      s!"#{a.issue} [{st}] {a.title}\n   Intent: {a.intent}\n   Done when: {a.doneWhen}")
  | "take_ask" =>
    let some n := issueArg | return "[tool error: take_ask needs `issue`]"
    if (← c.get n).isSome then return s!"[#{n} is already in the record]"
    if (← c.items.get).size ≥ c.maxItems then return s!"[refused: the record already holds {c.maxItems} items (the cap)]"
    let some a := (← c.ledger.list).find? (·.issue == n) | return s!"[no open ask #{n} in the ledger]"
    let i0 : Item := { issue := n, title := a.title, intent := a.intent, doneWhen := a.doneWhen, stage := .spawned }
    let brief : Brief := { goal := if a.intent.isEmpty then none else some 1, doneWhen := if a.doneWhen.isEmpty then none else some 1,
                           delivery := some .pullRequest, autonomy := some .editAndCommit }
    match i0.task.step (.assign brief) with
    | none => return s!"[refused: ask #{n} has no {if a.intent.isEmpty then "Intent" else "Done when"}. I will not guess it: ask the principal to complete the ask.]"
    | some _ => c.save { i0 with stage := .assigned }; return s!"[#{n} taken into the record (assigned). Next: start_steward {n}.]"
  | "start_steward" =>
    let some n := issueArg | return "[tool error: start_steward needs `issue`]"
    let some i ← c.get n | return s!"[#{n} is not in the record; take_ask {n} first]"
    let running := (← c.procs.get).any fun (x, k, _, _) => x == n && k == "steward"
    if running then return s!"[refused: the steward for #{n} is still running; steer it with steer_steward, or wait for its report]"
    -- an active ask whose steward process is gone (it died, or it reported and more is needed) may be started again, at most twice
    let restart := i.stage == .active
    if i.stage != .assigned && !restart then return s!"[refused: #{n} is '{Fleet.stageToString i.stage}']"
    if restart && i.restarts ≥ 2 then return s!"[refused: the steward for #{n} was already restarted {i.restarts} times; ask_principal instead]"
    let sid := n * 10 + 1
    let i2 ← match i.stage with
      | .assigned => match stepItem i (.activate sid) "activating the ask" with | .ok x => pure (some x) | .error _ => pure none
      | _ => pure (some { i with restarts := i.restarts + 1 })
    let some i2 := i2 | return "[refused]"
    c.save i2
    let cmd ← stewardCmd
    let commission := s!"Work item #{n}: {i.title}\nIntent: {i.intent}\nDone when: {i.doneWhen}\nDelegate this to crew, have it validated, and report the outcome."
    c.start n "steward" cmd #[commission] #[("LUNG_ROLE", some "steward"), ("LUNG_DEPTH", some "1"), ("LUNG_PROJECT", some (toString c.project)),
      ("LUNG_REQUEST", some (toString n)), ("LUNG_FLEET_DIR", some ((c.dir / "stewards" / toString n).toString)),
      ("LUNG_JOURNAL", some ((c.dir / s!"steward-{n}.journal").toString)),
      ("LUNG_INBOX", some ((c.dir / "inbox" / toString n).toString))]
    return s!"[steward #{sid} started for #{n} (one level down). Its report arrives as a message.]"
  | "steer_steward" =>
    let some n := issueArg | return "[tool error: steer_steward needs `issue`]"
    let msg := Fleet.argStr j "message"
    if msg.isEmpty then return "[tool error: steer_steward needs a `message`]"
    let some i ← c.get n | return s!"[#{n} is not in the record]"
    let running := (← c.procs.get).any fun (x, k, _, _) => x == n && k == "steward"
    if i.stage != .active || !running then return s!"[refused: #{n} is '{Fleet.stageToString i.stage}'{if running then "" else " and its steward is not running"}; only a running steward can be steered]"
    let inbox := c.dir / "inbox" / toString n
    let k ← Lung.Inbox.count inbox
    let fresh ← Lung.Inbox.send inbox s!"{n}-{k + 1}" msg
    return s!"[steer queued for #{n}'s steward{if fresh then "" else " (already queued)"}; it reads it at its next turn boundary.]"
  | "verify_ask" =>
    let some n := issueArg | return "[tool error: verify_ask needs `issue`]"
    let some i ← c.get n | return s!"[#{n} is not in the record]"
    if i.stage != .active || i.report == "" then return s!"[refused: #{n} is '{Fleet.stageToString i.stage}'{if i.report == "" then " and its steward has not reported" else ""}]"
    let vcmd := (← IO.getEnv "LUNG_VALIDATE_CMD").getD (c.repo / "scripts" / "validate_repo").toString
    -- delivered but not landed work lives on a branch, not on main: the validator must judge that ref (found live: judging main
    -- failed a correct change that had not landed)
    let ref := Fleet.argStr j "ref"
    c.save { i with ref := ref }
    c.start n "validator" vcmd (if ref.isEmpty then #[i.doneWhen] else #[i.doneWhen, ref]) #[]
    return s!"[a validator, not the steward, is judging #{n} against its Done when. Its verdict arrives as a message.]"
  | "ask_principal" =>
    let some n := issueArg | return "[tool error: ask_principal needs `issue`]"
    let some i ← c.get n | return s!"[#{n} is not in the record]"
    let q := Fleet.argStr j "question"; let opts := Fleet.argStr j "options"; let rec_ := Fleet.argStr j "recommendation"
    if q.isEmpty then return "[refused: a decision needs a question; it must stand alone and lead with the evidence]"
    let k := (← c.items.get).foldl (fun m x => max m x.holdKey) 0 + 1
    -- an active ask is held (the ladder's `held` stage). A verified (`done`) ask whose merge needs the principal keeps its stage:
    -- the decision is a keyed hold recorded on the item, closed only by a resolution carrying the key (props 7.3).
    let stepped : Except String Item := if i.stage == .done then .ok i else stepItem i (.hold k) "holding the ask for the principal"
    match stepped with
    | .error e => return s!"[{e}]"
    | .ok i' =>
      let text := s!"{q}\n\nOptions: {opts}\n\nRecommendation: {rec_}\n\nStays stopped until answered: #{n}."
      c.save { i' with holdKey := k, holdText := text }
      c.ledger.decision n k text
      return s!"[#{n} is held for the principal (key {k}). Only a resolution carrying key {k} closes it: they answer with `lung-agent resolve {k} \"...\"`.]"
  | "close_ask" =>
    let some n := issueArg | return "[tool error: close_ask needs `issue`]"
    let some i ← c.get n | return s!"[#{n} is not in the record]"
    -- retiring consumes proof the work LANDED (props 3.6): the delivered ref must be reachable from main. A verified change that
    -- is still only on a branch is `done`, not retired (found live: an ask was closed with its work unmerged).
    if i.stage == .done then
      let landed ← if i.ref.isEmpty then pure true else do   -- no ref: it was verified on main itself
        let out ← IO.Process.output { cmd := "git", args := #["-C", c.repo.toString, "merge-base", "--is-ancestor", i.ref, "main"] }
        pure (out.exitCode == 0)
      if !landed then
        return s!"[refused: the work on {i.ref} has not landed on main, and retiring an ask needs proof that it landed. It is verified and done; the principal's authority is needed to merge it: use ask_principal (merge authority), and close_ask once it has landed.]"
    match stepItem i (.retire (some .merged)) "closing the ask" with
    | .error e => return s!"[{e} (only an ask a validator has passed can be closed)]"
    | .ok i' => c.save i'; c.ledger.note n s!"done and verified: {i.verdict}"; return s!"[#{n} closed (verified by a validator, noted on the ledger).]"
  | "list_items" =>
    let items ← c.items.get
    if items.isEmpty then return "(the record is empty)"
    return "\n".intercalate (items.toList.map fun i => s!"#{i.issue} {Fleet.stageToString i.stage} {i.title.take 60}{if i.stage == .held then s!"  (held: key {i.holdKey})" else ""}")
  | "read_item" =>
    let some n := issueArg | return "[tool error: read_item needs `issue`]"
    let some i ← c.get n | return s!"[#{n} is not in the record]"
    return s!"#{i.issue} {i.title} ({Fleet.stageToString i.stage})\nIntent: {i.intent}\nDone when: {i.doneWhen}\nverdict: {i.verdict}\nsteward report:\n{i.report}{if i.holdText != "" then s!"\nheld decision (key {i.holdKey}):\n{i.holdText}" else ""}"
  | _ => return s!"[tool error: unknown verb {name}]"

private def tool (name desc : String) (props : List (String × String)) (req : List String) : Json :=
  Json.mkObj [("type", "function"), ("function", Json.mkObj [("name", name), ("description", desc),
    ("parameters", Json.mkObj [("type", "object"),
      ("properties", Json.mkObj (props.map fun (k, d) => (k, Json.mkObj [("type", "string"), ("description", d)]))),
      ("required", Json.arr (req.toArray.map Json.str))])])]

def tools : Json := Json.arr #[
  tool "list_asks" "List the open asks in the ledger, and which are already in your record." [] [],
  tool "take_ask" "Copy an ask into your own record (the queue). Refused if the ask lacks an Intent or a Done when: never guessed." [("issue", "Ask number")] ["issue"],
  tool "start_steward" "Hand a taken ask to a steward (a separate agent one level down). Its report arrives as a message." [("issue", "Ask number")] ["issue"],
  tool "verify_ask" "Have a validator, who is not the steward, judge whether the ask's Done when is met. Only its PASS lets you close the ask. If the work is delivered on a branch and not yet landed, pass that branch as `ref` (the steward's report names it, e.g. agent/t1): the validator then judges that ref, not main." [("issue", "Ask number"), ("ref", "The branch holding the delivered work, from the steward's report; omit once it has landed on main")] ["issue"],
  tool "steer_steward" "Send a running steward a message it will read at its next turn boundary (a durable inbox item, not an interruption)." [("issue", "Ask number"), ("message", "What it should do or change")] ["issue", "message"],
  tool "ask_principal" "Hold an ask for a decision only the principal can make. State it so it stands alone: lead with the evidence, give options and a recommendation." [("issue", "Ask number"), ("question", "The decision needed"), ("options", "The options"), ("recommendation", "What you recommend")] ["issue", "question"],
  tool "close_ask" "Close a verified ask and note it on the ledger. Refused unless a validator passed it." [("issue", "Ask number")] ["issue"],
  tool "list_items" "List everything in your record with its stage." [] [],
  tool "read_item" "Show one item: intent, done-when, verdict, the steward's report and any held decision." [("issue", "Ask number")] ["issue"]]

/-- The principal's channel: record a resolution for a held decision (never run by an agent). -/
def resolve (dir : System.FilePath) (key : Nat) (answer : String) : IO Unit := do
  let d := dir / "resolutions"
  IO.FS.createDirAll d
  IO.FS.writeFile (d / s!"{key}.txt") answer

end Lung.Chief
