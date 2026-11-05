import LungSpec
/-! # What the chief says when a member finishes, byte for byte (decision 0007: the settle wording moved into the spec)

`LungSpec.ChiefSettle` decides what a finished steward or validator means and what the chief tells the model; the theorems there say each message is
bracketed, names its ask and advises only what the machine accepts. They do not say the words are the words the model has always been told, and
a prompt-cache-coherent harness (decision 0002) must not change them by accident. This suite pins them: every case below is rendered through the
spec and compared with the strings `Chief.settle` produced before the move (generated from that code, not retyped), the state it leaves is
compared with `Chief.memberDone` of the event, and the cases where the advice changed are pinned as changes. Test code: not part of what
`lung-agent` executes. -/
namespace Lung.ChiefSettleCheck
open LungSpec LungSpec.ChiefSettle

/-- The record the handler hands the spec: ask `n` at `stage` with `restarts`, a member of `kind` running for it. -/
def stateOf (n : Nat) (stage : Stage) (restarts : Nat) (running : List (Nat × Chief.Member)) : Chief.State :=
  { maxItems := 5, items := [{ issue := n, task := { stage }, restarts }], running, nextKey := 4 }

/-- A steward's finish: issue, exit code, stdout, stderr, restarts, the message and the ledger note the handler gave before the move. -/
def stewardGolden : List (Nat × UInt32 × String × String × Nat × String × String) := [
  (7, 255, "", "boom\n", 0, "[the steward for #7 DIED (exit 255) without a report: boom. Restarts used: 0 of 2. Start it again with start_steward 7, or ask_principal.]", "steward died (exit 255) without a report: boom"),
  (7, 255, "", "boom\n", 1, "[the steward for #7 DIED (exit 255) without a report: boom. Restarts used: 1 of 2. Start it again with start_steward 7, or ask_principal.]", "steward died (exit 255) without a report: boom"),
  (7, 255, "  \n\n", "q\"uote \\ back\n\u0009tab é 日本 end", 0, "[the steward for #7 DIED (exit 255) without a report: q\"uote \\ back\n\u0009tab é 日本 end. Restarts used: 0 of 2. Start it again with start_steward 7, or ask_principal.]", "steward died (exit 255) without a report: q\"uote \\ back\n\u0009tab é 日本 end"),
  (7, 255, "", "line 0\nline 1\nline 2\nline 3\nline 4\nline 5\nline 6\nline 7\nline 8\nline 9\nline 10\nline 11\nline 12\nline 13\nline 14\n\n  \nlast", 1, "[the steward for #7 DIED (exit 255) without a report: line 13\nline 14\nlast. Restarts used: 1 of 2. Start it again with start_steward 7, or ask_principal.]", "steward died (exit 255) without a report: line 13\nline 14\nlast"),
  (12, 1, "", "", 0, "[the steward for #12 DIED (exit 1) without a report: . Restarts used: 0 of 2. Start it again with start_steward 12, or ask_principal.]", "steward died (exit 1) without a report: "),
  (7, 0, "done\nreport line\n", "", 0, "[steward for #7 finished (exit 0). Its report:\ndone\nreport line\nNext: verify_ask 7, or ask_principal if a decision is needed.]", "steward finished (exit 0). Report:\ndone\nreport line"),
  (7, 3, "partial\n", "warn\n", 1, "[steward for #7 finished (exit 3). Its report:\npartial\nNext: verify_ask 7, or ask_principal if a decision is needed.]", "steward finished (exit 3). Report:\npartial"),
  (7, 0, "", "", 0, "[steward for #7 finished (exit 0). Its report:\n\nNext: verify_ask 7, or ask_principal if a decision is needed.]", "steward finished (exit 0). Report:\n"),
  (7, 0, "line 0\nline 1\nline 2\nline 3\nline 4\nline 5\nline 6\nline 7\nline 8\nline 9\nline 10\nline 11\nline 12\nline 13\nline 14\n\n  \nlast", "", 2, "[steward for #7 finished (exit 0). Its report:\nline 4\nline 5\nline 6\nline 7\nline 8\nline 9\nline 10\nline 11\nline 12\nline 13\nline 14\nlast\nNext: verify_ask 7, or ask_principal if a decision is needed.]", "steward finished (exit 0). Report:\nline 4\nline 5\nline 6\nline 7\nline 8\nline 9\nline 10\nline 11\nline 12\nline 13\nline 14\nlast"),
  (7, 0, "q\"uote \\ back\n\u0009tab é 日本 end", "q\"uote \\ back\n\u0009tab é 日本 end", 0, "[steward for #7 finished (exit 0). Its report:\nq\"uote \\ back\n\u0009tab é 日本 end\nNext: verify_ask 7, or ask_principal if a decision is needed.]", "steward finished (exit 0). Report:\nq\"uote \\ back\n\u0009tab é 日本 end"),
  (123456, 4294967295, "x", "", 0, "[steward for #123456 finished (exit 4294967295). Its report:\nx\nNext: verify_ask 123456, or ask_principal if a decision is needed.]", "steward finished (exit 4294967295). Report:\nx")]

/-- A validator's finish: issue, stdout, the verdict the reader found, its line, the message and the verdict kept before the move. -/
def validatorGolden : List (Nat × String × Bool × String × String × String) := [
  (7, "ok\nVERDICT: PASS\n", true, "VERDICT: PASS", "[#7: a validator (#77, not the steward) PASSED it. Next: close_ask 7.]", "VERDICT: PASS"),
  (3, "x\nVERDICT: FAIL\n", false, "VERDICT: FAIL", "[#3: the validator did NOT pass it: VERDICT: FAIL. Send it back (start_steward again with what is missing) or ask_principal.]", "VERDICT: FAIL"),
  (3, "no verdict at all\nsecond\nthird\nfourth", false, "", "[#3: the validator did NOT pass it: no VERDICT line: second\nthird\nfourth. Send it back (start_steward again with what is missing) or ask_principal.]", "no VERDICT line: second\nthird\nfourth"),
  (3, "", false, "", "[#3: the validator did NOT pass it: no VERDICT line: . Send it back (start_steward again with what is missing) or ask_principal.]", "no VERDICT line: "),
  (9, "junk\nVERDICT: FAIL q\"uote \\ back \u0009tab é 日本 end\n", false, "VERDICT: FAIL q\"uote \\ back \u0009tab é 日本 end", "[#9: the validator did NOT pass it: VERDICT: FAIL q\"uote \\ back \u0009tab é 日本 end. Send it back (start_steward again with what is missing) or ask_principal.]", "VERDICT: FAIL q\"uote \\ back \u0009tab é 日本 end")]

/-- What the record shows of a state: stage, report flag, restarts per ask, and who runs. -/
def view (s : Chief.State) : List (Nat × String × Bool × Nat) × List (Nat × Bool) :=
  (s.items.map fun i => (i.issue, Refusal.stageName i.task.stage, i.hasReport, i.restarts), s.running.map fun (n, m) => (n, m == .steward))

def fin (n : Nat) (kind : Chief.Member) (rc : UInt32) (out err : String) : Finished :=
  { issue := n, kind, rc, out, err }

def selfTest : IO UInt32 := do
  let mut bad := 0
  for (n, rc, o, e, r, msg, note) in stewardGolden do
    let st := stateOf n .active r [(n, .steward)]
    let s := settle st (fin n .steward rc o e)
    if s.message != msg then IO.eprintln s!"[settle] steward #{n} exit {rc}: wanted {msg}, got {s.message}"; bad := bad + 1
    if s.note.map (·.2) != some note then IO.eprintln s!"[settle] steward #{n} note: wanted {note}, got {s.note.map (·.2)}"; bad := bad + 1
    let died := rc != 0 && (Reading.lastLines o 12).isEmpty
    if s.note.map (·.1) != some (if died then .failure else .progress) then IO.eprintln s!"[settle] steward #{n}: wrong notice kind"; bad := bad + 1
    if s.report != (if died then none else some (Reading.lastLines o 12)) then IO.eprintln s!"[settle] steward #{n}: wrong report kept"; bad := bad + 1
    if view s.state != view (Chief.memberDone st (.stewardDone n died)) then IO.eprintln s!"[settle] steward #{n}: wrong state"; bad := bad + 1
  for (n, o, p, l, msg, v) in validatorGolden do
    let st := stateOf n .active 0 [(n, .validator)]
    if Reading.verdict o != (p, l) then IO.eprintln s!"[settle] validator #{n}: the reading of the output is not the golden's"; bad := bad + 1
    let s := settle st (fin n .validator 0 o "")
    if s.message != msg then IO.eprintln s!"[settle] validator #{n}: wanted {msg}, got {s.message}"; bad := bad + 1
    if s.verdict != some v then IO.eprintln s!"[settle] validator #{n} verdict: wanted {v}, got {s.verdict}"; bad := bad + 1
    if s.note.isSome then IO.eprintln s!"[settle] validator #{n}: a validator writes no ledger note"; bad := bad + 1
    if view s.state != view (Chief.memberDone st (.validatorDone n p)) then IO.eprintln s!"[settle] validator #{n}: wrong state"; bad := bad + 1
  -- a PASS marks an active ask done and nothing else does
  let pass := settle (stateOf 3 .active 0 [(3, .validator)]) (fin 3 .validator 0 "VERDICT: PASS" "")
  if pass.state.items.map (fun i => Refusal.stageName i.task.stage) != ["done"] then IO.eprintln "[settle] a PASS did not mark the ask done"; bad := bad + 1
  let fail := settle (stateOf 3 .active 0 [(3, .validator)]) (fin 3 .validator 0 "VERDICT: FAIL" "")
  if fail.state.items.map (fun i => Refusal.stageName i.task.stage) != ["active"] then IO.eprintln "[settle] a FAIL moved the ask"; bad := bad + 1
  -- the advice that changed: a restart is offered only when `start_steward` would be accepted
  let died := fin 7 .steward 255 "" "boom\n"
  let hintless := "[the steward for #7 DIED (exit 255) without a report: boom. Restarts used: 2 of 2. It cannot be started again from here: ask_principal.]"
  let held := "[the steward for #7 DIED (exit 255) without a report: boom. Restarts used: 0 of 2. It cannot be started again from here: ask_principal.]"
  if (settle (stateOf 7 .active 2 [(7, .steward)]) died).message != hintless then IO.eprintln "[settle] a steward restarted twice is still told to start again"; bad := bad + 1
  if (settle (stateOf 7 .held 0 [(7, .steward)]) died).message != held then IO.eprintln "[settle] a held ask is told to start its steward"; bad := bad + 1
  if (settle (stateOf 7 .active 2 [(7, .steward)]) died).offersRestart || (settle (stateOf 7 .active 1 [(7, .steward)]) died).offersRestart != true then
    IO.eprintln "[settle] offersRestart disagrees with the machine"; bad := bad + 1
  let vfail := fin 3 .validator 0 "x\nVERDICT: FAIL\n" ""
  if (settle (stateOf 3 .active 2 [(3, .validator)]) vfail).message != "[#3: the validator did NOT pass it: VERDICT: FAIL. It cannot be started again from here: ask_principal.]" then
    IO.eprintln "[settle] a validator's fail on an ask restarted twice still advises a restart"; bad := bad + 1
  -- a steward stopped at a limit (its report is only `[failed: quota|auth]`): the report is kept, the chief is told NOT to restart it (a restart meets the same limit), the note is a failure
  for (k, kind, limit) in [("quota", FailureKind.quota, true), ("auth", FailureKind.auth, true), ("off", FailureKind.off, true), ("provider", FailureKind.provider, false), ("budgetExhausted", FailureKind.budgetExhausted, false)] do
    let rep := s!"[failed: LungSpec.FailureKind.{k}]"
    if HostDrive.reportText #[] (.failure kind) != rep then IO.eprintln s!"[settle] the report text of {k} is not {rep}"; bad := bad + 1
    let s := settle (stateOf 7 .active 0 [(7, .steward)]) (fin 7 .steward 0 (rep ++ "\n") "")
    let want := if k == "off" then s!"[the steward for #7 STOPPED at the off switch: {rep}. The owner set it (LUNG_QUEUE=off or queue.off): do not start_steward; ask_principal.]"
                else if limit then s!"[the steward for #7 STOPPED at a limit: {rep}. A restart meets the same limit (a quota is the provider's, or this machine's call breaker, LUNG_CALLS_PER_HOUR; an auth failure needs a new key): do not start_steward; ask_principal.]"
                else s!"[steward for #7 finished (exit 0). Its report:\n{rep}\nNext: verify_ask 7, or ask_principal if a decision is needed.]"
    if s.message != want || s.report != some rep || s.offersRestart || s.note.map (·.1) != some (if limit then .failure else .progress) then
      IO.eprintln s!"[settle] a steward whose report is {rep}: {s.message}"; bad := bad + 1
  let said := settle (stateOf 7 .active 0 [(7, .steward)]) (fin 7 .steward 0 "I fixed it; the quota text [failed: LungSpec.FailureKind.quota] was in a log\n" "")
  if said.message.contains "STOPPED" then IO.eprintln "[settle] a report that only mentions a quota failure was read as one"; bad := bad + 1
  -- untrusted text mid-body never counts as a limit stop: the off marker after other text, after a newline, after a space, or quoted, is an ordinary report
  for body in ["I fixed it; the switch text [failed: LungSpec.FailureKind.off] was in a log\n", "done\n[failed: LungSpec.FailureKind.off]\n", " [failed: LungSpec.FailureKind.off]\n",
               "\"[failed: LungSpec.FailureKind.off]\"\n", "[failed LungSpec.FailureKind.off]\n", "[failed: LungSpec.FailureKind.offline]x\n"] do
    let m := settle (stateOf 7 .active 0 [(7, .steward)]) (fin 7 .steward 0 body "")
    if m.message.contains "STOPPED" || ChiefSettle.limitStop body || ChiefSettle.offStop body || m.note.map (·.1) != some .progress then
      IO.eprintln s!"[settle] an off marker that is not the whole report's start was read as a limit stop: {body}"; bad := bad + 1
  -- a member of an ask the record does not hold
  let ghost := settle (stateOf 3 .active 0 []) (fin 9 .steward 0 "x" "")
  if ghost.message != "[#9: a member finished, but the chief has no such item]" || view ghost.state != view (stateOf 3 .active 0 []) then
    IO.eprintln "[settle] a member of no item"; bad := bad + 1
  if failedToRun 7 "validator" "no such file" != "[#7: the validator process failed to run: no such file]" then IO.eprintln "[settle] failed to run"; bad := bad + 1
  if memberOfKind "steward" != .steward || memberOfKind "validator" != .validator || memberOfKind "" != .validator then IO.eprintln "[settle] member kinds"; bad := bad + 1
  -- the principal's channel
  let cur : List Bool := [true, false]
  let txts := ["on", "off", "", "on\n", " on ", "ON", "yes", "offon"]
  let wantGolden := [true, false, false, true, true, false, false, false]
  for (t, w) in txts.zip wantGolden do
    if awayWant t != w then IO.eprintln s!"[settle] away channel {repr t}"; bad := bad + 1
    for c in cur do
      if awayChange c t != (if w != c then some w else none) then IO.eprintln s!"[settle] away change {c} {repr t}"; bad := bad + 1
  if awayWording true != "[the principal is now away: tell them only what needs them (a decision, work ready for review, a failure, a missing credential); progress is kept in the record, not pushed]" ||
     awayWording false != "[the principal is back: report what happened while they were away]" || awayRecord true != "on" || awayRecord false != "off" then
    IO.eprintln "[settle] away wording"; bad := bad + 1
  if resolvedMessage 1 2 "blue" != "[decision 1 for #2 was resolved by the principal: blue]" || resolvedNote 1 "blue" != "decision 1 resolved by the principal: blue" ||
     resolutionFile 12 != "12.txt" then IO.eprintln "[settle] resolution wording"; bad := bad + 1
  for st in Stage.all do
    for k in [0, 3] do
      if awaiting st k != (k != 0 && (st == .done || st == .held)) then IO.eprintln s!"[settle] awaiting {Refusal.stageName st} {k}"; bad := bad + 1
  if bad == 0 then IO.println s!"settle: {stewardGolden.length + validatorGolden.length} member finishes, the changed advice, the away channel and resolutions render and decide as before: ok"
  return if bad == 0 then 0 else 1

end Lung.ChiefSettleCheck
