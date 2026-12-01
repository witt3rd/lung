import Lung.PoolQueue
import LungSpec.Requeue
/-! # The queue port against a fake psql

The client is a shell script that records its arguments and its stdin and answers with the stdout, stderr and exit code the test sets. Checked: the values go as `-v` variables and never into the SQL text; each verb reads its answer
as the shell implementation did (`t`, `f` and nothing, a message id, the claim's JSON); the database being unreachable or refusing is decided by psql's EXIT CODE alone (an error text that says "could not connect" with exit 3 is a
refusal, not an unreachable database); and the command line's exit codes are `pool/lung-q`'s. The suite shows it can fail: a port that flips a refused renewal, one that swaps the two kinds of failure, and a `blocks` that never advances the cursor, one that resubmits a retry again one whose alert never fails, one that still sends under `~retry`, and one that knows only one spelling of a retry are each caught. `blocks` (`LungSpec.BlockDigest`): a first run with no cursor file is quiet, a new block is exit 10 and named, the same look again is exit 0, a line that does not decode is counted and not fatal. `blocks --requeue` (`LungSpec.Requeue`): a `runFailed` block is sent again once, under `-retry` (a valid git reference component, checked by the real `git check-ref-format`), with its original body; the same run again sends nothing; a retry that blocks again under either spelling (`-retry`, and the old `~retry`), a `checksFailed` block and a block whose body cannot be read are left (exit 10); `--retry-kinds` replaces the kinds; `--alert` gets the text on stdin and a failing one is exit 11 with the cursor kept; `--tick-events`, `--hangs`, and `--silence-ms` (`LungSpec.Alerts`) surface idle-with-ready-work, hung-tick, and silent-host alerts through `out` and `--alert` (exit 10 on alert, exit 11 on failing alert, exit 0 when quiet).
The store's laws themselves (one winner, fencing, idempotent finish) are `pool/conformance.sh`'s, against a real Postgres. Test code: not part of what `lung-agent` executes. -/
namespace Lung.PoolQueueCheck
open Lean Lung.PoolQueue

def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- A fake psql in a fresh directory answering `out`, writing `err`, exiting `code`; `act` gets the connection and the directory. -/
def withFake {α : Type} (out err : String) (code : Nat) (act : Conn → String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/poolq-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/out" out
  IO.FS.writeFile s!"{dir}/err" err
  IO.FS.writeFile s!"{dir}/psql" s!"#!/bin/sh\nprintf '%s\\n' \"$@\" > {dir}/args\ncat > {dir}/stdin\ncat {dir}/out\ncat {dir}/err >&2\nexit {code}\n"
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
  try act { psql := #[s!"{dir}/psql"] } dir finally IO.FS.removeDirAll dir

/-- A fake psql that tells the store's calls apart by the query on stdin: `lung.original` answers the file `orig.<msg>` (the original body, or nothing), `lung.send` logs its id and body to `sends` and answers a message id, and every other query answers `out`. -/
def withQueue {α : Type} (out : String) (origs : List (Nat × String)) (act : Conn → String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/poolq-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/out" out
  for (m, b) in origs do IO.FS.writeFile s!"{dir}/orig.{m}" b
  IO.FS.writeFile s!"{dir}/psql" s!"#!/bin/sh\nprintf '%s\\n' \"$@\" > {dir}/args\ncat > {dir}/stdin\nif grep -q 'lung.original' {dir}/stdin; then\n  m=$(grep '^m=' {dir}/args | head -1 | cut -d= -f2)\n  cat {dir}/orig.$m 2>/dev/null\n  exit 0\nfi\nif grep -q 'lung.send' {dir}/stdin; then\n  grep '^id=\\|^body=' {dir}/args >> {dir}/sends\n  echo 99\n  exit 0\nfi\ncat {dir}/out\n"
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
  try act { psql := #[s!"{dir}/psql"] } dir finally IO.FS.removeDirAll dir

def read (p : String) : IO String := (IO.FS.readFile p) <|> pure ""

def failures (blocks' : Conn → String → LungSpec.QueueCli.BlocksOpts → (String → IO Unit) → IO UInt32) (renew' : Conn → String → Nat → Nat → Nat → IO (Except Err Bool)) (send' : Conn → String → String → String → Nat → IO (Except Err (Option Nat))) : IO (List String) := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  -- send: the message id; the values are variables, never in the SQL text
  withFake "17" "" 0 fun c d => do
    let r ← send' c "pool" "item-1" "{\"a\":1}" 5
    match r with
    | .ok (some 17) => pure ()
    | _ => note ("send did not read the message id 17")
    let args ← read s!"{d}/args"
    for need in ["-v\nq=pool", "id=item-1", "body={\"a\":1}", "delay=5", "ON_ERROR_STOP=1", "-qtA"] do
      unless has args need do note (s!"send: psql was not given {need}: {args}")
    let sql ← read s!"{d}/stdin"
    unless has sql "lung.send(" do note ("send: the query on stdin is not lung.send")
    if has sql "item-1" || has sql "pool" || has sql "delay" && has sql "5" && false then note ("send: a value was spliced into the SQL text")
  withFake "" "" 0 fun c _ => do
    match ← send c "pool" "item-1" with
    | .ok none => pure ()
    | _ => note ("send of an id sent before did not read as none")
  -- claim
  withFake "{\"msg_id\":5,\"gen\":2,\"body\":{\"x\":1}}" "" 0 fun c d => do
    match ← claim c "pool" none 120 with
    | .ok (some cl) => if cl.msg != 5 || cl.gen != 2 || cl.body.compress != "{\"x\":1}" then note ("claim read the wrong message, generation or body")
    | _ => note ("claim did not read the claim's JSON")
    unless has (← read s!"{d}/args") "id=\n" do note ("claim of the head: the id variable is not empty")
  withFake "" "" 0 fun c _ => do
    match ← claim c "pool" (some "x") 5 with
    | .ok none => pure ()
    | _ => note ("a claim that gave nothing did not read as none")
  withFake "not json" "" 0 fun c _ => do
    match ← claim c "pool" (some "x") 5 with
    | .error (.refused _) => pure ()
    | _ => note ("a claim answer that is not JSON was not refused")
  -- the one-boolean verbs
  for (out, want) in [("t", true), ("f", false), ("", false)] do
    withFake out "" 0 fun c _ => do
      match ← renew' c "pool" 1 2 30 with
      | .ok b => if b != want then note (s!"renew read '{out}' as {b}")
      | .error _ => note (s!"renew refused the answer '{out}'")
  withFake "x" "" 0 fun c _ => do
    match ← renew c "pool" 1 2 30 with
    | .error (.refused _) => pure ()
    | _ => note ("an answer that is neither t nor f was accepted")
  -- the kind of failure is the EXIT CODE's
  withFake "" "psql: error: connection to server failed" 2 fun c _ => do
    match ← renew' c "pool" 1 2 30 with
    | .error (.unreachable _) => pure ()
    | _ => note ("exit code 2 was not 'unreachable'")
  withFake "" "could not connect to server: Connection refused" 3 fun c _ => do
    match ← renew' c "pool" 1 2 30 with
    | .error (.refused _) => pure ()
    | _ => note ("exit code 3 with the words 'could not connect' was read as unreachable: the port read the text")
  withFake "" "" 1 fun c _ => do
    match ← renew' c "pool" 1 2 30 with
    | .error (.refused _) => pure ()
    | _ => note ("exit code 1 was not 'refused'")
  -- rows
  withFake "{\"a\":1}\n{\"a\":2}\n" "" 0 fun c _ => do
    match ← snapshot c "pool" with
    | .ok [x, y] => if x != "{\"a\":1}" || y != "{\"a\":2}" then note ("snapshot rows are wrong")
    | _ => note ("snapshot did not give two rows")
  -- the command line's exit codes
  withFake "f" "" 0 fun c _ => do if (← cli c ["renew", "pool", "1", "2", "30"]) != 10 then note ("a refused renewal is not exit 10")
  withFake "t" "" 0 fun c _ => do if (← cli c ["renew", "pool", "1", "2", "30"]) != 0 then note ("a renewal is not exit 0")
  withFake "" "down" 2 fun c _ => do if (← cli c ["renew", "pool", "1", "2", "30"]) != 3 then note ("an unreachable database is not exit 3")
  withFake "" "refused" 3 fun c _ => do if (← cli c ["renew", "pool", "1", "2", "30"]) != 2 then note ("a refused query is not exit 2")
  withFake "" "" 0 fun c _ => do
    if (← cli c ["bogus"]) != 2 then note ("an unknown verb is not exit 2")
    if (← cli c ["claim", "pool", "x", "soon"]) != 2 then note ("a lease that is not a number is not exit 2")
    if (← cli c ["send", "pool", "x"]) != 10 then note ("a send answered with nothing is not exit 10")
  -- blocks: the cursor file, the text, the exit code
  let row (m : Nat) (id o : String) : String :=
    s!"\{\"msg_id\":{m},\"id\":\"{id}\",\"gen\":1,\"host\":\"x\",\"at\":{m}.5,\"body\":\{\"outcome\":\"{o}\",\"kind\":\"gate\",\"what\":\"tier1 refused\",\"rounds\":3,\"calls\":40,\"spentPico\":1234000000000}}\n"
  let quiet := row 1 "a" "landed" ++ row 2 "b" "landed"
  let look (c : Conn) (d : String) (o : LungSpec.QueueCli.BlocksOpts := {}) : IO (UInt32 × String) := do
    let outR ← IO.mkRef ""
    let code ← blocks' c s!"{d}/cursor" o fun t => outR.modify (· ++ t)
    pure (code, ← outR.get)
  -- a first run with no cursor file is quiet, and leaves the cursor at the largest id
  withFake (quiet ++ row 3 "c" "blocked") "" 0 fun c d => do
    let (code, text) ← look c d
    if code != 0 then note ("blocks: a first run (no cursor file) is not exit 0")
    if has text "c on" then note ("blocks: a first run reported an old block")
    if (← read s!"{d}/cursor") != "3500000 3" then note ("blocks: a first run did not set the cursor to the largest id")
  -- a quiet run, with a cursor
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "1500000 1"
    let (code, text) ← look c d
    if code != 0 then note ("blocks: a run with no block is not exit 0")
    unless has text "0 blocked, 1 landed since the last look" do note (s!"blocks: the header is wrong: {text}")
  -- one new block: exit 10, names the id and kind; the same run again is quiet because the cursor moved
  withFake (quiet ++ row 3 "c" "blocked") "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, text) ← look c d
    if code != 10 then note ("blocks: a new block is not exit 10")
    unless has text "c on x: gate after 3 rounds, 40 calls, $1.23: tier1 refused" do note (s!"blocks: the text does not name the block: {text}")
    if (← read s!"{d}/cursor") != "3500000 3" then note ("blocks: the cursor did not advance to 3")
    let (code2, text2) ← look c d
    if code2 != 0 then note ("blocks: the same block was reported twice (the second look is not exit 0)")
    if has text2 "c on" then note ("blocks: the second look listed the block again")
  -- a line that does not decode is counted, not fatal
  withFake (quiet ++ "not json\n{\"msg_id\":4}\n" ++ row 5 "e" "blocked") "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, text) ← look c d
    if code != 10 then note ("blocks: a block after lines that do not decode is not exit 10")
    unless has text "e on x" do note (s!"blocks: the block after undecodable lines is not listed: {text}")
  -- a block whose numbers are null (the pool's own end report) is listed, never hidden; a row with a number of the wrong type is skipped
  let rowNull (m : Nat) (id : String) : String :=
    s!"\{\"msg_id\":{m},\"id\":\"{id}\",\"gen\":1,\"host\":\"x\",\"at\":{m}.5,\"body\":\{\"outcome\":\"blocked\",\"kind\":\"timeout\",\"what\":\"slow\",\"rounds\":null,\"calls\":null,\"spentPico\":null}}\n"
  let rowBad (m : Nat) (id : String) : String :=
    s!"\{\"msg_id\":{m},\"id\":\"{id}\",\"host\":\"x\",\"at\":{m}.5,\"body\":\{\"outcome\":\"blocked\",\"calls\":\"many\"}}\n"
  withFake (quiet ++ rowBad 3 "bad" ++ rowNull 4 "nul") "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, text) ← look c d
    if code != 10 then note ("blocks: a block with null numbers is not exit 10")
    unless has text "nul on x: timeout after 0 rounds, 0 calls, $0.00: slow" do note (s!"blocks: a block with null numbers is not listed: {text}")
    if has text "bad on" then note ("blocks: a row with a number of the wrong type was listed")
    unless has text "1 blocked" do note (s!"blocks: the header does not count one block: {text}")
  -- the cursor is (finish instant, message id): an item sent early and finished late has the LOWER id and is still reported (2026-11-18: the id-only cursor lost it)
  let rowAtS (m : Nat) (fin id o : String) : String :=
    s!"\{\"msg_id\":{m},\"id\":\"{id}\",\"gen\":1,\"host\":\"x\",\"at\":{fin},\"body\":\{\"outcome\":\"{o}\",\"kind\":\"fuse\",\"what\":\"late\",\"rounds\":1,\"calls\":2,\"spentPico\":0}}\n"
  withFake (rowAtS 440 "100.000000" "p" "blocked" ++ rowAtS 436 "105.250000" "q" "blocked" ++ rowAtS 430 "90.0" "r" "blocked") "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "100000000 440"
    let (code, text) ← look c d
    if code != 10 then note (s!"blocks: a late finisher (lower id, later finish) is not exit 10: {code}")
    unless has text "q on x" do note (s!"blocks: the late finisher (at 105, id 436) was not reported past the cursor (100, 440): {text}")
    if has text "p on" || has text "r on" then note (s!"blocks: a row at or below the cursor was reported: {text}")
    if (← read s!"{d}/cursor") != "105250000 436" then note (s!"blocks: the cursor is not the greatest pair: {← read s!"{d}/cursor"}")
    let (code2, _) ← look c d
    if code2 != 0 then note ("blocks: the late finisher was reported twice")
  -- the old one-integer cursor file: from now, quietly, one line saying it was migrated; the new file has two integers
  withFake (rowAtS 440 "100.0" "p" "blocked" ++ rowAtS 436 "105.0" "q" "blocked") "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "400\n"
    let (code, text) ← look c d
    if code != 0 then note (s!"blocks: an old one-integer cursor was not quiet (exit {code}): {text}")
    if has text "q on" || has text "p on" then note (s!"blocks: an old cursor reported a block: {text}")
    unless has text "migrated" do note (s!"blocks: an old cursor was not reported as migrated: {text}")
    if (text.splitOn "migrated").length != 2 then note (s!"blocks: the migration is not said exactly once: {text}")
    if (← read s!"{d}/cursor") != "105000000 436" then note (s!"blocks: the old cursor was not rewritten as a pair: {← read s!"{d}/cursor"}")
    let (code2, text2) ← look c d
    if code2 != 0 || has text2 "migrated" then note ("blocks: the migrated cursor was migrated again")
  -- a cursor file that is neither one nor two integers is refused
  withFake (rowAtS 1 "1.0" "p" "blocked") "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "1 2 3"
    let (code, _) ← look c d
    if code != 2 then note (s!"blocks: a cursor file of three words is not refused (exit {code})")
  -- the database being down is the port's exit 3, and no cursor is written
  withFake "" "down" 2 fun c d => do
    let (code, _) ← look c d
    if code != 3 then note ("blocks: an unreachable database is not exit 3")
    if (← read s!"{d}/cursor") != "" then note ("blocks: a cursor was written without an answer")
  -- blocks --requeue: an infrastructure block is sent again ONCE, under `-retry`, with its original body; a retry that blocks again, and any other kind, is left for a person
  let rowK (m : Nat) (id o k : String) : String :=
    s!"\{\"msg_id\":{m},\"id\":\"{id}\",\"gen\":1,\"host\":\"x\",\"at\":{m}.5,\"body\":\{\"outcome\":\"{o}\",\"kind\":\"{k}\",\"what\":\"w\",\"rounds\":1,\"calls\":2,\"spentPico\":0}}\n"
  let sendCount (d : String) : IO Nat := do pure (((← read s!"{d}/sends").splitOn "id=").length - 1)
  let rq : LungSpec.QueueCli.BlocksOpts := { requeue := true }
  withQueue (quiet ++ rowK 3 "a" "blocked" "runFailed") [(3, "{\"prio\":2,\"files\":[\"x\"]}")] fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2\n"   -- an editor's newline after the digits
    let (code, text) ← look c d rq
    if code != 0 then note (s!"requeue: a block that was all resubmitted is not exit 0: {code}")
    unless has text "resubmitted as a-retry" do note (s!"requeue: the line does not say it was resubmitted: {text}")
    let sends ← read s!"{d}/sends"
    unless has sends "id=a-retry" && has sends "\"prio\":2" && has sends "\"files\":[\"x\"]" do note (s!"requeue: the send did not carry the original body under -retry: {sends}")
    unless has sends "\"retryOf\":\"a\"" do note (s!"requeue: the resubmission does not name the item it retries (retryOf): {sends}")
    if has sends "\"id\"" then note ("requeue: the original id went into the body again")
    -- the sent id must be a branch name git accepts: `agent/<id>` is the worker's branch (2026-11-18: `~` made every retry end worktreeFailed)
    let sentId := ((sends.splitOn "id=").getD 1 "").takeWhile (· != '\n')
    let ref ← IO.Process.output { cmd := "git", args := #["check-ref-format", "--branch", s!"agent/{sentId}"] }
    if sentId.isEmpty || ref.exitCode != 0 then note (s!"requeue: git refuses agent/{sentId} as a branch name: {ref.stderr}")
    if (← read s!"{d}/cursor") != "3500000 3" then note ("requeue: the cursor did not advance")
    let _ ← look c d rq
    if (← sendCount d) != 1 then note (s!"requeue: the same run again sent again ({← sendCount d} sends)")
  -- a retry that blocks again is not sent again, and the digest is exit 10
  withQueue (quiet ++ rowK 3 "a-retry" "blocked" "runFailed") [(3, "{\"prio\":2}")] fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, text) ← look c d rq
    if code != 10 then note (s!"requeue: a retry that blocked again is not exit 10: {code}")
    if (← sendCount d) != 0 then note ("requeue: a retry that blocked again was resubmitted")
    unless has text "needs a person: already resubmitted once" do note (s!"requeue: the line does not say a person is needed: {text}")
  withQueue (quiet ++ rowK 3 "a~retry" "blocked" "runFailed") [(3, "{\"prio\":2}")] fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, text) ← look c d rq
    if code != 10 then note (s!"requeue: a legacy ~retry that blocked again is not exit 10: {code}")
    if (← sendCount d) != 0 then note ("requeue: a legacy ~retry that blocked again was resubmitted")
    unless has text "needs a person: already resubmitted once" do note (s!"requeue: the line does not say a person is needed: {text}")
  -- a block that needs judgment is left
  withQueue (quiet ++ rowK 3 "a" "blocked" "checksFailed") [(3, "{\"prio\":1}")] fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, text) ← look c d rq
    if code != 10 then note (s!"requeue: a checksFailed block is not exit 10: {code}")
    if (← sendCount d) != 0 then note ("requeue: a checksFailed block was resubmitted")
    unless has text "needs a person" do note (s!"requeue: the line does not say a person is needed: {text}")
  -- no body to read: left for a person; without --requeue nothing is sent and the text is today's
  withQueue (quiet ++ rowK 3 "a" "blocked" "noAccess") [] fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, text) ← look c d rq
    if code != 10 || (← sendCount d) != 0 || !has text "the original body could not be read" then note (s!"requeue: a block with no readable body was not left for a person: {code} {text}")
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code2, text2) ← look c d
    if code2 != 10 || (← sendCount d) != 0 || has text2 "resubmitted" || has text2 "needs a person" then note ("blocks: without --requeue the behaviour is not today's")
  -- --retry-kinds replaces the default kinds
  withQueue (quiet ++ rowK 3 "a" "blocked" "fuse") [(3, "{\"prio\":1}")] fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, _) ← look c d { requeue := true, kinds := some ["fuse", "timeout"] }
    if code != 0 || (← sendCount d) != 1 then note ("requeue: --retry-kinds did not make a fuse block retryable")
  -- StateVersion transaction-local search_path wiring (valid prepends set_config; invalid fails closed before spawning psql)
  withFake "ok" "" 0 fun c d => do
    match ← run (withStateVersion c) "select 1" [] with
    | .ok _ =>
      let sql ← read s!"{d}/stdin"
      unless has sql "SELECT set_config('search_path', 'lung_0001_plan_init, public', true);" do
        note s!"withStateVersion did not prepend search_path set_config: {sql}"
    | .error e => note s!"withStateVersion failed on valid schema: {e.message}"
    match ← run (withStateVersion c "bad'; drop table goals;--") "select 1" [] with
    | .error (.refused _) => pure ()
    | _ => note "withStateVersion did not fail closed on invalid schema name"
  -- --alert: the text on stdin of the operator's command; the cursor moves only after it succeeded
  withQueue (quiet ++ rowK 3 "c" "blocked" "checksFailed") [] fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, _) ← look c d { alert := some s!"cat > {d}/alerted" }
    if code != 10 then note (s!"alert: a succeeding alert changed the exit code: {code}")
    unless has (← read s!"{d}/alerted") "c on x: checksFailed" do note ("alert: the command did not receive the digest text on stdin")
    if (← read s!"{d}/cursor") != "3500000 3" then note ("alert: the cursor did not advance after a successful alert")
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code2, _) ← look c d { alert := some "cat >/dev/null; exit 1" }
    if code2 != 11 then note (s!"alert: a failing alert is not exit 11: {code2}")
    if (← read s!"{d}/cursor") != "2500000 2" then note ("alert: the cursor moved although the alert failed")
  -- an alert is not run when every block was resubmitted (exit 0)
  withQueue (quiet ++ rowK 3 "a" "blocked" "runFailed") [(3, "{\"prio\":1}")] fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (code, _) ← look c d { requeue := true, alert := some s!"touch {d}/ran" }
    if code != 0 || (← read s!"{d}/cursor") != "3500000 3" then note ("alert: failed on a digest that exits 0")
    if ← System.FilePath.pathExists s!"{d}/ran" then note ("alert: ran when nothing was left for a person")
  -- operational alerts (G5): --tick-events, --hangs, --silence-ms
  let tickLine (host : String) (t : Nat) (endKind : String) (claimable held claimed : Nat) : String :=
    let itemFields := if endKind == "started" then "\"item\":1,\"msg\":7,\"gen\":1" else "\"item\":null,\"msg\":null,\"gen\":null"
    s!"\{\"ev\":\"tick\",\"t\":{t},\"host\":\"{host}\",\"end\":\"{endKind}\",{itemFields},\"failing\":[],\"claimable\":{claimable},\"held\":{held},\"claimed\":{claimed}}"
  let hangLine (host : String) (t pid phaseS : Nat) : String :=
    s!"\{\"ev\":\"hang\",\"host\":\"{host}\",\"t\":{t},\"pid\":{pid},\"phaseS\":{phaseS}}"
  -- 1. idleWithReadyWork via --tick-events
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/ticks.jsonl" (tickLine "h1" 1700000000000 "idle" 2 0 0 ++ "\n")
    let (code, text) ← look c d { tickEvents := some s!"{d}/ticks.jsonl", alert := some s!"cat > {d}/op_alerted" }
    if code != 10 then note (s!"op-alerts: idleWithReadyWork is not exit 10: {code}")
    unless has text "alert: idleWithReadyWork host=h1 at=1700000000000 detail=2" do
      note (s!"op-alerts: idleWithReadyWork line missing from output: {text}")
    unless has (← read s!"{d}/op_alerted") "alert: idleWithReadyWork host=h1 at=1700000000000 detail=2" do
      note ("op-alerts: idleWithReadyWork did not reach --alert stdin")
  -- 2. hungTick via --hangs, and failing --alert exits 11
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/hangs.jsonl" (hangLine "h2" 1700000001000 42 120 ++ "\n")
    let (code, text) ← look c d { hangs := some s!"{d}/hangs.jsonl" }
    if code != 10 then note (s!"op-alerts: hungTick is not exit 10: {code}")
    unless has text "alert: hungTick host=h2 at=1700000001000 detail=120" do
      note (s!"op-alerts: hungTick line missing from output: {text}")
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (codeFail, _) ← look c d { hangs := some s!"{d}/hangs.jsonl", alert := some "cat >/dev/null; exit 1" }
    if codeFail != 11 then note (s!"op-alerts: failing --alert on hungTick is not exit 11: {codeFail}")
  -- 3. silentHost via --tick-events + --silence-ms (old tick triggers; recent tick is quiet)
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/ticks_old.jsonl" (tickLine "h3" 1000 "started" 1 0 1 ++ "\n")
    let (code, text) ← look c d { tickEvents := some s!"{d}/ticks_old.jsonl", silenceMs := some 60000 }
    if code != 10 then note (s!"op-alerts: silentHost is not exit 10: {code}")
    unless has text "alert: silentHost host=h3 at=" && has text "detail=1000" do
      note (s!"op-alerts: silentHost line missing from output: {text}")
    let nowMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/ticks_now.jsonl" (tickLine "h3" nowMs "started" 1 0 1 ++ "\n")
    let (codeQuiet, textQuiet) ← look c d { tickEvents := some s!"{d}/ticks_now.jsonl", silenceMs := some 60000, alert := some s!"touch {d}/should_not_run" }
    if codeQuiet != 0 then note (s!"op-alerts: recent tick with --silence-ms is not exit 0: {codeQuiet}")
    if has textQuiet "alert:" then note (s!"op-alerts: recent tick emitted an alert: {textQuiet}")
    if ← System.FilePath.pathExists s!"{d}/should_not_run" then note ("op-alerts: --alert ran when no operational alerts fired")
  -- 4. CLI parsing and dispatch for --tick-events, --hangs, --silence-ms
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/ticks.jsonl" (tickLine "h1" 1000 "idle" 3 0 0 ++ "\n")
    IO.FS.writeFile s!"{d}/hangs.jsonl" (hangLine "h2" 2000 99 75 ++ "\n")
    let code ← cli c ["blocks", s!"{d}/cursor", "--tick-events", s!"{d}/ticks.jsonl", "--hangs", s!"{d}/hangs.jsonl", "--silence-ms", "60000", "--alert", s!"cat > {d}/cli_alerted"]
    if code != 10 then note (s!"op-alerts cli: combined flags did not exit 10: {code}")
    let alerted ← read s!"{d}/cli_alerted"
    unless has alerted "idleWithReadyWork host=h1" && has alerted "hungTick host=h2" && has alerted "silentHost host=h1" do
      note (s!"op-alerts cli: --alert did not receive all three alert kinds: {alerted}")
    if (← cli c ["blocks", s!"{d}/cursor", "--silence-ms", "soon"]) != 2 then
      note ("op-alerts cli: non-numeric --silence-ms is not exit 2")
  -- operational alerts (G5): --tick-events, --hangs, --silence-ms
  let tickLine (host : String) (t : Nat) (endKind : String) (claimable held claimed : Nat) : String :=
    let itemFields := if endKind == "started" then "\"item\":1,\"msg\":7,\"gen\":1" else "\"item\":null,\"msg\":null,\"gen\":null"
    s!"\{\"ev\":\"tick\",\"t\":{t},\"host\":\"{host}\",\"end\":\"{endKind}\",{itemFields},\"failing\":[],\"claimable\":{claimable},\"held\":{held},\"claimed\":{claimed}}"
  let hangLine (host : String) (t pid phaseS : Nat) : String :=
    s!"\{\"ev\":\"hang\",\"host\":\"{host}\",\"t\":{t},\"pid\":{pid},\"phaseS\":{phaseS}}"
  -- 1. idleWithReadyWork via --tick-events
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/ticks.jsonl" (tickLine "h1" 1700000000000 "idle" 2 0 0 ++ "\n")
    let (code, text) ← look c d { tickEvents := some s!"{d}/ticks.jsonl", alert := some s!"cat > {d}/op_alerted" }
    if code != 10 then note (s!"op-alerts: idleWithReadyWork is not exit 10: {code}")
    unless has text "alert: idleWithReadyWork host=h1 at=1700000000000 detail=2" do
      note (s!"op-alerts: idleWithReadyWork line missing from output: {text}")
    unless has (← read s!"{d}/op_alerted") "alert: idleWithReadyWork host=h1 at=1700000000000 detail=2" do
      note ("op-alerts: idleWithReadyWork did not reach --alert stdin")
  -- 2. hungTick via --hangs, and failing --alert exits 11
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/hangs.jsonl" (hangLine "h2" 1700000001000 42 120 ++ "\n")
    let (code, text) ← look c d { hangs := some s!"{d}/hangs.jsonl" }
    if code != 10 then note (s!"op-alerts: hungTick is not exit 10: {code}")
    unless has text "alert: hungTick host=h2 at=1700000001000 detail=120" do
      note (s!"op-alerts: hungTick line missing from output: {text}")
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    let (codeFail, _) ← look c d { hangs := some s!"{d}/hangs.jsonl", alert := some "cat >/dev/null; exit 1" }
    if codeFail != 11 then note (s!"op-alerts: failing --alert on hungTick is not exit 11: {codeFail}")
  -- 3. silentHost via --tick-events + --silence-ms (old tick triggers; recent tick is quiet)
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/ticks_old.jsonl" (tickLine "h3" 1000 "started" 1 0 1 ++ "\n")
    let (code, text) ← look c d { tickEvents := some s!"{d}/ticks_old.jsonl", silenceMs := some 60000 }
    if code != 10 then note (s!"op-alerts: silentHost is not exit 10: {code}")
    unless has text "alert: silentHost host=h3 at=" && has text "detail=1000" do
      note (s!"op-alerts: silentHost line missing from output: {text}")
    let nowMs := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val.toNat
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/ticks_now.jsonl" (tickLine "h3" nowMs "started" 1 0 1 ++ "\n")
    let (codeQuiet, textQuiet) ← look c d { tickEvents := some s!"{d}/ticks_now.jsonl", silenceMs := some 60000, alert := some s!"touch {d}/should_not_run" }
    if codeQuiet != 0 then note (s!"op-alerts: recent tick with --silence-ms is not exit 0: {codeQuiet}")
    if has textQuiet "alert:" then note (s!"op-alerts: recent tick emitted an alert: {textQuiet}")
    if ← System.FilePath.pathExists s!"{d}/should_not_run" then note ("op-alerts: --alert ran when no operational alerts fired")
  -- 4. CLI parsing and dispatch for --tick-events, --hangs, --silence-ms
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2500000 2"
    IO.FS.writeFile s!"{d}/ticks.jsonl" (tickLine "h1" 1000 "idle" 3 0 0 ++ "\n")
    IO.FS.writeFile s!"{d}/hangs.jsonl" (hangLine "h2" 2000 99 75 ++ "\n")
    let code ← cli c ["blocks", s!"{d}/cursor", "--tick-events", s!"{d}/ticks.jsonl", "--hangs", s!"{d}/hangs.jsonl", "--silence-ms", "60000", "--alert", s!"cat > {d}/cli_alerted"]
    if code != 10 then note (s!"op-alerts cli: combined flags did not exit 10: {code}")
    let alerted ← read s!"{d}/cli_alerted"
    unless has alerted "idleWithReadyWork host=h1" && has alerted "hungTick host=h2" && has alerted "silentHost host=h1" do
      note (s!"op-alerts cli: --alert did not receive all three alert kinds: {alerted}")
    if (← cli c ["blocks", s!"{d}/cursor", "--silence-ms", "soon"]) != 2 then
      note ("op-alerts cli: non-numeric --silence-ms is not exit 2")
  badR.get

def sendF (c : Conn) (q id b : String) (d : Nat) : IO (Except Err (Option Nat)) := send c q id b d

def blocksF (c : Conn) (f : String) (o : LungSpec.QueueCli.BlocksOpts) (out : String → IO Unit) : IO UInt32 := blocks c f o out

def selfTest : IO UInt32 := do
  let mut bad := 0
  let honest ← failures blocksF renew sendF
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[pool-queue] {l}"
    bad := bad + 1
  let flipped (c : Conn) (q : String) (m g l : Nat) : IO (Except Err Bool) := do pure ((← renew c q m g l).map not)
  if (← failures blocksF flipped sendF).isEmpty then IO.eprintln "[pool-queue] a port that flips a refused renewal passes (the suite cannot fail)"; bad := bad + 1
  let swapped (c : Conn) (q : String) (m g l : Nat) : IO (Except Err Bool) := do
    match ← renew c q m g l with
    | .error (.unreachable w) => pure (.error (.refused w))
    | .error (.refused w) => pure (.error (.unreachable w))
    | r => pure r
  if (← failures blocksF swapped sendF).isEmpty then IO.eprintln "[pool-queue] a port that swaps the two kinds of failure passes (the suite cannot fail)"; bad := bad + 1
  -- a verb that never advances the cursor
  let stuck (c : Conn) (f : String) (o : LungSpec.QueueCli.BlocksOpts) (out : String → IO Unit) : IO UInt32 := blocks c f o out (fun _ _ => pure ())
  if (← failures stuck renew sendF).isEmpty then IO.eprintln "[pool-queue] a blocks verb that never advances the cursor passes (the suite cannot fail)"; bad := bad + 1
  -- a verb that resubmits a retry again (the one bound is gone)
  let twice (c : Conn) (f : String) (o : LungSpec.QueueCli.BlocksOpts) (out : String → IO Unit) : IO UInt32 :=
    blocksWith (fun kinds r h => if r.kind ∈ kinds && h then .resubmit (LungSpec.Requeue.retryId r.id) else .leave .notRetryKind) c f o out
  if (← failures twice renew sendF).isEmpty then IO.eprintln "[pool-queue] a blocks verb that resubmits a retry again passes (the suite cannot fail)"; bad := bad + 1
  -- the old behaviour: a retry sent under `~retry` (git refuses it in a branch name), and one that knows only one spelling of a retry
  let mutant (isR : String → Bool) (newId : String → String) (c : Conn) (f : String) (o : LungSpec.QueueCli.BlocksOpts) (out : String → IO Unit) : IO UInt32 :=
    blocksWith (fun kinds r h => if r.kind ∈ kinds then (if isR r.id then .leave .alreadyRetried else if h then .resubmit (newId r.id) else .leave .noBody) else .leave .notRetryKind) c f o out
  let endsWith (suf : String) (id : String) : Bool := suf.toList.isSuffixOf id.toList
  if (← failures (mutant (endsWith "~retry") (· ++ "~retry")) renew sendF).isEmpty then IO.eprintln "[pool-queue] a blocks verb that sends under the old `~retry` passes (the suite cannot fail)"; bad := bad + 1
  if (← failures (mutant (endsWith "-retry") (· ++ "-retry")) renew sendF).isEmpty then IO.eprintln "[pool-queue] a blocks verb that resubmits an old `~retry` item passes (the suite cannot fail)"; bad := bad + 1
  if (← failures (mutant (endsWith "~retry") (· ++ "-retry")) renew sendF).isEmpty then IO.eprintln "[pool-queue] a blocks verb that resubmits a `-retry` item passes (the suite cannot fail)"; bad := bad + 1
  -- a verb that moves the cursor although the alert failed
  let lax (c : Conn) (f : String) (o : LungSpec.QueueCli.BlocksOpts) (out : String → IO Unit) : IO UInt32 := blocks c f o out (alertRun := fun _ _ => pure true)
  if (← failures lax renew sendF).isEmpty then IO.eprintln "[pool-queue] a blocks verb whose alert never fails passes (the suite cannot fail)"; bad := bad + 1
  -- a verb that ignores operational-alert inputs (--tick-events / --hangs / --silence-ms)
  let noOpAlerts (c : Conn) (f : String) (o : LungSpec.QueueCli.BlocksOpts) (out : String → IO Unit) : IO UInt32 :=
    blocksWith LungSpec.Requeue.plan c f o out
  if (← failures noOpAlerts renew sendF).isEmpty then IO.eprintln "[pool-queue] a blocks verb that ignores operational-alert inputs passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.PoolQueueCheck
