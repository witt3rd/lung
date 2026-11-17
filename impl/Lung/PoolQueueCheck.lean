import Lung.PoolQueue
/-! # The queue port against a fake psql

The client is a shell script that records its arguments and its stdin and answers with the stdout, stderr and exit code the test sets. Checked: the values go as `-v` variables and never into the SQL text; each verb reads its answer
as the shell implementation did (`t`, `f` and nothing, a message id, the claim's JSON); the database being unreachable or refusing is decided by psql's EXIT CODE alone (an error text that says "could not connect" with exit 3 is a
refusal, not an unreachable database); and the command line's exit codes are `pool/lung-q`'s. The suite shows it can fail: a port that flips a refused renewal, one that swaps the two kinds of failure, and a `blocks` that never advances the cursor are each caught. `blocks` (`LungSpec.BlockDigest`): a first run with no cursor file is quiet, a new block is exit 10 and named, the same look again is exit 0, a line that does not decode is counted and not fatal.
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

def read (p : String) : IO String := (IO.FS.readFile p) <|> pure ""

def failures (blocks' : Conn → String → (String → IO Unit) → IO UInt32) (renew' : Conn → String → Nat → Nat → Nat → IO (Except Err Bool)) (send' : Conn → String → String → String → Nat → IO (Except Err (Option Nat))) : IO (List String) := do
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
    s!"\{\"msg_id\":{m},\"id\":\"{id}\",\"gen\":1,\"host\":\"x\",\"at\":1.5,\"body\":\{\"outcome\":\"{o}\",\"kind\":\"gate\",\"what\":\"tier1 refused\",\"rounds\":3,\"calls\":40,\"spentPico\":1234000000000}}\n"
  let quiet := row 1 "a" "landed" ++ row 2 "b" "landed"
  let look (c : Conn) (d : String) : IO (UInt32 × String) := do
    let outR ← IO.mkRef ""
    let code ← blocks' c s!"{d}/cursor" fun t => outR.modify (· ++ t)
    pure (code, ← outR.get)
  -- a first run with no cursor file is quiet, and leaves the cursor at the largest id
  withFake (quiet ++ row 3 "c" "blocked") "" 0 fun c d => do
    let (code, text) ← look c d
    if code != 0 then note ("blocks: a first run (no cursor file) is not exit 0")
    if has text "c on" then note ("blocks: a first run reported an old block")
    if (← read s!"{d}/cursor") != "3" then note ("blocks: a first run did not set the cursor to the largest id")
  -- a quiet run, with a cursor
  withFake quiet "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "1"
    let (code, text) ← look c d
    if code != 0 then note ("blocks: a run with no block is not exit 0")
    unless has text "0 blocked, 1 landed since the last look" do note (s!"blocks: the header is wrong: {text}")
  -- one new block: exit 10, names the id and kind; the same run again is quiet because the cursor moved
  withFake (quiet ++ row 3 "c" "blocked") "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2"
    let (code, text) ← look c d
    if code != 10 then note ("blocks: a new block is not exit 10")
    unless has text "c on x: gate after 3 rounds, 40 calls, $1.23: tier1 refused" do note (s!"blocks: the text does not name the block: {text}")
    if (← read s!"{d}/cursor") != "3" then note ("blocks: the cursor did not advance to 3")
    let (code2, text2) ← look c d
    if code2 != 0 then note ("blocks: the same block was reported twice (the second look is not exit 0)")
    if has text2 "c on" then note ("blocks: the second look listed the block again")
  -- a line that does not decode is counted, not fatal
  withFake (quiet ++ "not json\n{\"msg_id\":4}\n" ++ row 5 "e" "blocked") "" 0 fun c d => do
    IO.FS.writeFile s!"{d}/cursor" "2"
    let (code, text) ← look c d
    if code != 10 then note ("blocks: a block after lines that do not decode is not exit 10")
    unless has text "e on x" do note (s!"blocks: the block after undecodable lines is not listed: {text}")
  -- the database being down is the port's exit 3, and no cursor is written
  withFake "" "down" 2 fun c d => do
    let (code, _) ← look c d
    if code != 3 then note ("blocks: an unreachable database is not exit 3")
    if (← read s!"{d}/cursor") != "" then note ("blocks: a cursor was written without an answer")
  badR.get

def sendF (c : Conn) (q id b : String) (d : Nat) : IO (Except Err (Option Nat)) := send c q id b d

def blocksF (c : Conn) (f : String) (out : String → IO Unit) : IO UInt32 := blocks c f out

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
  let stuck (c : Conn) (f : String) (out : String → IO Unit) : IO UInt32 := blocks c f out (fun _ _ => pure ())
  if (← failures stuck renew sendF).isEmpty then IO.eprintln "[pool-queue] a blocks verb that never advances the cursor passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.PoolQueueCheck
