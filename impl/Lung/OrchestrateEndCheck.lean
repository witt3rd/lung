import Lung.OrchestrateEnd
/-! # The read-a-run's-end port against real journals

Every journal here is written by the journal's own writer (`Lung.Jnl.Journal.open`, the fenced and signed writer a run uses) into a temp directory, then
read back read-only by the port: the checks are on what the spec's own readers make of the records, never on a hand-written journal text. (a) A `done`
end and two priced calls read as that end, their exact picodollar sum, and a known total. (b) A call that got a reply with no cost makes the sum a LOWER
BOUND (`spentKnown` false), while a call that FAILED (no reply, so nothing spent) leaves it known. (c) A journal with no outcome record reads as the
defined state `none`, and so does a path holding no journal at all. (d) Under the round switch the LAST round end answers and the run's own end is not
it; without the switch the run's end answers and every round end is ignored. The suite shows it can fail: a reader that ignores the round flag and one
that reports every sum as known are each caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.OrchestrateEndCheck
open LungSpec LungSpec.CallNumbers Lung.OrchestrateEnd
open VbmWork (Outcome)

/-- One call's numbers: `ok` (a reply arrived) and `pico` (what it cost) are the two fields the spend reading looks at; the rest are a plausible step, so a
record read back is a record a run would write. -/
def call (ok : Bool) (pico : Option Nat) : Rec :=
  .call ({ ok := ok, prompt := 3, cached := 1, completion := 2, reasoning := none, units := 4, modelMs := 5, harnessMs := 6, waitMs := 0,
           calls := 0, tools := Tools.none, wall := 1700000000000, mono := 7, provider := some "mock", pico := pico } : Call)

/-- Write a journal holding exactly these records, and its path: the journal's own writer, fresh (an empty log), fenced and signed as a run's is. -/
def writeJournal (tmp name : String) (es : List LungSpec.Entry) : IO String := do
  let path := s!"{tmp}/{name}.journal"
  if ← System.FilePath.pathExists path then IO.FS.removeFile path
  let (j, _) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (fresh := true)
  for e in es do j.append e
  j.release
  pure path

/-- The body `checks` runs in a fresh temp directory: every expectation, given a reader; the lines it returns are the ones that failed. -/
def body (tmp : String) (read : String → Bool → IO End) : IO (List String) := do
  let mut bad : List String := []
  -- (a) a run's end and two priced calls: that outcome, the exact sum, and the sum is all of it
  let doneO := Outcome.done []
  let pa ← writeJournal tmp "a" [Rec.toEntry (call true (some 7)), Rec.toEntry (call true (some 5)), LungSpec.Outcome.record doneO]
  let ea ← read pa false
  if ea.outcome != some doneO then bad := bad ++ [s!"(a) the run's end reads as {repr ea.outcome}, not the `done` outcome the journal records"]
  if ea.spent != 12 then bad := bad ++ [s!"(a) the spend reads as {ea.spent} picodollars, not the 7 + 5 the two records hold"]
  unless ea.spentKnown do bad := bad ++ ["(a) a run whose every reply carries its cost reads as a lower bound"]
  -- (b) a reply with no cost makes the total a lower bound; a FAILED call spent nothing and does not
  let pb ← writeJournal tmp "b" [Rec.toEntry (call true (some 3)), Rec.toEntry (call true none)]
  let eb ← read pb false
  if eb.spentKnown then bad := bad ++ ["(b) a reply with no cost was read as a known total"]
  if eb.spent != 3 then bad := bad ++ [s!"(b) the lower bound reads as {eb.spent} picodollars, not the 3 of the one priced call"]
  let pf ← writeJournal tmp "b-failed" [Rec.toEntry (call true (some 3)), Rec.toEntry (call false none)]
  let ef ← read pf false
  unless ef.spentKnown do bad := bad ++ ["(b) a call that failed (no reply, so no cost) made the total a lower bound"]
  if ef.spent != 3 then bad := bad ++ [s!"(b) with a failed call the spend reads as {ef.spent} picodollars, not the 3 of the priced one"]
  -- (c) no outcome record, and no journal at all: the defined state `none`
  let pc ← writeJournal tmp "c" [Rec.toEntry (call true (some 2))]
  let ec ← read pc false
  if ec.outcome.isSome then bad := bad ++ [s!"(c) a journal with no outcome record read as {repr ec.outcome}"]
  if ec.spent != 2 then bad := bad ++ [s!"(c) its spend reads as {ec.spent} picodollars, not 2"]
  let en ← read s!"{tmp}/never-written.journal" false
  if en.outcome.isSome || en.spent != 0 || !en.spentKnown then
    bad := bad ++ [s!"(c) a path holding no journal reads as {repr en.outcome} / {en.spent} / {en.spentKnown}, not none / 0 / known"]
  -- (d) the round switch: a run end is final in both modes (the agent writes one itself when its money stops it); with only round ends, the LAST one answers under the switch and none without it
  let r1 := Outcome.done []
  let r2 := Outcome.blocked .noFinish "the final call made no valid finish" []
  let runEnd := Outcome.doneWithAssumptions ["the values are out of scope"] []
  let pd ← writeJournal tmp "d"
    [LungSpec.Session.roundRecord r1, LungSpec.Session.roundRecord r2, LungSpec.Outcome.record runEnd]
  let roundEnd ← read pd true
  if roundEnd.outcome != some runEnd then
    bad := bad ++ [s!"(d) with round the end reads as {repr roundEnd.outcome}, not the run's own final end {repr (some runEnd)}"]
  let pr ← writeJournal tmp "d-rounds" [LungSpec.Session.roundRecord r1, LungSpec.Session.roundRecord r2]
  let onlyRounds ← read pr true
  if onlyRounds.outcome != some r2 then
    bad := bad ++ [s!"(d) with round and only round ends, the end reads as {repr onlyRounds.outcome}, not the LAST round end's {repr (some r2)}"]
  let noRounds ← read pr false
  if noRounds.outcome.isSome then bad := bad ++ ["(d) without round, round ends were read as the run's end"]
  -- (e) a money stop is the agent's own run end: under the round switch it must still be read (it was read as no end, and recorded as `noFinish`)
  let stop := Outcome.blocked .unpriced "a model call's cost cannot be known" []
  let pe ← writeJournal tmp "e" [Rec.toEntry (call true (some 3)), LungSpec.Outcome.record stop]
  let stopped ← read pe true
  if stopped.outcome != some stop then bad := bad ++ [s!"(e) a money stop under the round switch reads as {repr stopped.outcome}, not {repr (some stop)}"]
  let runObtained ← read pd false
  if runObtained.outcome != some runEnd then
    bad := bad ++ [s!"(d) without round the end reads as {repr runObtained.outcome}, not the run's own {repr (some runEnd)}"]
  pure bad

/-- Every expectation the port must meet, given a reader; the lines it returns are the ones that failed. The temp directory it writes the journals in goes
whatever happens (a writer that throws leaves no directory behind). -/
def checks (read : String → Bool → IO End) : IO (List String) := do
  let tmp := (← IO.FS.createTempDir).toString
  try
    body tmp read
  finally
    IO.FS.removeDirAll tmp

/-- (d) The agent's own key. A run's journal is signed with the key in the agent's home (`LUNG_HOME=<scratch>/home`), not the host's: the harness reads it
with that home, and with the ambient key alone it is refused (the failure this pins: every run's read crashed, "the mac does not match"). -/
def runKey : IO (List String) := do
  let tmp := (← IO.FS.createTempDir).toString
  try
    let home := s!"{tmp}/home"
    IO.FS.createDirAll home
    IO.FS.writeFile s!"{home}/journal.key" (String.ofList (List.replicate 64 'a'))
    let path := s!"{tmp}/run.journal"
    let (j, _) ← Lung.Jnl.Journal.open (← Lung.Jnl.fileLogFenced path) (some path) (fresh := true) (keyHome := some home)
    j.append (Rec.toEntry (call true (some 9)))
    j.release
    let mut bad : List String := []
    let withHome ← (readEnd path false (some home)).toBaseIO
    match withHome with
    | .ok e => if e.spent != 9 then bad := bad ++ [s!"(d) the run's journal read with the run's home reads {e.spent} picodollars, not 9"]
    | .error e => bad := bad ++ [s!"(d) the run's journal is refused with the run's own home: {e}"]
    let ambient ← (readEnd path false none).toBaseIO
    if let .ok _ := ambient then bad := bad ++ ["(d) the run's journal is accepted with the host's key (the verification checks nothing)"]
    pure bad
  finally
    IO.FS.removeDirAll tmp

def selfTest : IO UInt32 := do
  let mut bad := 0
  let keyed ← runKey
  unless keyed.isEmpty do
    for l in keyed do IO.eprintln s!"[orchestrate-end] {l}"
    bad := bad + 1
  let honest ← checks readEnd
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[orchestrate-end] {l}"
    bad := bad + 1
  -- the suite can fail: a reader that ignores the round flag, and one that reports every sum as known
  let ignoresRound (journal : String) (_ : Bool) : IO End := readEnd journal false
  if (← checks ignoresRound).isEmpty then
    IO.eprintln "[orchestrate-end] a reader that ignores the round flag passes (the suite cannot fail)"
    bad := bad + 1
  let dropsKnown (journal : String) (round : Bool) : IO End := do
    let e ← readEnd journal round
    pure { e with spentKnown := true }
  if (← checks dropsKnown).isEmpty then
    IO.eprintln "[orchestrate-end] a reader that drops spentKnown (every sum reported as known) passes (the suite cannot fail)"
    bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.OrchestrateEndCheck
