import Lean.Data.Json
import LungSpec.Asks
/-! The ledger: where asks come from and where their status goes (docs/decisions/0005-fleet-model.md; rung-fleet props 7).

**The queue is the chief's own record; the ledger is a reference.** An ask is *copied* into the chief's record when taken
(`take_ask`), with the ledger's issue number as data on the item. Losing the ledger loses a link, not the work (7.2). The
chief only *reads* asks and *writes status* here (a note, a decision request, a close); it never needs the ledger to resume.

Two backends, one interface:
* `file:DIR`: asks are `DIR/asks/N.json`, writes go to `DIR/out/N.log` and `DIR/decisions/N.md` (offline, testable);
* `gh:OWNER/REPO#CHARTER`: the fleet-charter convention: asks are the charter issue's native sub-issues, each opening with an
  `## Intent` and a `Done when:` line; status goes back as comments and the `<user>:awaiting-user` label. Uses the `gh` CLI.
  Writes are off unless `LUNG_LEDGER_WRITE=1` (reading is harmless; writing posts to GitHub in someone's name). -/
open Lean

namespace Lung.Ledger

/-- An ask is the spec's (`LungSpec.Asks.Ask`): how it is read (`Ask.ofJson`, `parseBody`) is the spec's too. -/
abbrev Ask := LungSpec.Asks.Ask

/-- A ledger: where asks live (the spec's `Target`: which backend, decided by `LungSpec.Asks.parseEnv`) and the `gh` command to run. Every decision (which backend, which asks, what a note is) is the
spec's (`LungSpec.Asks`); this reads the directory or runs `gh` and performs the effects it is given. -/
structure Backend where
  target : LungSpec.Asks.Target
  cmd    : String := "gh"

def Backend.file (dir : System.FilePath) : Backend := { target := .file dir.toString }

def Backend.gh (repo : String) (charter : Nat) (write : Bool) (cmd : String := "gh") : Backend := { target := .gh repo charter write, cmd }

/-- The ledger the environment names, if any (`LungSpec.Asks.parseEnv`). -/
def Backend.ofEnv : IO (Option Backend) := do
  let spec ← IO.getEnv "LUNG_LEDGER"
  let write ← IO.getEnv "LUNG_LEDGER_WRITE"
  pure ((LungSpec.Asks.parseEnv spec write).map fun target => { target })

private def runGh (cmd : String) (args : List String) : IO String := do
  let out ← IO.Process.output { cmd, args := args.toArray }
  if let some m := LungSpec.Asks.ghFailure out.exitCode args out.stderr then throw (IO.userError m)
  pure out.stdout

/-- A `gh` call that WRITES: a refusal is the spec's report on stderr (`ghFailureLine`, `gh`'s own words) and the chief carries on; a status note that could not be
posted costs a link, not the run (the queue is the chief's own record). A call that cannot be run at all (no `gh` on the path) is still a failure. -/
private def writeGh (cmd : String) (args : List String) : IO Unit := do
  let out ← IO.Process.output { cmd, args := args.toArray }
  if let some m := LungSpec.Asks.ghFailure out.exitCode args out.stderr then IO.eprintln (LungSpec.Asks.ghFailureLine m)

/-- Perform what the spec says a write is, in its order: the directory, the file, each `gh` call (a refusal is the spec's line on stderr and the rest still
happens), the line on stderr. -/
private def Backend.perform (b : Backend) (e : LungSpec.Asks.Effects) : IO Unit := do
  if let some d := e.mkdir then IO.FS.createDirAll d
  if let some (p, t) := e.append then
    let h ← IO.FS.Handle.mk p .append
    h.putStr t; h.flush
  if let some (p, t) := e.write then IO.FS.writeFile p t
  for args in e.gh do writeGh b.cmd args
  if let some m := e.warn then IO.eprintln m

/-- The open asks: what the spec says to read (`Target.reads`: the directory's files, or `gh`'s answer), and the asks it makes of it (`Target.asks`). -/
def Backend.list (b : Backend) : IO (Array Ask) := do
  let r := b.target.reads
  let mut files : List (String × String) := []
  if let some d := r.dir then
    if (← System.FilePath.pathExists d) then
      for e in (← System.FilePath.readDir d) do   -- determinism-ok: `Target.asks` takes the files in name order
        files := (e.fileName, ← IO.FS.readFile e.path) :: files
  let body ← match r.gh with
    | some args => runGh b.cmd args
    | none => pure ""
  IO.ofExcept (b.target.asks files body)

/-- Write a status note against an ask (`Target.note`). -/
def Backend.note (b : Backend) (issue : Nat) (text : String) : IO Unit := b.perform (b.target.note issue text)

/-- Ask the principal for a decision: a `## Decision required` the principal can answer without reading a thread (`Target.decision`). -/
def Backend.decision (b : Backend) (issue : Nat) (key : Nat) (text : String) : IO Unit := b.perform (b.target.decision issue key text)

/-! ## The conformance suite -/

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[ledger conformance] FAILED: {what}"
    pure c
  -- parsing an issue body: the Intent, and the Done when line
  ok := (← chk "a body's Intent and Done when are found" (LungSpec.Asks.parseBody "Intro\n## Intent\n\nAdd the thing.\n\nDone when: it exists\n" == ("Add the thing.", "it exists"))) && ok
  ok := (← chk "a body without an Intent gives an empty Intent" ((LungSpec.Asks.parseBody "Done when: x").1 == "")) && ok
  -- the file backend
  let d : System.FilePath := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/lung-ledger-{← IO.monoNanosNow}"
  IO.FS.createDirAll (d / "asks")
  IO.FS.writeFile (d / "asks" / "2.json") "{\"issue\":2,\"title\":\"B\",\"intent\":\"i2\",\"done_when\":\"d2\",\"open\":true}"
  IO.FS.writeFile (d / "asks" / "1.json") "{\"issue\":1,\"title\":\"A\",\"intent\":\"i1\",\"done_when\":\"d1\",\"open\":true}"
  IO.FS.writeFile (d / "asks" / "3.json") "{\"issue\":3,\"title\":\"C\",\"intent\":\"i3\",\"done_when\":\"d3\",\"open\":false}"
  let fb := Backend.file d
  let asks ← fb.list
  ok := (← chk "the file ledger lists the open asks, in issue order" (asks.map (·.issue) == #[1, 2])) && ok
  fb.note 1 "first"; fb.note 1 "second"
  ok := (← chk "notes are appended in order" ((← IO.FS.readFile (d / "out" / "1.log")) == "first\nsecond\n")) && ok
  fb.decision 2 7 "Which colour?"
  ok := (← chk "a decision is written whole, with its key" ((← IO.FS.readFile (d / "decisions" / "2-7.md")).contains "key 7" && (← IO.FS.readFile (d / "decisions" / "2-7.md")).contains "Which colour?")) && ok
  -- the gh backend, against a shim that answers the sub-issues call and logs every other call
  let shim := d / "gh"
  let log := d / "gh.log"
  let json := "[{\"number\":5,\"state\":\"open\",\"title\":\"T5\",\"body\":\"## Intent\\n\\nDo five.\\n\\nDone when: five done\"},{\"number\":6,\"state\":\"closed\",\"title\":\"T6\",\"body\":\"x\"}]"
  IO.FS.writeFile shim ("#!/usr/bin/env bash\nif [ \"$1\" = api ]; then echo '" ++ json ++ "'; else echo \"$@\" >> " ++ log.toString ++ "; fi\n")
  IO.setAccessRights shim { user := { read := true, write := true, execution := true } }   -- chmod +x: owner only, as the mode argument the shim needs
  let off := Backend.gh "o/r" 1 false shim.toString
  let on := Backend.gh "o/r" 1 true shim.toString
  let ga ← off.list
  ok := (← chk "the gh ledger lists the open sub-issues with their Intent and Done when" (ga.size == 1 && ga[0]!.issue == 5 && ga[0]!.intent == "Do five." && ga[0]!.doneWhen == "five done")) && ok
  off.note 5 "quiet"; off.decision 5 1 "q"
  ok := (← chk "with writes off the gh ledger posts nothing" (!(← log.pathExists))) && ok
  on.note 5 "posted"
  ok := (← chk "with writes on a note is a comment" ((← IO.FS.readFile log).contains "issue comment 5")) && ok
  on.decision 5 2 "q2"
  ok := (← chk "a decision is a comment and the awaiting-user label" ((← IO.FS.readFile log).contains "--add-label awaiting-user")) && ok
  -- a WRITE that gh refuses (a label the repository does not have) is the spec's report on stderr, never an exception that ends the chief
  let shim3 := d / "gh3"
  IO.FS.writeFile shim3 "#!/usr/bin/env bash\necho 'could not add label: awaiting-user not found' >&2\nexit 1\n"
  IO.setAccessRights shim3 { user := { read := true, write := true, execution := true } }
  let refused := Backend.gh "o/r" 1 true shim3.toString
  let (said, _) ← IO.FS.withIsolatedStreams (do refused.decision 5 1 "q"; pure "")
  ok := (← chk s!"a write gh refuses is reported on stderr in gh's own words, not thrown ({said.trimAscii})" (said.contains "could not add label: awaiting-user not found" && said.contains "[ledger]")) && ok
  -- a charter of more than one page: `gh api --paginate` prints one array per page (35 sub-issues: pages of 30 and 5), and every one is listed, in order
  let item (n : Nat) : String := "{\"number\":" ++ toString n ++ ",\"state\":\"open\",\"title\":\"T\",\"body\":\"## Intent\\n\\nDo it.\\n\\nDone when: done\"}"
  let page (lo hi : Nat) : String := "[" ++ ",".intercalate ((List.range (hi - lo)).map fun i => item (lo + i)) ++ "]"
  let shim2 := d / "gh2"
  IO.FS.writeFile shim2 ("#!/usr/bin/env bash\necho '" ++ page 1 31 ++ "'\necho '" ++ page 31 36 ++ "'\n")
  IO.setAccessRights shim2 { user := { read := true, write := true, execution := true } }
  let big ← (Backend.gh "o/r" 1 false shim2.toString).list
  ok := (← chk "a charter of two pages (35 sub-issues) is listed whole, in order" (big.size == 35 && big.map (·.issue) == (Array.range 35).map (· + 1))) && ok
  if ok then IO.println "ledger conformance: file and gh backends keep the contract (open asks in order, notes, decisions, writes off by default): ok"; return 0
  else return 1

end Lung.Ledger
