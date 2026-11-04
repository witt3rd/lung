import Lean.Data.Json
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

structure Ask where
  issue    : Nat
  title    : String
  intent   : String
  doneWhen : String
  open_    : Bool := true
  deriving Inhabited

def Ask.toJson (a : Ask) : Json :=
  Json.mkObj [("issue", a.issue), ("title", a.title), ("intent", a.intent), ("done_when", a.doneWhen), ("open", a.open_)]

def Ask.ofJson (j : Json) : Option Ask := do
  let s (k : String) : String := ((j.getObjVal? k).toOption.bind (·.getStr?.toOption)).getD ""
  pure { issue := ← (j.getObjVal? "issue").toOption.bind (·.getNat?.toOption), title := s "title", intent := s "intent",
         doneWhen := s "done_when", open_ := ((j.getObjVal? "open").toOption.bind (·.getBool?.toOption)).getD true }

/-- Pull `## Intent` and `Done when:` out of an issue body (the charter convention): the first non-empty line under the
heading is the intent, the line starting `Done when:` is the criterion. Missing pieces stay empty, never guessed. -/
def parseBody (body : String) : String × String :=
  let ls := body.splitOn "\n"
  let after := (ls.dropWhile fun l => !(l.trimAscii.toString.startsWith "## Intent")).drop 1
  let intent := ((after.filter fun l => !l.trimAscii.isEmpty && !l.trimAscii.toString.startsWith "Done when:").head?).getD ""
  let done := ((ls.filter fun l => l.trimAscii.toString.startsWith "Done when:").head?).getD ""
  (intent.trimAscii.toString, (done.trimAscii.toString.drop 10).trimAscii.toString)

inductive Backend
  | file (dir : System.FilePath)
  | gh (repo : String) (charter : Nat) (write : Bool) (cmd : String := "gh")

def Backend.ofEnv : IO (Option Backend) := do
  match ← IO.getEnv "LUNG_LEDGER" with
  | none => pure none
  | some spec =>
    if spec.startsWith "file:" then pure (some (.file ((spec.drop 5).toString)))
    else if spec.startsWith "gh:" then
      let rest := (spec.drop 3).toString
      match rest.splitOn "#" with
      | [repo, n] =>
        let w := (← IO.getEnv "LUNG_LEDGER_WRITE").isSome
        pure (n.toNat?.map fun c => .gh repo c w "gh")
      | _ => pure none
    else pure none

private def runGh (cmd : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd, args }
  if out.exitCode != 0 then throw (IO.userError s!"gh {args[0]!} failed: {out.stderr.trimAscii}")
  pure out.stdout

/-- The open asks. -/
def Backend.list : Backend → IO (Array Ask)
  | .file dir => do
    let d := dir / "asks"
    if !(← d.pathExists) then return #[]
    let mut out := #[]
    for e in (← d.readDir) do
      if let .ok j := Json.parse (← IO.FS.readFile e.path) then
        if let some a := Ask.ofJson j then if a.open_ then out := out.push a
    pure (out.qsort (·.issue < ·.issue))
  | .gh repo charter _ cmd => do
    let body ← runGh cmd #["api", s!"repos/{repo}/issues/{charter}/sub_issues", "--paginate"]
    let j ← IO.ofExcept (Json.parse body)
    let arr := (j.getArr?.toOption).getD #[]
    pure (arr.filterMap fun i => do
      let n ← (i.getObjVal? "number").toOption.bind (·.getNat?.toOption)
      let st := ((i.getObjVal? "state").toOption.bind (·.getStr?.toOption)).getD "open"
      guard (st == "open")
      let (intent, done) := parseBody (((i.getObjVal? "body").toOption.bind (·.getStr?.toOption)).getD "")
      pure { issue := n, title := ((i.getObjVal? "title").toOption.bind (·.getStr?.toOption)).getD "", intent, doneWhen := done })

/-- Write a status note against an ask. -/
def Backend.note (b : Backend) (issue : Nat) (text : String) : IO Unit :=
  match b with
  | .file dir => do
    IO.FS.createDirAll (dir / "out")
    let h ← IO.FS.Handle.mk (dir / "out" / s!"{issue}.log") .append
    h.putStr (text ++ "\n"); h.flush
  | .gh repo _ write cmd => do
    if write then discard <| runGh cmd #["issue", "comment", toString issue, "--repo", repo, "--body", text]
    else IO.eprintln s!"[ledger] (writes off) would comment on #{issue}: {text.take 80}"

/-- Ask the principal for a decision: a `## Decision required` the principal can answer without reading a thread. -/
def Backend.decision (b : Backend) (issue : Nat) (key : Nat) (text : String) : IO Unit :=
  match b with
  | .file dir => do
    IO.FS.createDirAll (dir / "decisions")
    IO.FS.writeFile (dir / "decisions" / s!"{issue}-{key}.md") s!"## Decision required (key {key})\n\n{text}\n"
  | .gh repo _ write cmd => do
    if write then
      discard <| runGh cmd #["issue", "comment", toString issue, "--repo", repo, "--body", s!"## Decision required (key {key})\n\n{text}"]
      discard <| runGh cmd #["issue", "edit", toString issue, "--repo", repo, "--add-label", "awaiting-user"]
    else IO.eprintln s!"[ledger] (writes off) would request decision {key} on #{issue}"

/-! ## The conformance suite -/

def selfTest : IO UInt32 := do
  let mut ok := true
  let chk (what : String) (c : Bool) : IO Bool := do
    unless c do IO.eprintln s!"[ledger conformance] FAILED: {what}"
    pure c
  -- parsing an issue body: the Intent, and the Done when line
  ok := (← chk "a body's Intent and Done when are found" (parseBody "Intro\n## Intent\n\nAdd the thing.\n\nDone when: it exists\n" == ("Add the thing.", "it exists"))) && ok
  ok := (← chk "a body without an Intent gives an empty Intent" ((parseBody "Done when: x").1 == "")) && ok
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
  discard <| IO.Process.output { cmd := "chmod", args := #["+x", shim.toString] }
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
  if ok then IO.println "ledger conformance: file and gh backends keep the contract (open asks in order, notes, decisions, writes off by default): ok"; return 0
  else return 1

end Lung.Ledger
