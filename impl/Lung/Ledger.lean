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
  | gh (repo : String) (charter : Nat) (write : Bool)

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
        pure (n.toNat?.map fun c => .gh repo c w)
      | _ => pure none
    else pure none

private def runGh (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "gh", args }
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
  | .gh repo charter _ => do
    let body ← runGh #["api", s!"repos/{repo}/issues/{charter}/sub_issues", "--paginate"]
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
  | .gh repo _ write => do
    if write then discard <| runGh #["issue", "comment", toString issue, "--repo", repo, "--body", text]
    else IO.eprintln s!"[ledger] (writes off) would comment on #{issue}: {text.take 80}"

/-- Ask the principal for a decision: a `## Decision required` the principal can answer without reading a thread. -/
def Backend.decision (b : Backend) (issue : Nat) (key : Nat) (text : String) : IO Unit :=
  match b with
  | .file dir => do
    IO.FS.createDirAll (dir / "decisions")
    IO.FS.writeFile (dir / "decisions" / s!"{issue}-{key}.md") s!"## Decision required (key {key})\n\n{text}\n"
  | .gh repo _ write => do
    if write then
      discard <| runGh #["issue", "comment", toString issue, "--repo", repo, "--body", s!"## Decision required (key {key})\n\n{text}"]
      discard <| runGh #["issue", "edit", toString issue, "--repo", repo, "--add-label", "awaiting-user"]
    else IO.eprintln s!"[ledger] (writes off) would request decision {key} on #{issue}"

end Lung.Ledger
