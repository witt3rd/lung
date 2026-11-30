import LeanJson.Compat
import LungSpec.Charter
/-! # The charter gate: every `docs/charters/*.json` decodes, and no two files name the same project (decision 0060)

A steward reads its project's charter at every wake, and the charters are the owner's mutable data, so a charter broken by an edit must fail Tier 1 and not be found by a steward at its next wake. This suite reads every
`docs/charters/*.json` (the working directory is the repository root, as for the other suites that read the tree), runs `LungSpec.Charter.decode` on each, and then checks that no project is named by two files. A new
file in the directory is picked up with no registration. It passes only if every file decodes and the projects are distinct, and prints `[charters] N files, M goals, total budget P pico per window`.

The total adds the budgets whose windows are equal. When the windows of the budgets differ, the total is only of the budgets in the window of the first budgeted file (files in name order) and the line says that the windows
differ, naming the budgets left out; no sum is made across different windows.

Test code: not part of what `lung-agent` executes. Nothing is parsed from prose: the files are JSON against a decoder. It shows it can fail with three mutants built in memory: a file with no project (refused, naming
`project`), a budget whose amount is not a number (refused, naming `budget.amountPico`) and a project named by two files (each file alone decodes; the refusal names the project and both file names). -/
namespace Lung.CharterCheck
open LeanJson.Compat LungSpec.Charter

/-- The directory of the charter files. -/
def dir : System.FilePath := "docs/charters"

/-- Why the set of files is refused. -/
inductive Why where
  /-- A file does not decode (file name, refusal). -/
  | undecodable (file : String) (r : Refusal)
  /-- A project is named by two files (project, first file, second file). -/
  | duplicateProject (project first second : String)
  deriving DecidableEq, Repr

/-- What the files hold, when all of them are accepted. -/
structure Summary where
  /-- The number of files. -/
  files : Nat
  /-- The number of goals in all of them. -/
  goals : Nat
  /-- The budgets, as (window seconds, amount pico), in file order. -/
  budgets : List (Nat × Nat)
  deriving Repr

/-- The first project named again by a later file: (project, earlier file, later file). -/
def firstDuplicate : List (String × Charter) → Option (String × String × String)
  | [] => none
  | (n, c) :: rest =>
    match rest.find? (fun (_, d) => d.project == c.project) with
    | some (m, _) => some (c.project, n, m)
    | none => firstDuplicate rest

/-- Judge named documents: each decodes, and no project is named twice. -/
def judge (docs : List (String × Json)) : Except Why Summary := do
  let mut cs : List (String × Charter) := []
  for (n, j) in docs do
    match decode j with
    | .error r => throw (.undecodable n r)
    | .ok c => cs := cs ++ [(n, c)]
  match firstDuplicate cs with
  | some (p, a, b) => throw (.duplicateProject p a b)
  | none => pure ()
  pure ⟨cs.length, (cs.map (fun (_, c) => c.goals.length)).foldl (· + ·) 0,
    cs.filterMap (fun (_, c) => c.budget.map (fun b => (b.windowSeconds, b.amountPico)))⟩

/-- The total of the budgets in the window of the first budget, and the budgets left out because their window differs. -/
def total (s : Summary) : Nat × Nat × Nat :=
  match s.budgets with
  | [] => (0, 0, 0)
  | (w, _) :: _ =>
    let same := s.budgets.filter (fun b => b.1 == w)
    (w, (same.map (·.2)).foldl (· + ·) 0, s.budgets.length - same.length)

/-- The charter files, sorted by name, parsed; or why they cannot be read. -/
def readDocs : IO (Except String (List (String × Json))) := do
  let entries ← try dir.readDir catch _ => return .error s!"{dir} cannot be read"
  let names := (entries.toList.map (·.fileName)).filter (·.endsWith ".json")
  let sorted := (names.toArray.qsort (fun a b => a < b)).toList
  let mut docs : List (String × Json) := []
  for n in sorted do
    let text ← try IO.FS.readFile (dir / n) catch _ => return .error s!"{n} cannot be read"
    match Json.parse text with
    | .ok j => docs := docs ++ [(n, j)]
    | .error e => return .error s!"{n} is not JSON: {e}"
  return .ok docs

/-- The report line for a summary. -/
def report (s : Summary) : String :=
  let (w, sum, left) := total s
  let base := s!"[charters] {s.files} files, {s.goals} goals, total budget {sum} pico per window"
  if left == 0 then base
  else s!"{base} of {w} seconds: the windows differ, {left} budgets in other windows are not added"

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef 0
  let expect := fun (what : String) (ok : Bool) => do
    if !ok then IO.eprintln s!"[charters] FAILED: {what}"; badR.modify (· + 1)
  -- the mutants: each must be refused, with its reason
  let good := fun (p : String) (amount : Json) =>
    Json.mkObj [("project", p), ("repoUrl", "u"), ("version", 1),
      ("budget", Json.mkObj [("amountPico", amount), ("windowSeconds", 10)])]
  let noProject := Json.mkObj [("repoUrl", "u"), ("version", 1)]
  expect "a file with no project is refused, naming project" (match judge [("a.json", noProject)] with
    | .error (.undecodable "a.json" (.missing "project")) => true
    | _ => false)
  expect "a budget with a non-number amount is refused, naming budget.amountPico" (match judge [("a.json", good "p" "many")] with
    | .error (.undecodable "a.json" (.wrongType "budget.amountPico")) => true
    | _ => false)
  expect "each file of the duplicate decodes alone" ((decode (good "p" 5)).toOption.isSome && (decode (good "p" 7)).toOption.isSome)
  expect "a project named by two files is refused, naming the project and both files" (match judge [("a.json", good "p" 5), ("q.json", good "q" 1), ("b.json", good "p" 7)] with
    | .error (.duplicateProject "p" "a.json" "b.json") => true
    | _ => false)
  expect "the control: distinct projects decode, with their goals and budgets counted" (match judge [("a.json", good "p" 5), ("b.json", good "q" 7)] with
    | .ok s => s.files == 2 && s.goals == 0 && (total s).2.1 == 12 && (total s).2.2 == 0
    | _ => false)
  expect "windows that differ are not added across, and the report says so" (match judge [("a.json", good "p" 5),
      ("b.json", Json.mkObj [("project", "q"), ("repoUrl", "u"), ("version", 1),
        ("budget", Json.mkObj [("amountPico", 9), ("windowSeconds", 20)])])] with
    | .ok s => (total s) == (10, 5, 1)
    | _ => false)
  -- the real files
  let mut line := ""
  match ← readDocs with
  | .error why => IO.eprintln s!"[charters] FAILED: {why}"; badR.modify (· + 1)
  | .ok docs =>
    expect s!"{dir} holds at least one .json file" (!docs.isEmpty)
    match judge docs with
    | .ok s => line := report s
    | .error (.undecodable n r) => IO.eprintln s!"[charters] FAILED: {n}: {repr r}"; badR.modify (· + 1)
    | .error (.duplicateProject p a b) => IO.eprintln s!"[charters] FAILED: project {p} is named by both {a} and {b}"; badR.modify (· + 1)
  let bad ← badR.get
  if bad == 0 then
    IO.println line
    IO.println "charter check: every docs/charters/*.json decodes and no project is named twice; a file with no project, a non-number budget amount and a duplicate project are each refused: ok"
    return 0
  else
    IO.eprintln s!"[charters] {bad} checks failed"
    return 1

end Lung.CharterCheck
