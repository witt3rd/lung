import LeanJson.Compat
import LungSpec.Backlog
/-! # The backlog gate: every `docs/backlog/*.json` decodes, and the ids are unique across the files (decision 0053, duties 2 to 5)

`LungSpec.Backlog.decode` refuses a duplicate id, a dependency on an unknown id and a dependency cycle, but only within the one document it is given. The steward's backlog is several files (one per area), and each file's
`deps` name only entries of its own file, so the one failure a per-file decode cannot see is the SAME id in two files. This suite reads every `docs/backlog/*.json` (the working directory is the repository root, as for the other
suites that read the tree), decodes each file alone (which also refuses a dependency on an entry of another file: it is an unknown id there), then decodes the concatenation of all the arrays (which refuses an id used in two
files). It passes only if all of that decodes, and prints `[backlog] N entries in M files`.

Test code: not part of what `lung-agent` executes. Nothing is parsed from prose: the files are JSON against a decoder. It shows it can fail with three mutants built in memory: a dependency cycle, a dependency on an unknown
id (each refused, the refusal naming the id) and one id in two files (each file alone decodes; only the concatenation refuses). -/
namespace Lung.BacklogCheck
open LeanJson.Compat LungSpec.Backlog

/-- The directory of the backlog files. -/
def dir : System.FilePath := "docs/backlog"

/-- The label of the concatenated decoding in a refusal. -/
def together : String := "all files together"

/-- Judge named documents: each decodes alone, then their concatenation decodes. The answer is the entry count, or the first refusal with where it came from. -/
def judge (docs : List (String × Json)) : Except (String × Refusal) Nat := do
  for (n, j) in docs do
    match decode j with
    | .error r => throw (n, r)
    | .ok _ => pure ()
  let all := Json.arr (docs.foldl (fun acc (_, j) => match j with | .arr a => acc ++ a | _ => acc) #[])
  match decode all with
  | .error r => throw (together, r)
  | .ok b => pure b.entries.length

/-- The backlog files, sorted by name, parsed; or why they cannot be read. -/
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

def selfTest : IO UInt32 := do
  let badR ← IO.mkRef 0
  let expect := fun (what : String) (ok : Bool) => do
    if !ok then IO.eprintln s!"[backlog] FAILED: {what}"; badR.modify (· + 1)
  -- the mutants: each must be refused, naming the id
  let cyc := [("a.json", Json.arr #[ej "a" [] ["b"] 1, ej "b" [] ["a"] 1])]
  expect "a dependency cycle is refused, naming an id of the cycle" (match judge cyc with
    | .error (_, .cycle i) => i == "a" || i == "b"
    | _ => false)
  let unk := [("a.json", Json.arr #[ej "a" [] ["zz"] 1])]
  expect "a dependency on an unknown id is refused, naming the entry and the id" (match judge unk with
    | .error (_, .unknownDep "a" "zz") => true
    | _ => false)
  let fileA := Json.arr #[ej "x-1" ["f"] [] 1]
  let fileB := Json.arr #[ej "x-1" ["g"] [] 2]
  expect "each file of the duplicate decodes alone" ((decode fileA).toOption.isSome && (decode fileB).toOption.isSome)
  expect "one id in two files is refused by the concatenation, naming the id" (match judge [("a.json", fileA), ("b.json", fileB)] with
    | .error (w, .duplicate "x-1") => w == together
    | _ => false)
  expect "a dependency on an entry of another file is refused (it is unknown in its own file)" (match judge [("a.json", Json.arr #[ej "p" [] [] 1]), ("b.json", Json.arr #[ej "q" [] ["p"] 2])] with
    | .error ("b.json", .unknownDep "q" "p") => true
    | _ => false)
  expect "the control: two files with distinct ids decode, two entries" (match judge [("a.json", fileA), ("b.json", Json.arr #[ej "y-1" ["g"] ["z-1"] 2, ej "z-1" [] [] 1])] with
    | .ok n => n == 3
    | _ => false)
  -- the real files
  let mut count := 0
  let mut files := 0
  match ← readDocs with
  | .error why => IO.eprintln s!"[backlog] FAILED: {why}"; badR.modify (· + 1)
  | .ok docs =>
    files := docs.length
    expect s!"{dir} holds at least one .json file" (!docs.isEmpty)
    match judge docs with
    | .ok n => count := n
    | .error (w, r) => IO.eprintln s!"[backlog] FAILED: {w}: {repr r}"; badR.modify (· + 1)
  let bad ← badR.get
  if bad == 0 then
    IO.println s!"[backlog] {count} entries in {files} files"
    IO.println "backlog check: every docs/backlog/*.json decodes and the ids are unique across the files; a cycle, an unknown dependency and a duplicate id across files are each refused: ok"
    return 0
  else
    IO.eprintln s!"[backlog] {bad} checks failed"
    return 1

end Lung.BacklogCheck
