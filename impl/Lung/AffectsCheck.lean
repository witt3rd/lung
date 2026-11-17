import LungSpec.Affects
/-! # Affects: the spec's `affects` against the REAL `scripts/lean-affects.sh` over a fake tree

`LungSpec.Affects.affects` states what the lander's `LAND_AFFECTS_CMD` prints. This suite writes a small fake tree in a temporary directory (ten Lean sources under `spec/` and `impl/`
with an import chain, a diamond, a hub, a leaf nobody imports, a module in a subdirectory and a fan-in), copies the real `scripts/lean-affects.sh` into the tree's `scripts/` (the script `cd`s
to its own parent), feeds it each input's paths on stdin and compares its stdout with `affects` over the edges read from the same files (`edgeOf`). The script prints the closure's
files in awk's hash order, so both sides are compared SORTED (a multiset: a seed that imports another seed is printed twice by both).

The inputs cover the global list (`lakefile.lean`, `lean-toolchain`, `vendor/`, `scripts/`, `substrate/`, `.land/`, `AGENTS.md`, a ledger), a document, a path under `pool/`, a `.lean` file under
`vendor/` (global, not a Lean source), a hub, a leaf, the diamond's top, the chain, a subdirectory module, an impl fan-in, and mixed and repeated and empty inputs. Two mutants must be caught
(the suite fails when they are not): a closure that stops after one hop, and an `affects` that drops the global `*`. Test code: not part of what `lung-agent` executes. -/
namespace Lung.AffectsCheck
open LungSpec.Affects

/-- The fake tree: path and text. A hub (`Base`), a diamond (`Top` over `Left` and `Right`), a chain (`Chain1`, `Chain2`), a subdirectory module, a leaf nobody imports (`Solo`), and impl fan-in. -/
def tree : List (String × String) :=
  [("spec/LungSpec/Base.lean", "import Lean\n/-! the hub -/\ndef base := 1\n"),
   ("spec/LungSpec/Left.lean", "import LungSpec.Base\ndef left := 1\n"),
   ("spec/LungSpec/Right.lean", "import LungSpec.Base\ndef right := 1\n"),
   ("spec/LungSpec/Top.lean", "import LungSpec.Left\nimport LungSpec.Right\ndef top := 1\n"),
   ("spec/LungSpec/Chain1.lean", "import LungSpec.Top\n"),
   ("spec/LungSpec/Chain2.lean", "import LungSpec.Chain1\n"),
   ("spec/LungSpec/Sub/Deep.lean", "import LungSpec.Chain2\nimport Lean.Data.Json\n"),
   ("impl/Lung/FanA.lean", "import LungSpec.Sub.Deep\n"),
   ("impl/Lung/FanB.lean", "import LungSpec.Right LungSpec.Left\n"),
   ("impl/Lung/Both.lean", "import Lung.FanA\nimport Lung.FanB\n"),
   ("impl/Lung/Solo.lean", "import Lean\n")]

/-- The edges of the fake tree, read by the spec's own `importsOf`. -/
def edges : List Edge := tree.map (fun p => edgeOf p.1 p.2)

/-- The inputs: each is the list of paths fed on stdin. -/
def inputs : List (List String) :=
  [["lakefile.lean"], ["lean-toolchain"], ["lake-manifest.json"], ["mise.toml"], ["vendor/vbm-json/Json.lean"], ["vendor/x/README.md"], ["substrate/http.c"],
   ["scripts/tier1.sh"], [".land/land.conf"], ["AGENTS.md"], ["docs/proof-ledger.md"], ["docs/trust-ledger.md"], ["docs/decisions/0001-direction.md"], ["pool/claim"],
   ["spec/LungSpec/Base.lean"], ["spec/LungSpec/Solo.lean"], ["impl/Lung/Solo.lean"], ["spec/LungSpec/Top.lean"], ["spec/LungSpec/Chain1.lean"], ["spec/LungSpec/Sub/Deep.lean"],
   ["impl/Lung/FanA.lean"], ["impl/Lung/Both.lean"], ["spec/LungSpec/Left.lean", "spec/LungSpec/Right.lean"], ["spec/LungSpec/Base.lean", "spec/LungSpec/Base.lean"],
   ["docs/a.md", "spec/LungSpec/Chain2.lean"], ["vendor/x/Y.lean", "spec/LungSpec/Base.lean"], ["spec/LungSpec/Base.lean", "spec/LungSpec/Left.lean", "docs/a.md"], ["spec/notes.txt"], []]

/-- Sorted, so awk's hash order does not matter. -/
def sorted (l : List String) : List String := (l.toArray.qsort (· < ·)).toList

/-- Write the fake tree and the REAL script's copy under `dir`. -/
def writeTree (dir : String) (script : String) : IO Unit := do
  for (p, t) in tree do
    let full : System.FilePath := dir ++ "/" ++ p
    if let some par := full.parent then IO.FS.createDirAll par
    IO.FS.writeFile full t
  IO.FS.createDirAll (dir ++ "/scripts")
  IO.FS.writeFile (dir ++ "/scripts/lean-affects.sh") script

/-- Run the real script over the tree with the paths on stdin: its stdout lines. -/
def runScript (dir : String) (paths : List String) : IO (List String) := do
  let c ← IO.Process.spawn { cmd := "bash", args := #[dir ++ "/scripts/lean-affects.sh"], stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, c) ← c.takeStdin
  stdin.putStr (String.intercalate "\n" paths ++ (if paths.isEmpty then "" else "\n"))
  stdin.flush
  let out ← c.stdout.readToEnd
  let err ← c.stderr.readToEnd
  let code ← c.wait
  if code != 0 then throw (IO.userError s!"lean-affects.sh failed on {paths}: {err}")
  pure ((out.splitOn "\n").filter (fun l => !l.isEmpty))

/-- A closure that stops after one hop: the files that import a seed directly. -/
def oneHop (es : List Edge) (seeds : List String) : List String :=
  (es.filter (fun e => e.2.2.any (fun m => decide (m ∈ seeds)))).map (fun e => e.1)

/-- `affects` that drops the global `*`. -/
def noStar (es : List Edge) (paths : List String) : List String := (affects es paths).filter (fun l => l != "*")

/-- The inputs on which `f` and the real script disagree. -/
def disagree (dir : String) (f : List Edge → List String → List String) : IO (List String) := do
  let mut bad := []
  for ps in inputs do
    let want ← runScript dir ps
    if sorted (f edges ps) != sorted want then bad := bad ++ [s!"{ps}: script {sorted want}, spec {sorted (f edges ps)}"]
  pure bad

def selfTest : IO UInt32 := do
  let dir := (← IO.FS.createTempDir).toString
  try
    writeTree dir (← IO.FS.readFile "scripts/lean-affects.sh")
    let mut bad := 0
    if inputs.length < 15 then IO.eprintln s!"[affects] {inputs.length} inputs: fewer than 15"; bad := bad + 1
    for d in (← disagree dir affects) do IO.eprintln s!"[affects] {d}"; bad := bad + 1
    if (← disagree dir oneHop').isEmpty then IO.eprintln "[affects] a closure of one hop passes (the suite cannot fail)"; bad := bad + 1
    if (← disagree dir noStar).isEmpty then IO.eprintln "[affects] an affects that drops `*` passes (the suite cannot fail)"; bad := bad + 1
    pure (if bad == 0 then 0 else 1)
  finally IO.FS.removeDirAll dir
where
  /-- `affects` with the one-hop closure. -/
  oneHop' := affectsWith oneHop

end Lung.AffectsCheck
