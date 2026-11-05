import Lean
/-! The reach of a sealed test (decision 0014, item 2): `scripts/sealed-tests.txt` lets `scripts/test_land.sh` depend on Lean code only through `lung-check --replay-land FILE`, i.e. through
`Lung.LanderCheck.replayFile` (what `Lung.Check.main` dispatches to). This script walks every definition that function can run (the same walk as `scripts/ClosureGate.lean`: the constants a definition's value
uses, its `implemented_by` target, its `_unsafe_rec` body; theorems are not walked, their proofs are erased) and checks that each one lives in a module the sealed list DECLARES (a closure `mod:M`, or one file `only:M`) or in
the toolchain, and that none is an `@[extern]` of ours (a C substrate dependency). `--allow TOKEN...` replaces the declared set (the self-test: a smaller set must fail). Exit 0 = inside the declaration. -/
open Lean

partial def walk (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then walk env rest seen else
    let seen := seen.insert n
    match env.find? n with
    | none => walk env rest seen
    | some (.thmInfo _) => walk env rest seen
    | some ci =>
      let used : Array Name := (match ci.value? true with | some v => v.getUsedConstants | none => #[])
      let impl := (match Compiler.getImplementedBy? env n with | some i => [i] | none => []) ++
        (if (env.find? (Name.str n "_unsafe_rec")).isSome then [Name.str n "_unsafe_rec"] else [])
      walk env (used.toList ++ impl ++ rest) seen

def modOf (env : Environment) (n : Name) : Option Name := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

def importsOf (env : Environment) (m : Name) : List Name :=
  match env.header.moduleNames.findIdx? (· == m) with
  | some i => (env.header.moduleData[i]!.imports.map (·.module)).toList
  | none => []

partial def closure (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | m :: rest => if seen.contains m then closure env rest seen else closure env (importsOf env m ++ rest) (seen.insert m)

/-- The declared modules: `mod:M` is M and everything it imports, `only:M` is M alone. -/
def declared (env : Environment) (tokens : List String) : NameSet := Id.run do
  let mut s : NameSet := {}
  for t in tokens do
    if t.startsWith "mod:" then for m in (closure env [(t.drop 4).toString.toName] {}).toList do s := s.insert m
    else if t.startsWith "only:" then s := s.insert (t.drop 5).toString.toName
  return s

def isToolchain (m : Name) : Bool := [`Init, `Std, `Lean, `Lake].contains m.getRoot

/-- The allowances of the sealed list for the `replay-land` entry: the line of the sealed list that names `exe=lung-check`. -/
def listed : IO (List String) := do
  for l in (← IO.FS.readFile "scripts/sealed-tests.txt").splitOn "\n" do
    let ws := (l.splitOn " ").filter (· != "")
    if ws.any (· == "exe=lung-check") && !l.startsWith "#" then return ws.filter fun w => w.startsWith "mod:" || w.startsWith "only:"
  return []

/-- The constants `replayFile` reaches, against the declared tokens: the violations (sorted, first five). -/
def violations (env : Environment) (reach : NameSet) (tokens : List String) : List String := Id.run do
  let ok := declared env tokens
  let mut bad : List String := []
  for n in reach.toList do
    if let some m := modOf env n then
      unless isToolchain m do
        if !ok.contains m then bad := bad ++ [s!"{n} (module {m}) is not in the declared set"]
        if (isExtern env n) then bad := bad ++ [s!"{n} (module {m}) is an @[extern]: the replay would depend on C code"]
  return (bad.toArray.qsort (· < ·)).toList.eraseDups.take 5

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Lung.Check }] {}
  let reach := walk env [`Lung.LanderCheck.replayFile] {}
  let mods := reach.toList.filterMap (modOf env) |>.filter (!isToolchain ·) |>.foldl (fun (s : NameSet) m => s.insert m) ({} : NameSet)
  IO.println s!"sealed reach: replayFile reaches {reach.size} constants in {mods.size} of our modules"
  if args.contains "--selftest" then
    -- ONE process (an environment is ~2 GB): the declaration of the list must hold, and a declaration that omits a module the replay runs, or all of them, must be rejected
    let tokens ← listed
    let mut bad := 0
    for b in violations env reach tokens do IO.eprintln s!"sealed reach: {b}"; bad := bad + 1
    if tokens.isEmpty then IO.eprintln "sealed reach: scripts/sealed-tests.txt declares nothing for exe=lung-check"; bad := bad + 1
    -- the dispatch: `runSuites` (module `Lung.Check`, called by `main`) is where `--replay-land` reaches `replayFile`; it must be declared, and it must really call it
    let calls := ((env.find? `runSuites).bind (·.value?)).map (·.getUsedConstants.contains `Lung.LanderCheck.replayFile) |>.getD false
    if !calls || !tokens.contains "only:Lung.Check" then IO.eprintln "sealed reach: the dispatch (`runSuites` in Lung.Check calling replayFile) is not declared as only:Lung.Check"; bad := bad + 1
    for t in tokens do   -- dropping any declared token that names a module the replay runs must make the check fail: no such token is decoration
      let reached := t.startsWith "only:" && mods.contains (t.drop 5).toString.toName
      if reached && (violations env reach (tokens.filter (· != t))).isEmpty then IO.eprintln s!"sealed reach: the check cannot fail: without {t} it still passes"; bad := bad + 1
    if !(violations env reach []).isEmpty then pure () else IO.eprintln "sealed reach: an empty declaration was accepted"; bad := bad + 1
    IO.println s!"sealed reach: declared {tokens.length} tokens; each module the replay runs is needed, the dispatch is declared, the empty declaration is rejected"
    return if bad == 0 then 0 else 1
  let tokens ← match args.dropWhile (· != "--allow") with | _ :: ts => pure ts | [] => listed
  let vs := violations env reach tokens
  for b in vs do IO.eprintln s!"sealed reach: {b}"
  IO.println s!"sealed reach: declared {(declared env tokens).size} modules ({tokens.length} tokens)"
  return if vs.isEmpty then 0 else 1
