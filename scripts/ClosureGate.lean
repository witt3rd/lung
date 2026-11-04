import Lean
import LungSpec
import Lung
/-! Tier 2 closure gate (decision 0007, section 5): what the `lung-agent` binary executes, classified.

Walks every definition reachable from `main` and sorts it by where it comes from:
  spec       a `LungSpec` definition (specified and proved)
  refined    an impl module listed in `scripts/closure-refined.txt` (has a refinement theorem to a spec definition)
  boundary   an `@[extern]` declaration (the C substrate: a named trust-boundary item)
  toolchain  Lean's own Init/Std/Lean (trusted, as in lean4c.md)
  UNVERIFIED an impl definition with no proof behind it
The unverified count per module may only fall (`scripts/closure-baseline.txt`); the goal is zero. Exit 1 on growth.
Handler mass has a baseline (`handler_mass`, the ceiling) and a TARGET (`handler_mass_target`, where it is meant to be). A baseline
raised on purpose records its target with it: a baseline without a target fails, a target above its baseline fails, and every run
prints `handler mass is N above target` while the mass exceeds the target, so a re-base is a visible debt, not a quiet raise.
Every run also prints `handler mass measured N`, and, when the baseline sits above it, `baseline is N above the measured mass: run --write`:
a stale (too high) baseline is slack a later PR could spend, so it is a notice (never a failure: a PR that lowers the mass is not wrong,
only the refresh is owed). Self-tests in `scripts/tier1.sh` build their synthetic baselines from the measured mass, never from the committed one.
`--write` re-bases (it keeps the recorded target, or takes `--target N`; it refuses to write a baseline with no target). -/
open Lean

def classify (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | none => "local"
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    let r := m.getRoot
    if r == `LungSpec then "spec"
    else if r == `Lung then "impl"
    else "toolchain"

def isAux (env : Environment) (n : Name) : Bool :=
  isAuxRecursor env n || isNoConfusion env n || (Meta.isMatcherCore env n) ||
  (match env.find? n with
   | some (.ctorInfo _) | some (.recInfo _) | some (.inductInfo _) | some (.quotInfo _) | some (.thmInfo _) | some (.axiomInfo _) => true
   | _ => false) ||
  (n.isInternal && !(n.toString.endsWith "._unsafe_rec")) || (env.getProjectionFnInfo? n).isSome

partial def walk (env : Environment) (todo : List Name) (seen : NameSet) : NameSet :=
  match todo with
  | [] => seen
  | n :: rest =>
    if seen.contains n then walk env rest seen else
    let seen := seen.insert n
    match env.find? n with
    | none => walk env rest seen
    | some ci =>
      let used : Array Name := (match ci.value? true with | some v => v.getUsedConstants | none => #[])
      let impl := (match Compiler.getImplementedBy? env n with | some i => [i] | none => []) ++
        -- a `partial def` is an opaque constant; its body lives in `<name>._unsafe_rec`
        (if (env.find? (Name.str n "_unsafe_rec")).isSome then [Name.str n "_unsafe_rec"] else [])
      walk env (used.toList ++ impl ++ rest) seen

def readLines (p : String) : IO (List String) := do
  if !(← System.FilePath.pathExists p) then return []
  return (← IO.FS.readFile p).splitOn "\n" |>.map String.trimAscii |>.map (·.toString) |>.filter (fun l => l != "" && !l.startsWith "#")

def argOf (args : List String) (k d : String) : String := match args.dropWhile (· != k) with | _ :: v :: _ => v | _ => d

/-- What the walk measured: independent of any baseline, so one measurement serves the run and every self-test. -/
structure Measure where
  counts : Std.HashMap String Nat
  mass : Std.HashMap String Nat
  perModule : Std.HashMap String Nat
  perModuleMass : Std.HashMap String Nat
  handlerMods : Std.HashMap String Nat
  uncovered : Array Name
  bigDefs : Array (Nat × Name)

def measureClosure (env : Environment) (args : List String) : IO Measure := do
  let arg := argOf args
  let refined ← readLines "scripts/closure-refined.txt"
  -- a port implementation counts as a `handler` (named trust boundary, exempt from the unverified ratchet) only when a generic
  -- conformance suite for its contract is recorded: `Module port suite`. Without a suite it is just unverified code with a label.
  let handlerLines ← readLines "scripts/closure-handlers.txt"
  -- the recorded suite must exist: `lung-check(...)` runs in Tier 1; `scripts/X.sh` must be a file that Tier 1 runs
  let tier1 ← IO.FS.readFile "scripts/tier1.sh"
  let mut handlerList : List String := []
  for l in handlerLines do
    match l.splitOn " " with
    | m :: _port :: suite :: rest =>
      -- a suite is `lung-check(...)` or script files joined by `+`; an optional `needs=a,b` lists the verbs it must exercise
      let mut real := true
      let mut text := ""
      for part in suite.splitOn "+" do
        if part.startsWith "lung-check" then real := real && tier1.contains "lung-check"
        else if part.startsWith "scripts/" then
          let ex ← System.FilePath.pathExists part
          real := real && ex && tier1.contains ((part.splitOn "/").getLast!)
          if ex then text := text ++ (← IO.FS.readFile part)
        else real := false
      let needs := match rest.head? with | some r => if r.startsWith "needs=" then (String.ofList (r.toList.drop 6)).splitOn "," else [] | none => []
      for n in needs do
        unless (text.splitOn n).length > 1 do
          IO.eprintln s!"closure gate: handler {m}: its suite never exercises '{n}'"
          real := false
      if real then handlerList := m :: handlerList else IO.eprintln s!"closure gate: handler {m} is not exempt (its suite '{suite}' is missing, not run by Tier 1, or incomplete)"
    | _ => pure ()
  let handlers : List String := handlerList
  let reach := walk env [`main] {}
  -- Which constants do the statements of LungSpec theorems mention? A spec definition that no theorem mentions is "spec" in name only.
  let mut mentioned : NameSet := {}
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if (env.header.moduleNames[idx.toNat]!).getRoot == `LungSpec then
        if let .thmInfo _ := ci then
          for u in ci.type.getUsedConstants do mentioned := mentioned.insert u
  let mut uncovered : Array Name := #[]
  let mut bigDefs : Array (Nat × Name) := #[]
  let mut mass : Std.HashMap String Nat := {}
  let mut counts : Std.HashMap String Nat := {}
  let mut perModule : Std.HashMap String Nat := {}
  let mut perModuleMass : Std.HashMap String Nat := {}
  let mut handlerMods : Std.HashMap String Nat := {}
  for n in reach.toList do
    if isAux env n then continue
    let some ci := env.find? n | continue
    if !(match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false) then continue
    let cls :=
      match classify env n with
      | "spec" => "spec"
      | "toolchain" => "toolchain"
      | "impl" =>
        if isExtern env n then "boundary" else
        let m := (env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!).toString
        if refined.contains m then "refined" else if handlers.contains m then "handler" else "UNVERIFIED"
      | _ => "UNVERIFIED"
    counts := counts.insert cls (counts.getD cls 0 + 1)
    let size := (ci.value?.map (·.sizeWithoutSharing)).getD 0
    mass := mass.insert cls (mass.getD cls 0 + size)
    if cls == "spec" && !mentioned.contains n then uncovered := uncovered.push n
    if cls == "handler" then
      let m := match env.getModuleIdxFor? n with | some i => (env.header.moduleNames[i.toNat]!).toString | none => "?"
      handlerMods := handlerMods.insert m (handlerMods.getD m 0 + size)
      if args.contains "--handlers" && (m == "Lung.Fleet" || m == "Lung.Chief") then IO.println s!"  def {size} {n}"
    if cls == arg "--show" "" then IO.println s!"  [{cls}] {n}"
    if cls == "UNVERIFIED" then
      let m := match env.getModuleIdxFor? n with | some i => (env.header.moduleNames[i.toNat]!).toString | none => "?"
      perModule := perModule.insert m (perModule.getD m 0 + 1)
      perModuleMass := perModuleMass.insert m (perModuleMass.getD m 0 + size)
      bigDefs := bigDefs.push (size, n)
  return { counts, mass, perModule, perModuleMass, handlerMods, uncovered, bigDefs }

/-- The report and the ratchet checks of one run against one baseline file (stdout/stderr and the exit code). -/
def report (m : Measure) (args : List String) (baseFile : String) : IO UInt32 := do
  let arg := argOf args
  let { counts, mass, perModule, perModuleMass, handlerMods, uncovered, bigDefs } := m
  let base ← readLines baseFile
  IO.println "closure gate: definitions reachable from main, by class"
  for c in ["spec", "refined", "handler", "boundary", "toolchain", "UNVERIFIED"] do
    IO.println s!"  {c}: {counts.getD c 0}"
  let mods := perModule.toList.toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  IO.println "code mass (expression nodes; a count of definitions can be moved by merging or splitting, mass cannot):"
  for c in ["spec", "refined", "handler", "UNVERIFIED"] do
    IO.println s!"  {c}: {mass.getD c 0}"
  IO.println s!"spec definitions reachable from main that no LungSpec theorem statement mentions: {uncovered.size} of {counts.getD "spec" 0} (spec in name only until a theorem constrains them)"
  for n in uncovered.toList.take 8 do IO.println s!"    {n}"
  IO.println "NOT in these counts (executed, outside Lean, unverified): the C substrate (substrate/*.c, bound by the extern declarations above) and the Python guest (impl/Lung/guest.py)."
  if args.contains "--handlers" then
    for (m, sz) in (handlerMods.toList.toArray.qsort (fun a b => a.2 > b.2)).toList do IO.println s!"    {sz} {m}"
  if args.contains "--top" then
    for (sz, n) in (bigDefs.qsort (fun a b => a.1 > b.1)).toList.take 40 do IO.println s!"    {sz} {n}"
  IO.println "unverified by module:"
  for (m, k) in mods do IO.println s!"  {m} {k}  (mass {perModuleMass.getD m 0})"
  let baseMap : Std.HashMap String Nat := base.foldl (init := {}) fun acc l =>
    match l.splitOn " " with | [m, k] => acc.insert m (k.toNat!) | _ => acc
  let mut bad := 0
  for (m, k) in mods do
    match baseMap.get? m with
    | none => IO.eprintln s!"closure gate: {m} is new unverified code ({k} definitions); the unverified set may only shrink"; bad := bad + 1
    | some b => if k > b then IO.eprintln s!"closure gate: {m} grew from {b} to {k} unverified definitions"; bad := bad + 1
  -- the trust boundary itself is bounded: handler mass may not grow without a deliberate re-base in the diff
  match baseMap.get? "handler_mass" with
  | some b =>
    let hm := mass.getD "handler" 0
    if hm > b then IO.eprintln s!"closure gate: handler mass grew from {b} to {hm} expression nodes (a new or bigger handler: re-base on purpose, with a target)"; bad := bad + 1
    -- the debt is recorded with the baseline: no target, no baseline; a target above the baseline is no target
    match baseMap.get? "handler_mass_target" with
    | none => IO.eprintln s!"closure gate: handler_mass {b} has no handler_mass_target (a re-base records where the mass is meant to be)"; bad := bad + 1
    | some t => if t > b then IO.eprintln s!"closure gate: handler_mass_target {t} is above the baseline {b}"; bad := bad + 1
  | none => pure ()
  -- the measured mass, and any slack between it and the baseline: a notice, not a failure
  IO.println s!"closure gate: handler mass measured {mass.getD "handler" 0}"
  match baseMap.get? "handler_mass" with
  | some b => if b > mass.getD "handler" 0 then IO.println s!"closure gate: baseline is {b - mass.getD "handler" 0} above the measured mass: run --write ({baseFile} says {b}, measured {mass.getD "handler" 0})"
  | none => pure ()
  -- the debt is printed on every run while it exists (stdout, not only on failure)
  match baseMap.get? "handler_mass_target" with
  | some t => if mass.getD "handler" 0 > t then IO.println s!"closure gate: handler mass is {mass.getD "handler" 0 - t} above target ({mass.getD "handler" 0} now, target {t}; the debt is recorded in {baseFile})"
  | none => pure ()
  match baseMap.get? "mass" with
  | some b => if mass.getD "UNVERIFIED" 0 > b then IO.eprintln s!"closure gate: unverified code mass grew from {b} to {mass.getD "UNVERIFIED" 0} expression nodes"; bad := bad + 1
  | none => pure ()
  if args.contains "--write" then
    -- a re-base keeps the recorded target (or takes `--target N`); the target only falls with the mass, never rises by itself
    let hm := mass.getD "handler" 0
    let tgt? : Option Nat := match (arg "--target" "").toNat? with | some t => some t | none => baseMap.get? "handler_mass_target"
    let some tgt0 := tgt? | IO.eprintln "closure gate: --write needs a target for handler mass (--target N, or one already recorded)"; return 1
    let tgt := if args.contains "--target" then tgt0 else min tgt0 hm
    if tgt > hm then IO.eprintln s!"closure gate: --target {tgt} is above the mass {hm}"; return 1
    IO.FS.writeFile baseFile ("# unverified definitions reachable from main, per impl module (scripts/ClosureGate.lean); may only fall\n" ++ String.intercalate "\n" (mods.toList.map fun (m, k) => s!"{m} {k}") ++ s!"\nmass {mass.getD "UNVERIFIED" 0}\nhandler_mass {hm}\nhandler_mass_target {tgt}\n")
    IO.println "closure gate: baseline written"
    return 0
  if bad == 0 then
    let total := mods.foldl (fun a (_, k) => a + k) 0
    IO.println s!"closure gate: ok ({total} unverified definitions; the baseline may be lowered by running with --write)"
  return if bad == 0 then 0 else 1

/-- The negative self-tests, on synthetic baselines built from the MEASURED handler mass (never the committed one: a stale committed baseline must
not turn a self-test into a false "cannot fail"), all in this one process. Each prints a reason and fails the run when the gate does not behave. -/
def selfTests (m : Measure) : IO UInt32 := do
  let hm := m.mass.getD "handler" 0
  let committed ← readLines "scripts/closure-baseline.txt"
  let (h, cb) ← IO.FS.createTempFile
  h.flush
  let cbs := cb.toString
  let mut bad := 0
  let synth (a : Nat) (t : Option Nat) : IO Unit :=
    IO.FS.writeFile cb ("\n".intercalate (committed.filter (!·.startsWith "handler_mass") ++ [s!"handler_mass {a}"] ++ (t.map fun x => s!"handler_mass_target {x}").toList) ++ "\n")
  let run (extra : List String) : IO (UInt32 × String) := do
    let (out, r) ← IO.FS.withIsolatedStreams (report m (["--baseline", cbs] ++ extra) cbs)
    return (r, out)
  let has (out s : String) : Bool := (out.splitOn s).length > 1
  let mut expect : List (Bool × String) := []
  -- the gate can fail: against an empty baseline every module is new unverified code (docs/studies/check-failure-modes.md, test 2)
  let (_, r) ← IO.FS.withIsolatedStreams (report m [] "/nonexistent")
  expect := expect ++ [(r != 0, "the closure gate cannot fail")]
  -- the handler-mass ratchet: a baseline one node below the MEASURED mass must reject it
  synth (hm - 1) (some (hm - 1)); let (r, _) ← run []
  expect := expect ++ [(r != 0, "the handler-mass ratchet cannot fail")]
  -- a stale baseline (above the measured mass) is a notice, not a failure, and the notice is printed; a baseline at the mass prints none
  synth (hm + 7) (some hm); let (r, o) ← run []
  expect := expect ++ [(has o "baseline is 7 above the measured mass: run --write", "the closure gate does not notice a stale baseline"),
                       (decide (r = 0), "the closure gate fails on a stale baseline (it must only notice)")]
  synth hm (some hm); let (_, o) ← run []
  expect := expect ++ [(!has o "above the measured mass", "the closure gate notices a stale baseline that is not stale")]
  -- the handler-mass debt is visible and cannot be raised quietly: no target fails; a target below the mass prints the debt; at the mass prints nothing
  synth hm none; let (r, _) ← run []
  expect := expect ++ [(r != 0, "the closure gate accepts a handler_mass with no target")]
  synth hm (some (hm - 1)); let (_, o) ← run []
  expect := expect ++ [(has o "handler mass is 1 above target", "the closure gate does not print handler mass above target")]
  synth hm (some hm); let (_, o) ← run []
  expect := expect ++ [(!has o "above target", "the closure gate prints a debt with no debt")]
  -- a re-base (--write) with no target recorded is refused and writes nothing
  let noTarget := "\n".intercalate (committed.filter (!·.startsWith "handler_mass_target")) ++ "\n"
  IO.FS.writeFile cb noTarget; let (r, _) ← run ["--write"]
  expect := expect ++ [(r != 0 && (← IO.FS.readFile cb) == noTarget, "the closure gate re-bases without a target")]
  IO.FS.removeFile cb
  for (ok, msg) in expect do
    unless ok do IO.eprintln s!"tier1: {msg}"; bad := bad + 1
  if bad == 0 then IO.println s!"closure gate: {expect.length} negative self-tests ok (one process)"
  return if bad == 0 then 0 else 1

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- `--module M` selects the binary's root module (default Lung.Main); `--baseline F` its ratchet file; `--selftest` also runs the negative self-tests
  let arg := argOf args
  let env ← importModules #[{ module := `LungSpec }, { module := `Lung }, { module := (arg "--module" "Lung.CoreMain").toName }] {}
  let m ← measureClosure env args
  let r ← report m args (arg "--baseline" "scripts/closure-baseline.txt")
  if r != 0 || !args.contains "--selftest" then return r
  selfTests m
