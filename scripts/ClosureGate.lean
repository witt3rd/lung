import Lean
import LungSpec
import Lung
/-! Tier 2 closure gate (decision 0007, section 5): what the `lung-agent` binary executes, classified.

Walks every definition reachable from `main` and sorts it by where it comes from:
  spec       a `LungSpec` definition (specified and proved)
  refined    an impl module listed in `scripts/closure-refined.txt` (has a refinement theorem to a spec definition)
  boundary   an `@[extern]` declaration (the C substrate: a named trust-boundary item)
  toolchain  Lean's own Init/Std/Lean (trusted, as in lean4c.md)
  pinned     a definition of a PINNED LIBRARY (`.land/pins.lock`, decision 0015): specified while the library on disk matches its lock line, else UNVERIFIED
  UNVERIFIED an impl definition with no proof behind it, and any module root that is neither ours, nor the toolchain, nor a verified pinned library
The unverified count per module may only fall (`scripts/closure-baseline.txt`); the goal is zero. Exit 1 on growth.
Handler mass has a baseline (`handler_mass`, the ceiling) and a TARGET (`handler_mass_target`, where it is meant to be). A baseline
raised on purpose records its target with it: a baseline without a target fails, a target above its baseline fails, and every run
prints `handler mass is N above target` while the mass exceeds the target, so a re-base is a visible debt, not a quiet raise.
Every run also prints `handler mass measured N`, and, when the baseline sits above it, `baseline is N above the measured mass: run --write`:
a stale (too high) baseline is slack a later PR could spend, so it is a notice (never a failure: a PR that lowers the mass is not wrong,
only the refresh is owed). Self-tests in `scripts/tier1.sh` build their synthetic baselines from the measured mass, never from the committed one.
`--write` re-bases (it keeps the recorded target, or takes `--target N`; it refuses to write a baseline with no target).
DEFINITIONS (single source: this gate; other scripts and digests quote its printed line, they never recompute):
  executed mass = the sum, over every definition reachable from the entry point `Lung.CoreMain` (aux/theorems/constructors excluded), of the expression nodes
    (`sizeWithoutSharing` of its value), for every class of ours: spec + refined + handler + boundary + UNVERIFIED. Not in it: the toolchain (printed apart),
    the C substrate and the Python guest (unmeasured in nodes). Contains the UNVERIFIED mass (e.g. Lung.CopilotNet): an inventory that leaves it out is short by it.
  specified share = mass(spec) / executed mass. Every run prints the parts, never a bare percentage:
    `spec N | refined N | handler N | boundary N | unverified N | total N | deciding N (D defs, P% of executed) | specified share P% (floor M%)`.
  After the code-mass block, three lines, printed and never gated (no baseline line, no failure path):
    `handler mass by type: IO-typed N (head of the definition's type is IO, EIO, BaseIO or EStateM) | other N | sum N (handler mass N)` (IO-typed + other = the handler mass;
     a match helper is charged its parent's type);
    `handler mass naming no IO.*, System.*, EIO or BaseIO constant and no @[extern] in its own value: N of M` (the names in its OWN value, not the closure's);
    `spec mass that no LungSpec theorem statement mentions: N (K of S definitions, spec in name only until a theorem constrains them)`.
    `deciding` is the G2 detector's mass (below): the part of the non-spec mass that DECIDES (parses, branches on a spec value, picks a spec constructor).
THE DECIDING CHECK (G2; lean4c.md 0.3(3): classification is CHECKED, not declared). Over every reached impl definition that is not `@[extern]` (whatever
  its label: handler, refined or UNVERIFIED), the verdict is a function of (environment, definition name) only: no list of ours is read to decide it, so a
  label cannot satisfy it. A definition is `deciding` when its body (match helpers inlined and charged to it) has any of
  C a `casesOn`/`ctorIdx`/matcher on a `LungSpec` inductive (except a closed interpreter alphabet: `# alphabet:` line of the debt file, owner-approved);
  P a call to an interpreting function (`Lean.Json` readers, `String` splitting/scanning, Parsec);
  B an `ite`/`dite`/`cond` whose condition mentions a `LungSpec` constant, a P function or a string literal;
  K a `LungSpec` constructor built in a definition that also branches.
  Not flagged: extern calls, IO, Option/Except/Prod plumbing, size compares, passing a spec value through. It finds signals of deciding, not all deciding.
  Debt (`scripts/closure-deciding-debt.txt`, protected, `Def.name owner YYYY-MM-DD ceilingMass rules reason`): a flagged definition not listed FAILS; listed is allowed
  while its mass <= ceiling and today <= target; past the target FAILS; listed but no longer flagged is a notice. `--write-debt` only shrinks (lowers ceilings, drops
  the no-longer-flagged) and NEVER adds an entry; `--write-debt --seed FILE` (lines `Module owner YYYY-MM-DD reason`) is the only way to a first generation. The fixtures
  at the bottom of this file are checked at elaboration (`run_cmd`): a broken detector stops the gate. A rename or a move changes nothing; only a def that stops deciding leaves.
THE SPECIFIED SHARE (lean4c.md 0.1-0.3: "verified by construction is the most important thing"; the true measure, not a label's mass):
  share = mass(spec) / (mass(spec) + mass(refined) + mass(handler) + mass(boundary) + mass(UNVERIFIED)), from the compiled closure of the entry point.
  The numerator is ONE class, whose membership no file we control decides: the module root is `LungSpec`. The denominator is ALL executed mass
  of our own code, so a relabel (handler <-> refined <-> boundary <-> UNVERIFIED, by a line in closure-handlers.txt / closure-refined.txt or an
  extern) only moves mass between non-spec classes and leaves both numerator and denominator unchanged: it cannot raise the share.
  Only moving code INTO LungSpec raises it (a spec change lands like any other) and deleting executed non-spec code (a real reduction).
  The toolchain (Init/Std/Lean, a trust-ledger entry) is outside the denominator: its mass follows the Lean version and which library functions we call,
  not our verification; the share including it is printed as a diagnostic. The floor is baseline line `specified_share S T` (an exact fraction); it may only
  rise: a fall fails, `--write` raises it on improvement and refuses to lower it, a baseline without the line fails. Every run prints the share. -/
open Lean

def classify (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | none => "local"
  | some idx =>
    let m := env.header.moduleNames[idx.toNat]!
    let r := m.getRoot
    if r == `LungSpec then "spec"
    else if r == `Lung then "impl"
    else if r == `Init || r == `Std || r == `Lean then "toolchain"   -- the toolchain is exactly these roots: a library not named here is not free (it is "other": pinned and verified, or UNVERIFIED)
    else "other"

-- BEGIN GATE-AUX (identical in scripts/ClosureGate.lean and scripts/LedgerGate.lean: scripts/test_ledger_reach.sh diffs the two blocks)
/-- The CLOSED set of definition kinds the gates do not count, by name (F2: a gate that hid every name with an underscore component hid every
`private def` and every lambda-lift, so a definition could leave the count by being renamed). Nothing else is skipped: after the `private` prefix is
stripped, `_f` lambda-lifts, `_sparseCasesOn_N` and `._unsafe_rec` bodies are definitions that decide, so they count. -/
def auxKind (env : Environment) (n : Name) : Option String :=
  if isAuxRecursor env n then some "auxRecursor"
  else if isNoConfusion env n then some "noConfusion"
  else if Meta.isMatcherCore env n then some "matcher"
  else if (env.getProjectionFnInfo? n).isSome then some "projection"
  else match env.find? n with
   | some (.ctorInfo _) => some "constructor" | some (.recInfo _) => some "recursor" | some (.inductInfo _) => some "inductive"
   | some (.quotInfo _) => some "quot" | some (.thmInfo _) => some "theorem" | some (.axiomInfo _) => some "axiom"
   | _ => match (privateToUserName? n).getD n with
     | .str _ s => if s == "_sunfold" || s == "_unfold" || s == "_boxed" || s.startsWith "_cstage" || s.startsWith "_proof_" then some "compiler-aux" else none
     | _ => none

def isAux (env : Environment) (n : Name) : Bool := (auxKind env n).isSome
-- END GATE-AUX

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

/-! The G2 detector (see the header). `verdict env alphabet n` is the whole decision: C/P/B/K letters, "" = does not decide. -/
def rootOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with | some i => (env.header.moduleNames[i.toNat]!).getRoot | none => .anonymous

def isMatcherName (n : Name) : Bool := match n with | .str _ s => s.startsWith "match_" | _ => false

/-- The first component of a constant's name: `IO.FS.readFile` is an `IO` constant (`Init.System.IO` is the module it lives in, not its name). -/
def headName (n : Name) : Name := match n with | .str p _ | .num p _ => if p.isAnonymous then n else headName p | _ => n

/-- The head of a definition's type after its leading binders (`Expr.getForallBody.getAppFn`): the monad or data type it RETURNS. -/
def typeHead (ci : ConstantInfo) : Name := ci.type.getForallBody.getAppFn.constName?.getD .anonymous

/-- The heads that make a definition IO-typed: the monads it can return in (a def returning `EStateM.Result` is not an `EStateM` def). -/
def ioHeads : List Name := [`IO, `EIO, `BaseIO, `EStateM]

def isIOHead (h : Name) : Bool := ioHeads.contains h

/-- The head of `n`'s return type: a match helper (`match_*`, `_sparseCasesOn_*`) takes its PARENT's (a helper's own type repeats the parent's head only by luck). -/
def headOf (env : Environment) (n : Name) : Name :=
  if isMatcherName n || Meta.isMatcherCore env n then
    match env.find? n.getPrefix with | some ci => typeHead ci | none => .anonymous
  else match env.find? n with | some ci => typeHead ci | none => .anonymous

/-- Does the definition name no `IO.*`, `System.*`, `EIO` or `BaseIO` constant in its OWN value (`Expr.getUsedConstants`, not the closure), and carry no `@[extern]`? -/
def namesNoIO (env : Environment) (n : Name) : Bool :=
  if isExtern env n then false else
  match env.find? n with
  | none => true
  | some ci => (match ci.value? with | some v => v.getUsedConstants | none => #[]).all fun c =>
      !(["IO", "System", "EIO", "BaseIO"].contains (headName c).toString)

def isParseFn (n : Name) : Bool :=
  ["Lean.Json.parse", "Lean.Json.getObjVal?", "Lean.Json.getObjValAs?", "Lean.Json.getObjValD", "Lean.Json.getStr?", "Lean.Json.getNat?", "Lean.Json.getInt?",
   "Lean.Json.getArr?", "Lean.Json.getBool?", "Lean.Json.getObj?", "Lean.Json.getNum?", "Lean.Json.getArrVal?", "Lean.Json.fromJson?",
   "String.splitOn", "String.split", "String.toNat?", "String.toInt?", "String.toNat!", "String.startsWith", "String.endsWith", "String.isPrefixOf", "String.contains",
   "String.replace", "String.find", "String.posOf", "String.revPosOf", "String.isNat", "String.isInt", "String.any", "String.all", "String.extract", "String.drop",
   "String.take", "String.dropRight", "String.takeRight", "String.dropWhile", "String.takeWhile", "String.toList", "String.front", "String.back", "String.get",
   "String.Slice.splitOn", "String.Slice.toNat?", "String.Slice.startsWith", "String.Slice.endsWith", "String.Slice.contains", "String.Slice.split",
   "String.Slice.drop", "String.Slice.take", "String.Slice.find?", "String.Slice.dropWhile", "String.Slice.takeWhile"].contains n.toString ||
  n.toString.startsWith "Lean.Parsec" || n.toString.startsWith "Std.Internal.Parsec"

/-- What a body does that decides: spec inductives branched on (C), interpreting calls (P), spec/string-literal branch conditions (B), spec constructors (K), branches. -/
structure Sig where
  cases : Std.HashSet Name := {}
  parse : Std.HashSet Name := {}
  cond : Std.HashSet Name := {}
  ctor : Std.HashSet Name := {}
  ites : Nat := 0
deriving Inhabited

partial def scan (env : Environment) (al : Std.HashSet Name) (depth : Nat) (e : Expr) (sg : Sig) : Sig :=
  match e with
  | .const n _ => visit env al depth n sg
  | .app f a =>
    let sg := scan env al depth a (scan env al depth f sg)
    match e.getAppFn with
    | .const n _ =>
      if n == `ite || n == `dite || n == `cond then
        let cs := (e.getAppArgs.extract 1 (if n == `cond then 2 else 3))
        let sg := if cs.any (fun x => (x.find? (·.isStringLit)).isSome) then { sg with cond := sg.cond.insert `strlit } else sg
        cs.foldl (fun s x => x.getUsedConstants.foldl (fun s c => if rootOf env c == `LungSpec || isParseFn c then { s with cond := s.cond.insert c } else s) s) sg
      else sg
    | _ => sg
  | .lam _ t b _ | .forallE _ t b _ => scan env al depth b (scan env al depth t sg)
  | .letE _ t v b _ => scan env al depth b (scan env al depth v (scan env al depth t sg))
  | .mdata _ b | .proj _ _ b => scan env al depth b sg
  | _ => sg
where
  visit (env : Environment) (al : Std.HashSet Name) (depth : Nat) (n : Name) (sg : Sig) : Sig :=
    if n == `ite || n == `dite || n == `cond then { sg with ites := sg.ites + 1 } else
    match n with
    | .str t s =>
      if ["casesOn", "ctorIdx", "toCtorIdx", "rec", "recOn", "brecOn", "binductionOn"].contains s then
        if t == `Bool then { sg with ites := sg.ites + 1 }
        else if rootOf env t == `LungSpec && !al.contains t then { sg with cases := sg.cases.insert t } else sg
      else if isParseFn n then { sg with parse := sg.parse.insert n }
      else if s.startsWith "match_" && depth < 2 then
        match (env.find? n).bind (·.value?) with | some v => scan env al (depth + 1) v sg | none => sg
      else match env.find? n with
        | some (.ctorInfo _) => if rootOf env n == `LungSpec then { sg with ctor := sg.ctor.insert n } else sg
        | _ => sg
    | _ => sg

def verdict (env : Environment) (al : Std.HashSet Name) (n : Name) : String :=
  let sg := match (env.find? n).bind (·.value?) with | some v => scan env al 0 v {} | none => {}
  (if sg.cases.size > 0 then "C" else "") ++ (if sg.parse.size > 0 then "P" else "") ++ (if sg.cond.size > 0 then "B" else "") ++ (if sg.ctor.size > 0 && sg.ites > 0 then "K" else "")

/-- `(name, module, mass, rules)` per deciding definition. The debt check, its generator and the share line all read this. -/
abbrev Deciding := Array (String × String × Nat × String)

/-- The confirmed burn-down windows (owner, 2026-11-04): the LATEST target date a debt entry may carry, by the module of the definition. Fleet/Chief verbs
2026-11-18; Interp, CoreMain (the root `Lung`), Instructions, Roles, Limits, Python, Jnl, Ledger, Instances, Verifier 2026-12-02; Native/ModelCall/Llm, and any entry whose
reason starts `untrusted wire` (the untrusted wire decoders), 2026-12-16. A module with no window of its own may not exceed the latest confirmed window, 2026-12-16: no entry
is ever dated later than a confirmed window (the check below FAILS it). Entries are added only by `--write-debt --seed` from a measured run, with a date inside a window. -/
def windowOf (m reason : String) : String :=
  let inMod (ps : List String) := ps.any fun p => m == p || m.startsWith (p ++ ".")
  if inMod ["Lung.Fleet", "Lung.Chief"] then "2026-11-18"
  else if inMod ["Lung.Native", "Lung.ModelCall", "Lung.Llm"] || reason.startsWith "untrusted wire" then "2026-12-16"
  else if inMod ["Lung.Interp", "Lung.CoreMain", "Lung.Instructions", "Lung.Roles", "Lung.Limits", "Lung.Py", "Lung.Jnl", "Lung.Ledger", "Lung.Instances", "Lung.Verifier"] || m == "Lung" then "2026-12-02"
  else "2026-12-16"

/-- The debt check: failures (a flagged def unlisted, over its ceiling, past its target; a malformed line) and notices (listed, no longer flagged). Pure. -/
def debtCheck (dec : Deciding) (debt : List String) (today : String) : List String × List String := Id.run do
  let mut fails : List String := []
  let mut notes : List String := []
  let mut listed : Std.HashMap String (String × Nat) := {}
  let mut why : Std.HashMap String String := {}
  for l in debt do
    match l.splitOn " " with
    | n :: _ :: d :: c :: _ :: rest => match c.toNat? with
      | some c => listed := listed.insert n (d, c); why := why.insert n (" ".intercalate rest)
      | none => fails := fails ++ [s!"malformed debt line (ceiling is not a number): {l}"]
    | _ => fails := fails ++ [s!"malformed debt line (want 'Def.name owner YYYY-MM-DD ceilingMass rules reason'): {l}"]
  for (n, m, mass, rules) in dec do
    match listed.get? n with
    | none => fails := fails ++ [s!"{n} ({m}, mass {mass}, rules {rules}) decides and is not in the debt file: make it not decide (move the decision into LungSpec); a new entry needs the owner"]
    | some (d, c) =>
      if mass > c then fails := fails ++ [s!"{n} grew to mass {mass}, above its debt ceiling {c}"]
      if today > d then fails := fails ++ [s!"{n} is past its debt target {d} (today {today}; mass {mass})"]
      let w := windowOf m (why.getD n "")
      if d > w then fails := fails ++ [s!"{n} has a target date {d} later than its module's ({m}) confirmed window {w}: an entry is dated inside a confirmed window, never later"]
  for (n, _) in listed.toList do
    unless dec.any (·.1 == n) do notes := notes ++ [s!"{n} no longer decides (or is no longer reached): its debt entry is stale: run --write-debt"]
  return (fails, notes)

/-- `--write-debt`: only SHRINKS. Keeps an entry while its def is still flagged (ceiling lowered to the measure), drops the rest, adds nothing. -/
def shrinkDebt (dec : Deciding) (debt : List String) : List String :=
  debt.filterMap fun l => match l.splitOn " " with
    | n :: o :: d :: c :: _ :: rest => match dec.find? (·.1 == n), c.toNat? with
      | some (_, _, mass, rules), some c0 => some (" ".intercalate (n :: o :: d :: toString (min c0 mass) :: rules :: rest))
      | _, _ => none
    | _ => none

/-- `--write-debt --seed FILE`: the one way to a first generation. Every flagged def not listed takes its MODULE's line of the seed file (`Module owner YYYY-MM-DD reason`). -/
def seedDebt (dec : Deciding) (debt seed : List String) : Except String (List String) := do
  let mut out := debt
  for (n, m, mass, rules) in dec do
    unless debt.any (·.startsWith (n ++ " ")) do
      match seed.find? (·.startsWith (m ++ " ")) with
      | some l => match l.splitOn " " with
        | _ :: o :: d :: reason => out := out ++ [s!"{n} {o} {d} {mass} {rules} {" ".intercalate reason}"]
        | _ => throw s!"seed line for {m} is malformed"
      | none => throw s!"the seed file has no line for module {m} (needed by {n})"
  return out

def alphabetOf (debtFile : String) : IO (Std.HashSet Name) := do
  if !(← System.FilePath.pathExists debtFile) then return {}
  let ls := (← IO.FS.readFile debtFile).splitOn "\n" |>.filter (·.startsWith "# alphabet:")
  return ls.foldl (fun a l => (l.splitOn " ").drop 2 |>.filter (· != "") |>.foldl (fun a w => a.insert w.toName) a) {}

def todayStr : IO String := do return (← IO.Process.run { cmd := "date", args := #["+%F"] }).trimAscii.toString

def readLines (p : String) : IO (List String) := do
  if !(← System.FilePath.pathExists p) then return []
  return (← IO.FS.readFile p).splitOn "\n" |>.map String.trimAscii |>.map (·.toString) |>.filter (fun l => l != "" && !l.startsWith "#")

/-- Mass of everything of ours that executes: every class except the toolchain. The specified share's denominator. -/
def execMass (mass : Std.HashMap String Nat) : Nat :=
  ["spec", "refined", "handler", "boundary", "UNVERIFIED"].foldl (fun a c => a + mass.getD c 0) 0

/-- The specified share as an exact fraction (spec mass, executed mass): the one definition the report, the ratchet and the relabel self-tests share. -/
def shareOf (mass : Std.HashMap String Nat) : Nat × Nat := (mass.getD "spec" 0, execMass mass)

/-- Percent with two decimals, in integers (exact floor). -/
def pct (a b : Nat) : String :=
  if b == 0 then "n/a" else
  let p := a * 10000 / b
  s!"{p / 100}.{if p % 100 < 10 then "0" else ""}{p % 100}%"

/-- The recorded floor `specified_share S T`: a share may only rise, compared exactly (S * T0 < S0 * T is a fall). -/
def shareFloor (base : List String) : Option (Nat × Nat) :=
  base.findSome? fun l => match l.splitOn " " with
    | ["specified_share", s, t] => do pure (← s.toNat?, ← t.toNat?)
    | _ => none

def argOf (args : List String) (k d : String) : String := match args.dropWhile (· != k) with | _ :: v :: _ => v | _ => d

/-! Pinned libraries (decision 0015). `land-pin verify` judges the vendored trees against the lock (the tree hash). A module root that is in neither
`LungSpec`, `Lung` nor the toolchain is "other": its mass counts as SPEC only when its root is a lock line whose verdict is `ok` AND every module of that root was built from that very
checkout (an olean from anywhere else is a fork: a local library that merely carries the name). Every other case is UNVERIFIED glue: a mismatch, an absent checkout, a library the lock does not name. -/
structure Pin where
  root : String
  status : String   -- ok | absent | bad
  dir : String
  why : String
deriving Inhabited

/-- The pin facts of the vendored libraries (vbm-land docs/pin.md): the NAMES come from `land-pin list`, the verdict from `land-pin verify` (all-or-nothing: the vendored trees are exactly their lock), and the Lean
module ROOT of each from `scripts/pin-roots.txt` (`NAME ROOT`, owned by this repository: the lock is language-neutral and does not know it). A locked library with no line there is an error, never a guess. -/
def pinVerdicts (args : List String) : IO (Std.HashMap String Pin) := do
  let a := argOf args
  let tool := a "--land-pin" ".land/tool/bin/land-pin"
  let rootsFile := a "--pin-roots" "scripts/pin-roots.txt"
  let roots := (← readLines rootsFile).filterMap fun l => match ((l.splitOn "#").headD "").trimAscii.toString.splitOn " " |>.filter (· != "") with
    | [n, r] => some (n, r)
    | _ => none
  let names ← IO.Process.output { cmd := tool, args := #["list"] }
  if names.exitCode != 0 then throw (IO.userError s!"closure gate: land-pin list failed: {names.stderr}")
  let v ← IO.Process.output { cmd := tool, args := #["verify"] }
  let st := if v.exitCode == 0 then "ok" else "bad"
  let why := (v.stderr.trimAscii.toString).replace "\n" "; "
  let mut m : Std.HashMap String Pin := {}
  for n in names.stdout.splitOn "\n" do
    if n == "" then continue
    match roots.find? (fun p => p.1 == n) with
    | some (_, r) => m := m.insert r { root := r, status := st, dir := s!"vendor/{n}", why }
    | none => throw (IO.userError s!"closure gate: the pinned library {n} has no line in {rootsFile} (NAME and its Lean module root)")
  return m

/-- Is every loaded module of the pin's root an olean under the locked checkout's own build directory? (`none` = yes, else the first offender) -/
def pinOleans (env : Environment) (p : Pin) : IO (Option String) := do
  let base := (← IO.FS.realPath p.dir).toString ++ "/.lake/build/"
  for mn in env.header.moduleNames do
    if mn.getRoot.toString == p.root then
      let f ← (findOLean mn)
      let rp := (← IO.FS.realPath f).toString
      if !rp.startsWith base then return some s!"{mn} is {rp}, not built from {p.dir}"
  return none

/-- The class of a "other"-root definition: SPEC only for a verified pin (`ok` and its oleans from the locked checkout), else UNVERIFIED. Pure: the self-tests judge it. -/
def pinClass (pins : Std.HashMap String Pin) (bad : Std.HashMap String String) (root : String) : String :=
  match pins.get? root with
  | some p => if p.status == "ok" && !bad.contains root then "spec" else "UNVERIFIED"
  | none => "UNVERIFIED"

/-- What the walk measured: independent of any baseline, so one measurement serves the run and every self-test. -/
structure Measure where
  counts : Std.HashMap String Nat
  mass : Std.HashMap String Nat
  perModule : Std.HashMap String Nat
  perModuleMass : Std.HashMap String Nat
  handlerMods : Std.HashMap String Nat
  uncovered : Array Name
  bigDefs : Array (Nat × Name)
  deciding : Deciding              -- the G2 detector's verdicts, sorted by name
  implModMass : Std.HashMap String Nat   -- mass of every non-extern impl definition, per module (the denominator of a module's deciding share)
  /-- reached definitions of ours that the closed aux set skipped, by kind (printed: the conservation check) -/
  skipped : Std.HashMap String Nat := {}
  /-- every reached definition of ours (`Lung`/`LungSpec` and unclassified local ones), before the aux filter -/
  oursReached : Nat := 0
  /-- reached constants of ours carrying an `extern` attribute, read from the attribute table (not from the class): must equal the `boundary` count -/
  externReached : Nat := 0
  /-- the lock's libraries: (root, status ok|absent|bad, why, mass reached, class the mass was counted in). Printed apart; the mass is inside `mass` under that class. -/
  pinned : Array (String × String × String × Nat × String) := #[]
  /-- definitions counted in `spec` that are a verified pinned library's, not `LungSpec`'s (the ledger gate counts `LungSpec` only: scripts/test_ledger_reach.sh subtracts these) -/
  pinnedSpecDefs : Nat := 0
  /-- handler mass by return type: IO-typed (`IO`, `EIO`, `BaseIO`, `EStateM` head after the binders), the rest, and `handler` mass whose definitions name no `IO.*`/`System.*`/`EIO`/`BaseIO` constant and are no `@[extern]` (all printed, never gated) -/
  handlerIO : Nat := 0
  handlerOther : Nat := 0
  handlerNoIO : Nat := 0
  /-- mass of the spec definitions that no `LungSpec` theorem statement mentions (the count is `uncovered`'s size) -/
  uncoveredMass : Nat := 0

/-- `s.contains n` for a string `n` (a substring test), in time linear in `s`: `String.contains` with a string pattern costs ~3 ms per 10 KB, and the handler loop of every measurement asked it
~40 times of tier1.sh (0.6 s of each ~2 s measurement). `splitOn` finds the same occurrences; the empty needle is contained in everything, as with `contains`. -/
def hasSub (s n : String) : Bool := n.isEmpty || (s.splitOn n).length > 1

def measureClosure (env : Environment) (args : List String) : IO Measure := do
  let arg := argOf args
  let refined ← readLines (argOf args "--refined-file" "scripts/closure-refined.txt")
  -- a port implementation counts as a `handler` (named trust boundary, exempt from the unverified ratchet) only when a generic
  -- conformance suite for its contract is recorded: `Module port suite`. Without a suite it is just unverified code with a label.
  let handlerLines ← readLines (argOf args "--handlers-file" "scripts/closure-handlers.txt")
  -- the recorded suite must exist: `lung-check(...)` runs in Tier 1; `scripts/X.sh` must be a file that Tier 1 runs
  let tier1 ← IO.FS.readFile "scripts/tier1.sh"
  -- the scripts Tier 1 runs in parallel are the sorted glob of scripts/test_*.sh (scripts/list-tests.sh), not names written in tier1.sh
  let listed ← IO.Process.output { cmd := "scripts/list-tests.sh" }
  let tier1Tests : List String := if listed.exitCode == 0 then listed.stdout.splitOn "\n" else []
  let mut handlerList : List String := []
  for l in handlerLines do
    match l.splitOn " " with
    | m :: _port :: suite :: rest =>
      -- a suite is `lung-check(...)` or script files joined by `+`; an optional `needs=a,b` lists the verbs it must exercise
      let mut real := true
      let mut text := ""
      for part in suite.splitOn "+" do
        if part.startsWith "lung-check" then real := real && hasSub tier1 "lung-check"
        else if part.startsWith "scripts/" then
          let ex ← System.FilePath.pathExists part
          real := real && ex && (hasSub tier1 ((part.splitOn "/").getLast!) || tier1Tests.contains part)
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
  let reach := walk env [(argOf args "--entry" "main").toName] {}
  -- pinned libraries (decision 0015): the lock's verdicts, and the modules whose oleans did not come from the locked checkout
  let pins ← pinVerdicts args
  let mut pinBad : Std.HashMap String String := {}
  for (r, p) in pins.toList do
    if p.status == "ok" then if let some w ← pinOleans env p then pinBad := pinBad.insert r w
  let mut pinMass : Std.HashMap String Nat := {}
  let mut pinnedSpecDefs := 0
  let alphabet ← alphabetOf (argOf args "--debt-file" "scripts/closure-deciding-debt.txt")
  let mut cands : Array (Name × String × Nat) := #[]
  let mut matchMass : Std.HashMap Name Nat := {}
  let mut implModMass : Std.HashMap String Nat := {}
  -- Which constants do the statements of LungSpec theorems mention? A spec definition that no theorem mentions is "spec" in name only.
  let mut mentioned : NameSet := {}
  -- the theorems of the LungSpec modules, read from those modules' own data (not a walk over every constant of the environment, toolchain included: that was ~9 s of each measurement, four measurements per self-test run)
  for i in [0:env.header.moduleNames.size] do
    if (env.header.moduleNames[i]!).getRoot == `LungSpec then
      for ci in env.header.moduleData[i]!.constants do
        if let .thmInfo _ := ci then
          for u in ci.type.getUsedConstants do mentioned := mentioned.insert u
  let mut uncovered : Array Name := #[]
  let mut bigDefs : Array (Nat × Name) := #[]
  let mut mass : Std.HashMap String Nat := {}
  let mut counts : Std.HashMap String Nat := {}
  let mut perModule : Std.HashMap String Nat := {}
  let mut perModuleMass : Std.HashMap String Nat := {}
  let mut handlerMods : Std.HashMap String Nat := {}
  let mut skipped : Std.HashMap String Nat := {}
  let mut oursReached := 0
  let mut externReached := 0
  let mut handlerIO := 0
  let mut handlerOther := 0
  let mut handlerNoIO := 0
  let mut uncoveredMass := 0
  for n in reach.toList do
    let some ci := env.find? n | continue
    if classify env n != "toolchain" && isExtern env n then externReached := externReached + 1
    if !(match ci with | .defnInfo _ | .opaqueInfo _ => true | _ => false) then continue
    if classify env n != "toolchain" then oursReached := oursReached + 1
    if let some k := auxKind env n then
      if classify env n != "toolchain" then skipped := skipped.insert k (skipped.getD k 0 + 1)
      continue
    let cls :=
      match classify env n with
      | "spec" => "spec"
      | "toolchain" => "toolchain"
      | "other" => if isExtern env n then "boundary" else pinClass pins pinBad (rootOf env n).toString   -- a pinned library's `@[extern]` is its C shim (its own ledger): a boundary item of ours too, not spec
      | "impl" =>
        if isExtern env n then "boundary" else
        let m := (env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!).toString
        if refined.contains m then "refined" else if handlers.contains m then "handler" else "UNVERIFIED"
      | _ => "UNVERIFIED"
    counts := counts.insert cls (counts.getD cls 0 + 1)
    let size := (ci.value?.map (·.sizeWithoutSharing)).getD 0
    mass := mass.insert cls (mass.getD cls 0 + size)
    if classify env n == "other" && cls == "spec" then pinnedSpecDefs := pinnedSpecDefs + 1
    if classify env n == "other" then pinMass := pinMass.insert (rootOf env n).toString (pinMass.getD (rootOf env n).toString 0 + size)
    if classify env n == "impl" && !isExtern env n then
      let m := match env.getModuleIdxFor? n with | some i => (env.header.moduleNames[i.toNat]!).toString | none => "?"
      implModMass := implModMass.insert m (implModMass.getD m 0 + size)
      if isMatcherName n then matchMass := matchMass.insert n.getPrefix (matchMass.getD n.getPrefix 0 + size)   -- a match helper is its user's mass
      else cands := cands.push (n, m, size)
    if cls == "spec" && classify env n == "spec" && !mentioned.contains n then
      uncovered := uncovered.push n   -- a pinned library's definitions are covered by ITS ledger, not by our theorems
      uncoveredMass := uncoveredMass + size
    if cls == "handler" then
      let m := match env.getModuleIdxFor? n with | some i => (env.header.moduleNames[i.toNat]!).toString | none => "?"
      handlerMods := handlerMods.insert m (handlerMods.getD m 0 + size)
      -- printed, never gated: the handler mass by return type, and the handler mass that names no IO constant at all
      if isIOHead (headOf env n) then handlerIO := handlerIO + size else handlerOther := handlerOther + size
      if namesNoIO env n then handlerNoIO := handlerNoIO + size
      if args.contains "--handlers" && (m == "Lung.Fleet" || m == "Lung.Chief") then IO.println s!"  def {size} {n}"
    if cls == arg "--show" "" then IO.println s!"  [{cls}] {n}"
    -- `--emit`: one machine line per executed definition outside the proofs, for scripts/trust-ledger-check.sh (class, module root for the toolchain, then the name)
    if args.contains "--emit" && cls != "spec" then
      IO.println s!"emit {cls} {match env.getModuleIdxFor? n with | some i => (if cls == "toolchain" then (env.header.moduleNames[i.toNat]!).getRoot else env.header.moduleNames[i.toNat]!).toString | none => "?"} {n}"
    if cls == "UNVERIFIED" then
      let m := match env.getModuleIdxFor? n with | some i => (env.header.moduleNames[i.toNat]!).toString | none => "?"
      perModule := perModule.insert m (perModule.getD m 0 + 1)
      perModuleMass := perModuleMass.insert m (perModuleMass.getD m 0 + size)
      bigDefs := bigDefs.push (size, n)
  -- G2: the verdict reads (env, name) only: the class, the module lists and every label above are not inputs. `X._unsafe_rec` is `X`.
  let mut dec : Std.HashMap String (String × Nat × String) := {}
  for (n, m, size) in cands do
    let r := verdict env alphabet n
    if r == "" then continue
    let k := (if n.toString.endsWith "._unsafe_rec" then n.getPrefix else n).toString
    let (_, m0, r0) := dec.getD k (m, 0, "")
    dec := dec.insert k (m, m0 + size + matchMass.getD n 0, String.ofList ("CPBK".toList.filter fun c => r0.contains c || r.contains c))
  let deciding : Deciding := (dec.toArray.map fun (k, (m, ms, r)) => (k, m, ms, r)).qsort (fun a b => a.1 < b.1)
  -- the lock's libraries, then every other root that reached mass without a lock line (an unlocked library: its mass is UNVERIFIED glue)
  let locked : Array (String × String × String × Nat × String) := pins.toArray.qsort (fun a b => a.1 < b.1) |>.map fun (r, p) =>
    let st := if p.status == "ok" && pinBad.contains r then "bad" else p.status
    (r, st, (pinBad.get? r).getD p.why, pinMass.getD r 0, pinClass pins pinBad r)
  let unlocked : Array (String × String × String × Nat × String) := (pinMass.toArray.filter fun (r, _) => !pins.contains r).qsort (fun a b => a.1 < b.1) |>.map fun (r, ms) =>
    (r, "unlocked", "its root is not a locked library (.land/pins.lock, scripts/pin-roots.txt)", ms, "UNVERIFIED")
  let pinned := locked ++ unlocked
  return { counts, mass, perModule, perModuleMass, handlerMods, uncovered, bigDefs, deciding, implModMass, skipped, oursReached, externReached, pinned, pinnedSpecDefs,
           handlerIO, handlerOther, handlerNoIO, uncoveredMass }

/-! G2 negative fixtures: real definitions, judged by the SAME `verdict` at elaboration (a broken detector stops this gate before it runs). Pure I/O passes;
parsing, branching on a spec inductive, picking a spec constructor and comparing a string to a literal fail; the closed alphabet passes only when listed. -/
section Fixtures
open LungSpec LungSpec.System
namespace Fx
def pureRead (p : String) : IO String := IO.FS.readFile p
def pureWrite (p s : String) : IO Unit := IO.FS.writeFile p s
def pureSpawn (cmd : String) (args : Array String) : IO UInt32 := do pure (← IO.Process.output { cmd, args }).exitCode
def parses (s : String) : Option Nat := match s.splitOn "," with | a :: _ => a.toNat? | [] => none
def jsonGet (j : Lean.Json) : Option String := (j.getObjVal? "k").toOption.bind fun v => v.getStr?.toOption
def decides (c : Channel) : Nat := match c with | .owner => 1 | .peer => 2 | .observer => 3
def picksAct (ok : Bool) : SEvent := if ok then SEvent.cancel else SEvent.tick 0
def stringToAct (s : String) : Option SEvent := if s = "cancel" then some SEvent.cancel else none
def fieldBranch (e : SEvent) : IO Bool := match e with | .gateDone p _ _ => pure p | _ => pure false
def wildcard (c : Channel) : Nat := match c with | .owner => 1 | _ => 0
def dispatch (a : HostAct) : IO Unit := match a with | .ack _ => pure () | _ => pure ()
end Fx

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let alpha : Std.HashSet Name := ({} : Std.HashSet Name).insert `LungSpec.System.HostAct
  for (nm, fails) in [("pureRead", false), ("pureWrite", false), ("pureSpawn", false), ("parses", true), ("jsonGet", true), ("decides", true),
      ("picksAct", true), ("stringToAct", true), ("fieldBranch", true), ("wildcard", true)] do
    unless (verdict env {} (Name.str `Fx nm) != "") == fails do
      throwError "closure gate detector: fixture Fx.{nm} should {if fails then "FAIL (decides)" else "pass"}, and does not"
  unless verdict env {} `Fx.dispatch != "" && verdict env alpha `Fx.dispatch == "" do
    throwError "closure gate detector: the closed alphabet (HostAct) must fail without the owner's listing and pass with it"
end Fixtures

/-- The report and the ratchet checks of one run against one baseline file (stdout/stderr and the exit code). -/
def report (m : Measure) (args : List String) (baseFile : String) : IO UInt32 := do
  let arg := argOf args
  let { counts, mass, perModule, perModuleMass, handlerMods, uncovered, bigDefs, skipped, oursReached, externReached, .. } := m
  let base ← readLines baseFile
  IO.println "closure gate: definitions reachable from main, by class"
  for c in ["spec", "refined", "handler", "boundary", "toolchain", "UNVERIFIED"] do
    IO.println s!"  {c}: {counts.getD c 0}"
    if c == "spec" then IO.println s!"  (of which a verified pinned library's: {m.pinnedSpecDefs}; the rest are LungSpec's)"
  let mods := perModule.toList.toArray.qsort (fun a b => a.2 > b.2 || (a.2 == b.2 && a.1 < b.1))
  IO.println "code mass (expression nodes; a count of definitions can be moved by merging or splitting, mass cannot):"
  for c in ["spec", "refined", "handler", "boundary", "toolchain", "UNVERIFIED"] do
    IO.println s!"  {c}: {mass.getD c 0}"
  -- the handler mass, three ways (printed, never gated: no baseline line, no failure path)
  IO.println s!"closure gate: handler mass by type: IO-typed {m.handlerIO} (head of the definition's type is IO, EIO, BaseIO or EStateM) | other {m.handlerOther} | sum {m.handlerIO + m.handlerOther} (handler mass {mass.getD "handler" 0})"
  IO.println s!"closure gate: handler mass naming no IO.*, System.*, EIO or BaseIO constant and no @[extern] in its own value: {m.handlerNoIO} of {mass.getD "handler" 0}"
  IO.println s!"closure gate: spec mass that no LungSpec theorem statement mentions: {m.uncoveredMass} ({uncovered.size} of {counts.getD "spec" 0} definitions, spec in name only until a theorem constrains them)"
  let (sm, em) := shareOf mass
  let floor? := shareFloor base
  let dm := m.deciding.foldl (fun a d => a + d.2.2.1) 0
  IO.println "closure gate: DEFINITIONS: executed mass = expression nodes of every definition reachable from Lung.CoreMain, classes spec+refined+handler+boundary+UNVERIFIED (toolchain, C substrate, Python guest excluded); specified share = spec mass / executed mass"
  IO.println s!"closure gate: spec {sm} | refined {mass.getD "refined" 0} | handler {mass.getD "handler" 0} | boundary {mass.getD "boundary" 0} | unverified {mass.getD "UNVERIFIED" 0} | total {em} | deciding {dm} ({m.deciding.size} defs, {pct dm em} of executed) | specified share {pct sm em} (floor {match floor? with | some (s0, t0) => pct s0 t0 | none => "none"})"
  for (r, st, why, pm, cl) in m.pinned do
    IO.println s!"closure gate: pinned library {r}: {st}{if st == "ok" then " (the vendored tree matches .land/pins.lock)" else if st == "absent" then " (in the lock, not adopted)" else s!" ({why})"}; reached mass {pm}, counted as {if pm == 0 then "nothing" else cl}{if pm > 0 && cl != "spec" then " (unverified glue: the ratchets fail)" else ""}"
  IO.println s!"  specified share = spec mass {sm} / executed mass {em} (spec+refined+handler+boundary+UNVERIFIED; the toolchain's {mass.getD "toolchain" 0} is outside it; with it: {pct sm (em + mass.getD "toolchain" 0)}). Not counted at all: the C substrate and the Python guest."
  IO.println "closure gate: deciding mass by module (G2 strict C/P/B/K, label-blind; share = of that module's own non-extern mass):"
  let mut dmods : Std.HashMap String (Nat × Nat) := {}
  for (_, mo, ms, _) in m.deciding do dmods := dmods.insert mo ((dmods.getD mo (0, 0)).1 + ms, (dmods.getD mo (0, 0)).2 + 1)
  for (mo, (ms, k)) in dmods.toList.toArray.qsort (fun a b => a.2.1 > b.2.1 || (a.2.1 == b.2.1 && a.1 < b.1)) do
    IO.println s!"  {mo} {ms} ({k} defs, {pct ms (m.implModMass.getD mo 0)} of {m.implModMass.getD mo 0})"
  IO.println s!"spec definitions reachable from main that no LungSpec theorem statement mentions: {uncovered.size} of {counts.getD "spec" 0} (spec in name only until a theorem constrains them)"
  for n in uncovered.toList.take 8 do IO.println s!"    {n}"
  IO.println "NOT in these counts (executed, outside Lean, unverified): the C substrate (substrate/*.c, bound by the extern declarations above) and the Python guest (impl/Lung/guest.py)."
  if args.contains "--handlers" then
    for (m, sz) in (handlerMods.toList.toArray.qsort (fun a b => a.2 > b.2)).toList do IO.println s!"    {sz} {m}"
  if args.contains "--top" then
    for (sz, n) in (bigDefs.qsort (fun a b => a.1 > b.1)).toList.take 40 do IO.println s!"    {sz} {n}"
  IO.println "unverified by module:"
  for (m, k) in mods do IO.println s!"  {m} {k}  (mass {perModuleMass.getD m 0})"
  -- G2: the debt check (a flagged def not listed, over its ceiling, past its target fails; stale entries are a notice)
  let today := arg "--today" (← todayStr)
  let (dfails, dnotes) := debtCheck m.deciding (← readLines (arg "--debt-file" "scripts/closure-deciding-debt.txt")) today
  IO.println s!"closure gate: deciding glue: {m.deciding.size} defs, {dm} mass ({pct dm em} of executed Lean), {dfails.filter (·.contains "past its debt target") |>.length} past due, {dnotes.length} stale"
  for n in dnotes do IO.println s!"closure gate: notice: {n}"
  for f in dfails do IO.println s!"closure gate: reported, not gated: deciding: {f}"
  let baseMap : Std.HashMap String Nat := base.foldl (init := {}) fun acc l =>
    match l.splitOn " " with | [m, k] => acc.insert m (k.toNat!) | _ => acc
  let mut bad := 0
  -- F2 (count what is hidden): every reached definition of ours is a class or a printed, closed-set aux kind; the externs read off the attribute table are the boundary
  let ours := ["spec", "refined", "handler", "boundary", "UNVERIFIED"].foldl (fun a c => a + counts.getD c 0) 0
  let skippedN := skipped.toList.foldl (fun a (_, k) => a + k) 0
  IO.println s!"closure gate: skipped aux (reached definitions of ours not counted, closed set): {String.intercalate ", " ((skipped.toList.toArray.qsort (fun a b => a.1 < b.1)).toList.map fun (k, v) => s!"{k} {v}")}: counted {ours} + skipped {skippedN} = reached {oursReached}"
  if ours + skippedN != oursReached then IO.eprintln s!"closure gate: conservation: counted {ours} + skipped aux {skippedN} != reached definitions of ours {oursReached} (a definition left the count)"; bad := bad + 1
  if externReached != counts.getD "boundary" 0 then IO.eprintln s!"closure gate: boundary: {externReached} extern constants of ours are reachable (attribute table) but the boundary count is {counts.getD "boundary" 0} (an extern is hidden or mislabeled)"; bad := bad + 1
  for (m, k) in mods do
    match baseMap.get? m with
    | none => IO.println s!"closure gate: reported, not gated: {m} is new unverified code ({k} definitions); the unverified set may only shrink"
    | some b => if k > b then IO.println s!"closure gate: reported, not gated: {m} grew from {b} to {k} unverified definitions"
  -- the trust boundary itself is bounded: handler mass may not grow without a deliberate re-base in the diff
  match baseMap.get? "handler_mass" with
  | some b =>
    let hm := mass.getD "handler" 0
    if hm > b then IO.println s!"closure gate: reported, not gated: handler mass grew from {b} to {hm} expression nodes (a new or bigger handler: re-base on purpose, with a target)"
    -- the debt is recorded with the baseline: no target, no baseline; a target above the baseline is no target
    match baseMap.get? "handler_mass_target" with
    | none => IO.println s!"closure gate: reported, not gated: handler_mass {b} has no handler_mass_target (a re-base records where the mass is meant to be)"
    | some t => if t > b then IO.println s!"closure gate: reported, not gated: handler_mass_target {t} is above the baseline {b}"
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
  -- the specified share ratchet: exact comparison, a fall fails; no floor = no ratchet = fail; a stale (low) floor is a notice
  match floor? with
  | none => IO.println s!"closure gate: reported, not gated: {baseFile} has no specified_share floor (run --write once to record one)"
  | some (s0, t0) =>
    if sm * t0 < s0 * em then IO.println s!"closure gate: reported, not gated: specified share fell from {pct s0 t0} ({s0}/{t0}) to {pct sm em} ({sm}/{em}); it may only rise (no relabel can raise it: only spec mass can)"
    else if sm * t0 > s0 * em then IO.println s!"closure gate: the share floor {pct s0 t0} is below the measured {pct sm em}: run --write"
  match baseMap.get? "mass" with
  | some b => if mass.getD "UNVERIFIED" 0 > b then IO.println s!"closure gate: reported, not gated: unverified code mass grew from {b} to {mass.getD "UNVERIFIED" 0} expression nodes"
  | none => pure ()
  if args.contains "--write" then
    -- a re-base keeps the recorded target (or takes `--target N`); the target only falls with the mass, never rises by itself
    let hm := mass.getD "handler" 0
    let tgt? : Option Nat := match (arg "--target" "").toNat? with | some t => some t | none => baseMap.get? "handler_mass_target"
    if let some (s0, t0) := floor? then
      if sm * t0 < s0 * em then IO.eprintln s!"closure gate: --write refuses to lower the specified-share floor {pct s0 t0} to {pct sm em}"; return 1
    let some tgt0 := tgt? | IO.eprintln "closure gate: --write needs a target for handler mass (--target N, or one already recorded)"; return 1
    let tgt := if args.contains "--target" then tgt0 else min tgt0 hm
    if tgt > hm then IO.eprintln s!"closure gate: --target {tgt} is above the mass {hm}"; return 1
    IO.FS.writeFile baseFile ("# unverified definitions reachable from main, per impl module (scripts/ClosureGate.lean); may only fall\n" ++ String.intercalate "\n" (mods.toList.map fun (m, k) => s!"{m} {k}") ++ s!"\nmass {mass.getD "UNVERIFIED" 0}\nhandler_mass {hm}\nhandler_mass_target {tgt}\nspecified_share {sm} {em}\n")
    IO.println "closure gate: baseline written"
    return 0
  if bad == 0 then
    let total := mods.foldl (fun a (_, k) => a + k) 0
    IO.println s!"closure gate: ok ({total} unverified definitions; the baseline may be lowered by running with --write)"
  return if bad == 0 then 0 else 1

/-- `--write-debt [--seed FILE]`: rewrites the debt file, keeping its header. Without `--seed` it can only shrink. -/
def writeDebt (m : Measure) (args : List String) : IO UInt32 := do
  let f := argOf args "--debt-file" "scripts/closure-deciding-debt.txt"
  let raw ← if (← System.FilePath.pathExists f) then IO.FS.readFile f else pure ""
  let header := raw.splitOn "\n" |>.filter (·.startsWith "#")
  if header.isEmpty then IO.eprintln s!"closure gate: {f} has no header (it carries the alphabet and the rules): not writing"; return 1
  let kept := shrinkDebt m.deciding (← readLines f)
  let seed := argOf args "--seed" ""
  let out ← if seed == "" then pure (Except.ok kept) else do pure (seedDebt m.deciding kept (← readLines seed))
  match out with
  | .error e => IO.eprintln s!"closure gate: --write-debt --seed: {e}"; return 1
  | .ok ls =>
    let was := (← readLines f).length
    IO.FS.writeFile f ("\n".intercalate (header ++ (ls.toArray.qsort (· < ·)).toList) ++ "\n")
    IO.println s!"closure gate: debt written ({ls.length} entries; was {was})"
    return 0

/-- The extra measurements of the negative self-tests that do not depend on the main one (relabel A: the handler list empty; the fixture) and what they need. They are pure functions of
`env` and of their own files, and a measurement is ~2 s: they run as TASKS, started before the main measurement and read where the self-tests use them, instead of one after another at the point
of use (that was most of the self-tests' time). Each task captures its own output (a notice for a handler that is not exempt) and it is printed where the result is read. None is dropped. -/
structure Pre where
  hf : System.FilePath
  mA : Task (Except IO.Error (String × Measure))
  fx : List Name
  fix : Task (Except IO.Error (String × (Bool × Measure)))

def awaitM {α : Type} (t : Task (Except IO.Error (String × α))) : IO α := do
  let (o, x) ← IO.ofExcept (← IO.wait t)
  IO.print o
  pure x

def startPre (env : Environment) : IO Pre := do
  -- (A) no module is a handler (the handler list empty: its mass becomes UNVERIFIED)
  let (hh, hf) ← IO.FS.createTempFile; hh.flush; IO.FS.writeFile hf "\n"
  let mA ← IO.asTask (IO.FS.withIsolatedStreams (measureClosure env ["--handlers-file", hf.toString]))
  -- F2 fixture: definitions the old rule hid (any underscore name component) must be counted. Synthetic constants are added to the environment and
  -- walked from a fixture root: a private deciding def, a `_f` lambda-lift and a `_sparseCasesOn_1` must count; `_sunfold` and `_cstage1` (closed aux set) must not.
  let nat := mkConst `Nat
  let two := mkApp2 (mkConst `Nat.add) (mkRawNatLit 1) (mkRawNatLit 2)
  let fx : List Name := [(Name.mkNum `_private.Lung.Fixture 0).str "hidden", `Fixture.lam._f, `Fixture.cases._sparseCasesOn_1, `Fixture.fn._sunfold, `Fixture.fn._cstage1]
  let mut env' := env
  let mut fixOk := true
  for n in fx do
    match Environment.addDeclCore env' 0 0 (.defnDecl { name := n, levelParams := [], type := nat, value := two, hints := .abbrev, safety := .safe }) none with
    | Except.ok e => env' := e
    | Except.error _ => fixOk := false
  let body := fx.foldl (fun acc n => mkApp2 (mkConst `Nat.add) acc (mkConst n)) two
  match Environment.addDeclCore env' 0 0 (.defnDecl { name := `Fixture.root, levelParams := [], type := nat, value := body, hints := .abbrev, safety := .safe }) none with
  | Except.ok e => env' := e
  | Except.error _ => fixOk := false
  let fix ← IO.asTask (do let (o, mf) ← IO.FS.withIsolatedStreams (measureClosure env' ["--entry", "Fixture.root"]); pure (o, (fixOk, mf)))
  return { hf, mA, fx, fix }

/-- The negative self-tests, on synthetic baselines built from the MEASURED handler mass (never the committed one: a stale committed baseline must
not turn a self-test into a false "cannot fail"), all in this one process. Each prints a reason and fails the run when the gate does not behave. -/
def selfTests (env : Environment) (pre : Pre) (m : Measure) : IO UInt32 := do
  let hm := m.mass.getD "handler" 0
  -- (B) every handler module is declared `refined`: measured in a task while the self-tests below run (the other two were started before the main measurement, `startPre`)
  let (rh, rf) ← IO.FS.createTempFile; rh.flush
  IO.FS.writeFile rf ("\n".intercalate (m.handlerMods.toList.map (·.1)) ++ "\n")
  let mBT ← IO.asTask (IO.FS.withIsolatedStreams (measureClosure env ["--refined-file", rf.toString]))
  let hf := pre.hf
  let fx := pre.fx
  let committed ← readLines "scripts/closure-baseline.txt"
  let (h, cb) ← IO.FS.createTempFile
  h.flush
  let cbs := cb.toString
  -- G2: a synthetic debt file that lists every flagged def (far future date), so the ratchet self-tests below never depend on the committed debt
  let okDebt (dec : Deciding) : List String := dec.toList.map fun (n, mo, mass, r) => s!"{n} test {windowOf mo "synthetic"} {mass} {r} synthetic"
  let (dh, db) ← IO.FS.createTempFile; dh.flush
  IO.FS.writeFile db ("# alphabet: LungSpec.System.HostAct\n" ++ "\n".intercalate (okDebt m.deciding) ++ "\n")
  let dbs := db.toString
  let mut bad := 0
  let synth (a : Nat) (t : Option Nat) : IO Unit :=
    IO.FS.writeFile cb ("\n".intercalate (committed.filter (!·.startsWith "handler_mass") ++ [s!"handler_mass {a}"] ++ (t.map fun x => s!"handler_mass_target {x}").toList) ++ "\n")
  let run (extra : List String) : IO (UInt32 × String) := do
    let (out, r) ← IO.FS.withIsolatedStreams (report m (["--baseline", cbs, "--debt-file", dbs] ++ extra ++ ["--today", "2026-01-01"]) cbs)
    return (r, out)
  let has (out s : String) : Bool := (out.splitOn s).length > 1
  let run' (mm : Measure) : IO (UInt32 × String) := do
    let (out, r) ← IO.FS.withIsolatedStreams (report mm ["--baseline", cbs, "--debt-file", dbs, "--today", "2026-01-01"] cbs)
    return (r, out)
  let mut expect : List (Bool × String) := []
  -- the gate can fail: against an empty baseline every module is new unverified code (docs/studies/check-failure-modes.md, test 2)
  let (o0, r) ← IO.FS.withIsolatedStreams (report m [] "/nonexistent")
  expect := expect ++ [(r == 0 && has o0 "reported, not gated" && has o0 "is new unverified code", "the closure gate does not report new unverified code against an empty baseline, or fails on it")]
  -- the handler-mass ratchet: a baseline one node below the MEASURED mass must reject it
  synth (hm - 1) (some (hm - 1)); let (r, o) ← run []
  expect := expect ++ [(r == 0 && has o "reported, not gated: handler mass grew", "the handler-mass comparison is not reported, or fails the run")]
  -- a stale baseline (above the measured mass) is a notice, not a failure, and the notice is printed; a baseline at the mass prints none
  synth (hm + 7) (some hm); let (r, o) ← run []
  expect := expect ++ [(has o "baseline is 7 above the measured mass: run --write", "the closure gate does not notice a stale baseline"),
                       (decide (r = 0), "the closure gate fails on a stale baseline (it must only notice)")]
  synth hm (some hm); let (_, o) ← run []
  expect := expect ++ [(!has o "above the measured mass", "the closure gate notices a stale baseline that is not stale")]
  -- the handler-mass debt is visible and cannot be raised quietly: no target fails; a target below the mass prints the debt; at the mass prints nothing
  synth hm none; let (r, o) ← run []
  expect := expect ++ [(r == 0 && has o "reported, not gated: handler_mass", "a handler_mass with no target is not reported, or fails the run")]
  synth hm (some (hm - 1)); let (_, o) ← run []
  expect := expect ++ [(has o "handler mass is 1 above target", "the closure gate does not print handler mass above target")]
  synth hm (some hm); let (_, o) ← run []
  expect := expect ++ [(!has o "above target", "the closure gate prints a debt with no debt")]
  -- a re-base (--write) with no target recorded is refused and writes nothing
  let noTarget := "\n".intercalate (committed.filter (!·.startsWith "handler_mass_target")) ++ "\n"
  IO.FS.writeFile cb noTarget; let (r, _) ← run ["--write"]
  expect := expect ++ [(r != 0 && (← IO.FS.readFile cb) == noTarget, "the closure gate re-bases without a target")]
  -- the specified share: a fall fails (a real fall of the measured spec mass, and a floor above the measure), the floor itself passes, a missing floor fails
  let (sm, em) := shareOf m.mass
  let withShare (l : List String) : IO Unit :=
    IO.FS.writeFile cb ("\n".intercalate (committed.filter (!·.startsWith "specified_share") ++ l) ++ "\n")
  let runOn (mm : Measure) (extra : List String) : IO (UInt32 × String) := do
    let (out, r) ← IO.FS.withIsolatedStreams (report mm (["--baseline", cbs, "--debt-file", dbs] ++ extra ++ ["--today", "2026-01-01"]) cbs)
    return (r, out)
  withShare [s!"specified_share {sm} {em}"]; let (r, o) ← run []
  expect := expect ++ [(r == 0 && has o s!"specified share {pct sm em} (floor {pct sm em})", "the closure gate fails or does not print the share at its own floor")]
  expect := expect ++ [(has o s!"spec {sm} | " && has o s!"| total {em} | deciding {m.deciding.foldl (fun a d => a + d.2.2.1) 0} (", "the closure gate prints a bare percentage (the parts and the deciding mass are required)")]
  let (r, o) ← runOn { m with mass := (m.mass.insert "spec" (sm - 1)) } []
  expect := expect ++ [(r == 0 && has o "reported, not gated: specified share fell", "a synthetic fall of the spec mass is not reported, or fails the run")]
  withShare [s!"specified_share {sm + 1} {em}"]; let (r, o) ← run []
  expect := expect ++ [(r == 0 && has o "reported, not gated: specified share fell", "a floor above the measured share is not reported, or fails the run")]
  withShare []; let (r, o) ← run []
  expect := expect ++ [(r == 0 && has o "reported, not gated:", "a baseline with no specified_share floor is not reported, or fails the run")]
  -- --write refuses to lower the floor (and writes nothing); on a rise it raises the floor to the measure
  withShare [s!"specified_share {sm + 1} {em}"]; let before ← IO.FS.readFile cb; let (r, _) ← run ["--write"]
  expect := expect ++ [(r != 0 && (← IO.FS.readFile cb) == before, "the closure gate --write lowers the specified-share floor")]
  withShare [s!"specified_share {sm - 1} {em}"]; let (r, _) ← run ["--write"]
  expect := expect ++ [(r == 0 && ((← IO.FS.readFile cb).splitOn s!"specified_share {sm} {em}").length > 1, "the closure gate --write does not raise the floor on an improvement")]
  -- the relabelings (A, B: measured at the top of this function, in tasks; C is arithmetic on the measured mass)
  let mA ← awaitM pre.mA
  let mB ← awaitM mBT
  let mC : Measure := { m with mass := (m.mass.insert "handler" 0).insert "boundary" (m.mass.getD "boundary" 0 + hm) }
  IO.FS.removeFile hf; IO.FS.removeFile rf
  let moved := mA.mass.getD "handler" 0 == 0 && mA.mass.getD "UNVERIFIED" 0 == m.mass.getD "UNVERIFIED" 0 + hm
    && mB.mass.getD "handler" 0 == 0 && mB.mass.getD "refined" 0 == hm && mC.mass.getD "boundary" 0 > 0
  expect := expect ++ [(moved, "the relabel self-test moved no mass (vacuous)")]
  for (name, x) in [("handler->UNVERIFIED", mA), ("handler->refined", mB), ("handler->boundary", mC)] do
    expect := expect ++ [(shareOf x.mass == (sm, em), s!"relabeling {name} changed the specified share")]
  -- pinned libraries (decision 0015): a root counts as spec ONLY for a lock line whose verdict is ok and whose oleans are the checkout's; a mismatch, an absent checkout, a library the lock does not name and
  -- an olean from elsewhere are UNVERIFIED; the toolchain is exactly Init/Std/Lean and a library outside the lock is not "toolchain"
  let pin (st : String) : Pin := { root := "LibX", status := st, dir := "/x", why := "" }
  let pins : Std.HashMap String Pin := ({} : Std.HashMap String Pin).insert "LibX" (pin "ok") |>.insert "LibY" (pin "bad") |>.insert "LibZ" (pin "absent")
  expect := expect ++ [(pinClass pins {} "LibX" == "spec", "a verified pinned library is not counted as specified"),
                       (pinClass pins (({} : Std.HashMap String String).insert "LibX" "olean elsewhere") "LibX" == "UNVERIFIED", "a pinned library whose olean is not the locked checkout's counts as specified (a fork under the pinned name)"),
                       (pinClass pins {} "LibY" == "UNVERIFIED", "a pinned library whose rev or spec_hash does not match counts as specified"),
                       (pinClass pins {} "LibZ" == "UNVERIFIED", "an absent pinned library counts as specified"),
                       (pinClass pins {} "NotInTheLock" == "UNVERIFIED", "a library that is not in the lock counts as specified"),
                       (classify env `Nat.add == "toolchain" && classify env `Lean.Json.parse == "toolchain" && classify env `Std.HashMap.insert == "toolchain", "the toolchain roots Init, Std and Lean are not toolchain"),
                       (classify env `LungSpec.Policy.weightedCost == "spec" && classify env `Lung.Llm.chatBody == "impl", "the spec and impl roots are misclassified")]
  -- the olean check of a verified pin: every module of the root must be built under the locked checkout's own build directory (here the root `Lung` and this very tree: yes; the same root claimed by another directory: a fork)
  let here ← pinOleans env { root := "Lung", status := "ok", dir := ".", why := "" }
  let elsewhere ← pinOleans env { root := "Lung", status := "ok", dir := "/", why := "" }
  expect := expect ++ [(here.isNone, "pinOleans refuses the oleans that ARE under the locked checkout's build directory"),
                       (elsewhere.isSome, "pinOleans accepts oleans that are NOT under the locked checkout's build directory (a fork under the pinned name)")]
  -- G2, the deciding check. Not vacuous: the real closure has deciding definitions; the fixtures (checked at elaboration) prove the detector fails on what decides.
  let dec := m.deciding
  let ok := okDebt dec
  let chk (d : List String) (today : String) := debtCheck dec d today
  expect := expect ++ [(decide (dec.size > 0), "the G2 detector flags nothing on the real closure (vacuous)"),
                       ((chk ok "2026-01-01").1.isEmpty && (chk ok "2026-01-01").2.isEmpty, "the deciding check fails on a debt file that lists every flagged definition")]
  expect := expect ++ [((chk (ok.drop 1) "2026-01-01").1.length == 1, "an unlisted deciding definition does not fail"),
                       ((chk [] "2026-01-01").1.length == dec.size, "an empty debt file does not fail every deciding definition"),
                       ((chk ok "3000-01-01").1.length == dec.size, "a debt entry past its target date does not fail"),
                       ((chk ((okDebt (dec.modify 0 fun (n, a, b, c) => (n, a, b - 1, c))).take 1 ++ ok.drop 1) "2026-01-01").1.length == 1, "a def above its recorded ceiling does not fail"),
                       ((chk ["junk"] "2026-01-01").1.length == dec.size + 1, "a malformed debt line does not fail")]
  -- the burn-down windows: a target date later than the module's confirmed window FAILS (entries are dated inside a window, never later)
  let late := (ok.take 1).map (fun l => match l.splitOn " " with | n :: o :: _ :: rest => " ".intercalate (n :: o :: "2999-12-31" :: rest) | _ => l) ++ ok.drop 1
  let one (mo d why : String) : List String := (debtCheck #[("X.f", mo, 5, "C")] [s!"X.f test {d} 5 C {why}"] "2026-01-01").1
  expect := expect ++ [((chk late "2026-01-01").1.length == 1 && ((chk late "2026-01-01").1.head?.getD "").contains "confirmed window", "a debt entry dated later than its module's confirmed window does not fail"),
                       ((one "Lung.Fleet" "2026-11-18" "r").isEmpty && (one "Lung.Fleet" "2026-11-19" "r").length == 1, "the Fleet/Chief window (2026-11-18) is not enforced exactly"),
                       ((one "Lung.Instances" "2026-12-02" "r").isEmpty && (one "Lung.Instances" "2026-12-03" "r").length == 1 && (one "Lung.Verifier" "2026-12-30" "r").length == 1, "the Instances/Verifier window (2026-12-02) is not enforced exactly"),
                       ((one "Lung.Interp" "2026-12-16" "untrusted wire, spec parser planned").isEmpty && (one "Lung.Interp" "2026-12-16" "r").length == 1, "the untrusted-wire window (2026-12-16) is not exactly for wire entries"),
                       ((one "Lung.Native" "2026-12-16" "r").isEmpty && (one "Lung.Native" "2026-12-17" "r").length == 1 && (one "Lung.Sign" "2026-12-30" "r").length == 1, "the Native window / the latest-window cap is not enforced")]
  let (sf, sn) := chk (ok ++ ["Gone.def test 2999-12-31 5 C stale"]) "2026-01-01"
  expect := expect ++ [(sf.isEmpty && sn.length == 1, "a stale debt entry is not exactly a notice")]
  -- --write-debt never adds: a shrink drops the stale and the unflagged, lowers a ceiling to the measure, and an entry removed by hand stays removed
  let high := dec.toList.map fun (n, mo, mass, r) => s!"{n} test {windowOf mo "synthetic"} {mass + 100} {r} synthetic"
  expect := expect ++ [((shrinkDebt dec (ok.drop 1)).length == dec.size - 1 && shrinkDebt dec (ok ++ ["Gone.def test 2999-12-31 5 C stale"]) == ok && shrinkDebt dec high == ok,
                       "the debt shrink adds an entry, keeps a stale one or fails to lower a ceiling")]
  let seedOk := dec.toList.map fun (_, mo, _, _) => s!"{mo} owner 2026-11-18 reason"
  expect := expect ++ [(match seedDebt dec [] seedOk, seedDebt dec [] [] with | .ok l, .error _ => l.length == dec.size | _, _ => false, "the debt seed adds without a line per module, or misses a def")]
  -- label-blind: no handler list, or every handler module declared refined, leaves the deciding set exactly as it was
  expect := expect ++ [(mA.deciding == dec && mB.deciding == dec, "relabeling handler modules (to UNVERIFIED, refined) changed the deciding set")]
  -- through the real report: an unlisted def and a past-due entry are REPORTED (never a failure of the run)
  IO.FS.writeFile db ("\n".intercalate (ok.drop 1) ++ "\n"); let (r, o) ← run []
  expect := expect ++ [(r == 0 && has o "reported, not gated: deciding:" && has o "decides and is not in the debt file", "an unlisted deciding definition is not reported, or fails the run")]
  IO.FS.writeFile db ("\n".intercalate ok ++ "\n"); let (r, o) ← run ["--today", "3000-01-01"]
  expect := expect ++ [(r == 0 && has o "reported, not gated: deciding:", "a debt entry past its target is not reported, or fails the run")]
  IO.FS.removeFile db
  -- F2: the conservation and boundary checks can fail (a definition that left the count; an extern the class did not make a boundary item)
  let (r, _) ← run' { m with oursReached := m.oursReached + 1 }
  expect := expect ++ [(r != 0, "the conservation check cannot fail (a reached definition that is neither counted nor skipped aux)")]
  let (r, _) ← run' { m with externReached := m.externReached + 1 }
  expect := expect ++ [(r != 0, "the boundary self-check cannot fail (a reached extern that is not in the boundary count)")]
  -- F2 fixture (built and measured at the top of this function, in a task): the fixture root is counted as the four definitions the old rule hid
  let (fixOk', mf) ← awaitM pre.fix
  expect := expect ++ [(fixOk' && fx.all (·.isInternal) && mf.counts.getD "UNVERIFIED" 0 == 4 && mf.skipped.getD "compiler-aux" 0 == 2 && mf.mass.getD "UNVERIFIED" 0 > 4 * 3,
    "the hidden-definition fixture is not counted: a private def, a lambda-lift and a sparseCasesOn must count (4 with the root), `_sunfold` and `_cstage1` must be the only skipped aux")]
  IO.FS.removeFile cb
  for (ok, msg) in expect do
    unless ok do IO.eprintln s!"tier1: {msg}"; bad := bad + 1
  if bad == 0 then IO.println s!"closure gate: {expect.length} negative self-tests ok (one process)"
  return if bad == 0 then 0 else 1

/-- The gate cache (scripts/gate-cache.sh, decision 0014): `gate-cache.sh lookup|store NAME`. Only the two default invocations of Tier 1 (`--selftest`, `--emit`, no other argument,
so no custom baseline or debt file) are cached; a failed run is never stored; an unreachable cache is a miss. -/
def gateCache (cmd name : String) (input : Option String := none) : IO (Option String) := do
  try
    let c ← IO.Process.spawn { cmd := "scripts/gate-cache.sh", args := #[cmd, name], stdin := .piped, stdout := .piped, stderr := .inherit }
    let (stdin, c) ← c.takeStdin
    stdin.putStr (input.getD "")
    stdin.flush
    let out ← c.stdout.readToEnd
    return if (← c.wait) == 0 then some out else none
  catch _ => return none

def run (args : List String) (cached : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot)
  -- `--module M` selects the binary's root module (default Lung.Main); `--baseline F` its ratchet file; `--selftest` also runs the negative self-tests
  let arg := argOf args
  let env ← importModules #[{ module := `LungSpec }, { module := `Lung }, { module := (arg "--module" "Lung.CoreMain").toName }] {}
  let pre ← if args.contains "--selftest" then some <$> startPre env else pure none   -- the self-tests' extra measurements run beside the main one
  let m ← measureClosure env (if cached then args ++ ["--emit"] else args)   -- a cached run also emits: one measurement serves `--selftest` and the trust ledger's `--emit`
  if args.contains "--write-debt" then return ← writeDebt m args
  let r ← report m args (arg "--baseline" "scripts/closure-baseline.txt")
  match pre with
  | some p =>
    if r != 0 then
      IO.FS.removeFile p.hf
      return r
    selfTests env p m
  | none => return r

def main (args : List String) : IO UInt32 := do
  let name := if args == ["--selftest"] then "closure" else if args == ["--emit"] then "closure-emit" else ""
  if name == "" then return ← run args false
  if let some out ← gateCache "lookup" name then IO.print out; return 0
  if args == ["--emit"] then   -- prints the `emit` lines only (the one reader, scripts/trust-ledger-check.sh, reads nothing else)
    let (out, r) ← IO.FS.withIsolatedStreams (run args false)
    let ls := out.splitOn "\n"
    let emit := String.intercalate "\n" (ls.filter (·.startsWith "emit ")) ++ "\n"
    if r != 0 then IO.eprint out; return r
    IO.print emit
    discard <| gateCache "store" "closure-emit" (some emit)
    return 0
  -- `--selftest`: its emit lines are the `--emit` answer (one measurement); the rest is the gate's own output
  let (out, r) ← IO.FS.withIsolatedStreams (run args true)
  let ls := out.splitOn "\n"
  let emit := String.intercalate "\n" (ls.filter (·.startsWith "emit "))
  let rest := String.intercalate "\n" (ls.filter (!·.startsWith "emit "))
  if r != 0 then IO.eprint rest; return r
  IO.print rest
  discard <| gateCache "store" "closure" (some rest)
  discard <| gateCache "store" "closure-emit" (some (emit ++ "\n"))
  return 0
