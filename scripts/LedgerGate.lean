import Lean
import LungSpec.Ledger
/-! Tier 1 ledger gate (decision 0007, section 7): renders `docs/proof-ledger.md` from `LungSpec.Ledger.ledger`, checks that
every named theorem exists and is a theorem, and ratchets the counts against `scripts/ledger-baseline.txt`
(proved may only rise, open may only fall). `--write` updates the baseline. Exit 1 on regression.

"Proved" means proved about code the binary runs (owner ruling). The gate walks the definitions `lung-agent` (`main` of `Lung.CoreMain`)
reaches, the same walk as `scripts/ClosureGate.lean`, and classes every cited theorem by the functions its statement mentions:
yes (every one is reached), partly (some), no (none: the statement is about a model the binary never runs). A claim whose cited
theorems are all `no` is shown as partial, not proved. A definition the binary does not name but runs through a refinement theorem
(`scripts/ledger-bridges.txt`: `spec-def theorem reached-def`) counts as reached; the theorem must exist and mention both names.
Sorts (types, predicates) are ignored: only functions can be run. -/
open Lean LungSpec

def isSpec (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with | some i => (env.header.moduleNames[i.toNat]!).getRoot == `LungSpec | none => false

-- the walk and the aux filter are ClosureGate's (the test compares the two counts)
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
        (if (env.find? (Name.str n "_unsafe_rec")).isSome then [Name.str n "_unsafe_rec"] else [])
      walk env (used.toList ++ impl ++ rest) seen

/-- A spec definition that is a function (a type or a predicate cannot be run). -/
def isFn (env : Environment) (n : Name) : Bool :=
  isSpec env n && !isAux env n && match env.find? n with
    | some ci => (let rec go : Expr → Bool | .forallE _ _ b _ => go b | .sort _ => false | _ => true; go ci.type)
    | none => false

/-- 2 = yes (every function the statement mentions is reached), 1 = partly, 0 = no (none is, or it mentions none). -/
def reachOf (env : Environment) (isReached : Name → Bool) (t : Name) : Nat :=
  let fs := ((env.find? t).map (·.type.getUsedConstants)).getD #[] |>.filter (isFn env)
  if fs.any isReached then (if fs.all isReached then 2 else 1) else 0

/-- What the ledger adds to a claim the theorems do not say by themselves (it is generated, so the wording lives here). -/
def caveats : List (String × String) := [
  ("a-spend-cap-stops-and-says-why", "bounds ISSUED CALLS (cap = budget + 1), not real spend: `Agent.spent` is the amount REMAINING (renaming it to `left` is a spec change, the owner's call), an in-flight call's cost saturates, and the call breaker (calls per hour) is the second guard"),
  ("an-observer-cannot-prompt", "proved of the machine, not live: the driver stamps every inbox item owner, sender 1 (Interp.lean:62), so the observer branch is never taken until intake stamps channels"),
  ("a-steer-is-an-inbox-item", "the steer from the parent is live; the follow-up rule (a non-parent sender) is proved of the machine, not live: every inbox sender is 1 until intake stamps senders"),
  ("escalation-goes-up-one-level", "the peer and observer rules are proved of the machine, not live: every inbox item is stamped owner, sender 1 until intake stamps channels")]

def statusName : Status → String
  | .proved _ => "proved" | .partly .. => "partial" | .open_ _ => "open" | .limit _ => "limit"

def run (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LungSpec.Ledger }, { module := `Lung.CoreMain }] {}
  let reach := walk env [`main] {}
  let mut bad := 0
  let nReach := reach.toList.filter (fun n => isSpec env n && !isAux env n && (match env.find? n with | some (.defnInfo _) | some (.opaqueInfo _) => true | _ => false)) |>.length
  IO.println s!"ledger: reach: {nReach} spec definitions reachable from main"
  let arg (k : String) (d : String) : String := match args.dropWhile (· != k) with | _ :: v :: _ => v | _ => d
  let mut bridged : NameSet := {}
  if ← System.FilePath.pathExists (arg "--bridges" "scripts/ledger-bridges.txt") then
    for l in (← IO.FS.readFile (arg "--bridges" "scripts/ledger-bridges.txt")).splitOn "\n" do
      match (l.splitOn " ").map String.toName with
      | [a, thm, b] =>
        let ok := reach.contains b && match env.find? thm with
          | some (.thmInfo ci) => ci.type.getUsedConstants.contains a && ci.type.getUsedConstants.contains b | _ => false
        if ok then bridged := bridged.insert a else IO.eprintln s!"ledger: bridge {a} is not backed: {thm} must be a theorem mentioning {a} and {b}, and {b} must be reached"; bad := bad + 1
      | _ => pure ()
  let isReached (n : Name) := reach.contains n || bridged.contains n
  let mut proved := 0; let mut part := 0; let mut openN := 0; let mut lim := 0; let mut demoted := 0
  let mut seenThm : NameSet := {}; let mut yesThm := 0; let mut partlyThm := 0; let mut noThm := 0; let mut provedYes := 0
  let mut rows : Array String := #[]
  for o in ledger do
    let names := match o.status with | .proved l => l | .partly l _ => l | _ => []
    for n in names do
      match env.find? n with
      | some (.thmInfo _) => pure ()
      | _ => IO.eprintln s!"ledger: {o.slug} names {n}, which is not a theorem"; bad := bad + 1
    let cls := names.map (reachOf env isReached)
    let k := cls.filter (· == 2) |>.length
    for (n, c) in names.zip cls do
      unless seenThm.contains n do
        seenThm := seenThm.insert n
        if c == 2 then yesThm := yesThm + 1 else if c == 1 then partlyThm := partlyThm + 1 else noThm := noThm + 1
    let reached := if names.isEmpty then "-" else if cls.all (· == 2) then "yes" else if cls.all (· == 0) then "no" else s!"partly ({k} of {names.length})"
    let tag (n : Name) : String := match reachOf env isReached n with | 2 => "" | 1 => " ‡" | _ => " †"
    let thmList (l : List Name) : String := ", ".intercalate (l.map fun n => s!"`{n}`{tag n}")
    let cav := match caveats.lookup o.slug with | some c => s!"; caveat: {c}" | none => ""
    match o.status with
    | .proved l =>
      if cls.all (· == 0) && !l.isEmpty then
        demoted := demoted + 1; part := part + 1
        rows := rows.push s!"| `{o.slug}` | partial | {reached} | {thmList l}; open: not reached by `lung-agent`: every cited theorem is about a model the binary never runs (demoted from proved by the reach rule){cav} |"
      else
        proved := proved + 1; if k == l.length then provedYes := provedYes + 1
        rows := rows.push s!"| `{o.slug}` | **proved** | {reached} | {thmList l}{cav} |"
    | .partly l n => part := part + 1; rows := rows.push s!"| `{o.slug}` | partial | {reached} | {thmList l}; open: {n}{cav} |"
    | .open_ n => openN := openN + 1; rows := rows.push s!"| `{o.slug}` | open | - | {n} |"
    | .limit n => lim := lim + 1; rows := rows.push s!"| `{o.slug}` | limit | - | {n} |"
  let total := ledger.length
  let md := "# Obligation ledger\n\nGenerated by `scripts/LedgerGate.lean` from `spec/LungSpec/Ledger.lean`; do not edit. See decision 0007 section 7.\n" ++
    s!"\n**{proved} proved, {part} partial, {openN} open, {lim} limit, of {total}.** Only `proved` may be called verified, and `proved` means proved about code `lung-agent` runs: " ++
    s!"a claim whose cited theorems are all about models the binary never runs is partial ({demoted} demoted by this rule). A `limit` is a claim no machine decides.\n\n" ++
    s!"**reached by lung-agent:** {yesThm} of {seenThm.size} cited theorems are about functions the binary reaches (yes), {partlyThm} about some of them (partly ‡), {noThm} about none (no †); " ++
    s!"{provedYes} of {proved} proved claims are reached through every cited theorem. Reach is by name, from the closure gate's walk (plus the refinement bridges in `scripts/ledger-bridges.txt`); it says the binary runs the function, not that the premises are met or the world is live.\n\n" ++
    "| claim (rung-fleet prop slug, or `system.*`) | status | reached by lung-agent | theorems († model-only, ‡ partly), and what is still open |\n|---|---|---|---|\n" ++ "\n".intercalate rows.toList ++ "\n"
  if !(args.contains "--baseline") && bad == 0 then IO.FS.writeFile "docs/proof-ledger.md" md
  IO.println s!"ledger: {proved} proved, {part} partial, {openN} open, {lim} limit, of {total}"
  IO.println s!"ledger: reached by lung-agent: {yesThm} yes, {partlyThm} partly, {noThm} no of {seenThm.size} cited theorems; {provedYes} of {proved} proved claims fully reached; {demoted} demoted"
  let baseFile := arg "--baseline" "scripts/ledger-baseline.txt"
  let baseTxt ← (do if ← System.FilePath.pathExists baseFile then IO.FS.readFile baseFile else pure "")
  let baseL := baseTxt.splitOn "\n"
  if args.contains "--write" then
    -- comment lines (the documented re-bases) are kept
    let notes := baseL.filter (·.startsWith "#")
    IO.FS.writeFile baseFile (("\n".intercalate notes) ++ (if notes.isEmpty then "" else "\n") ++ s!"proved {proved}\nopen {openN}\ntotal {total}\n")
    return 0
  -- the verdict on a baseline's lines: how many ratchets it breaks
  let verdict (baseL : List String) : IO Nat := do
    let get (k : String) : Nat := (baseL.filterMap fun l => match l.splitOn " " with | [a, b] => if a == k then b.toNat? else none | _ => none).headD 0
    let mut bad := 0
    if proved < get "proved" then IO.eprintln s!"ledger: proved fell from {get "proved"} to {proved}"; bad := bad + 1
    -- open may rise only by the claims newly written down (a discovered obligation is honest; an old one silently reopened is not)
    if baseL.length > 1 && openN > get "open" + (total - get "total") then IO.eprintln s!"ledger: open rose from {get "open"} to {openN} with {total - get "total"} new claim(s)"; bad := bad + 1
    return bad
  bad := bad + (← verdict baseL)
  -- `--selftest`: the gate can fail (check-failure-modes, test 2): a baseline claiming more proved than exist must be rejected, in this same process
  if args.contains "--selftest" && bad == 0 && (← IO.FS.withIsolatedStreams (verdict ["proved 9999", "open 0"])).2 == 0 then
    IO.eprintln "tier1: the ledger gate cannot fail"; return 1
  return if bad == 0 then 0 else 1

/-- The gate cache (scripts/gate-cache.sh, decision 0014): `gate-cache.sh lookup|store ledger`. Only Tier 1's default invocation (`--selftest`, no other argument: no custom baseline or bridges file) is cached, a failed
run is never stored, an unreachable cache is a miss, and the key of a store is taken AFTER the run (the run rewrites docs/proof-ledger.md, which is one of the key's inputs). -/
def gateCache (cmd : String) (input : String := "") : IO (Option String) := do
  try
    let c ← IO.Process.spawn { cmd := "scripts/gate-cache.sh", args := #[cmd, "ledger"], stdin := .piped, stdout := .piped, stderr := .inherit }
    let (stdin, c) ← c.takeStdin
    stdin.putStr input
    stdin.flush
    let out ← c.stdout.readToEnd
    return if (← c.wait) == 0 then some out else none
  catch _ => return none

def main (args : List String) : IO UInt32 := do
  if args != ["--selftest"] then return ← run args
  if let some out ← gateCache "lookup" then IO.print out; return 0
  let (out, r) ← IO.FS.withIsolatedStreams (run args)
  if r != 0 then IO.eprint out; return r
  IO.print out
  discard <| gateCache "store" out
  return 0
