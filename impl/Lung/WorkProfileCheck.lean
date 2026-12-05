import LeanJson.Compat
import LungSpec.WorkProfile
/-! # WorkProfile: the spec's reading of the host profile against the real `jq` reads `pool/claim` makes

`pool/claim` reads the host profile with `jq`, defaulting numbers (`// 60`, `// 6`, `// 2`). `LungSpec.WorkProfile` reads the same profile with NO default: a missing required key is a typed
refusal. This suite runs the REAL `jq` (the same program the claim uses, with the default replaced by `empty`, so that "jq found nothing" is visible) beside `fuseOf` and `profileOf` on a fixed corpus of
fixed profiles (a class with and without `fuse_usd`, a host with and without `orchestrate_fuse_usd`, each required key missing in turn, null keys, optional keys present and absent, `agent_env`
entries), and requires the same answer: the same fuse text, the same first missing required key, the same members.

Two differences are intended and each has an explicit fixture: a fuse of the EMPTY string (jq prints it and the shell's `[ -n "$fuse_usd" ] || fuse_usd=2` made it 2; the spec refuses it) and a fuse written
as a JSON NUMBER with a trailing zero (`2.50`: jq 1.8 prints the literal, `Lean.Json` canonicalises it to `2.5`; a profile that wants exact text writes a string). Two mutants must be caught: a `fuseOf` that
falls back to 2 and one that prefers the host's fuse over the class's.

The five hosts (host-a, host-b, host-c, host-d, host-e) are fixtures this file writes, in the shape `docs/pool-hosts.md` documents for `~/.lung/host.json` (id, labels, model, the ceilings); the real
`~/.lung` files are not read. The suite reports, per host, which required keys that shape lacks. Test code: not part of what `lung-agent` executes. -/
open LeanJson.Compat LungSpec.WorkProfile

namespace Lung.WorkProfileCheck

/-- One fixture: a name, the profile text and the routed class (`none`: the item was not routed). -/
structure Case where
  /-- The name, for the report. -/
  name : String
  /-- The profile as JSON text. -/
  json : String
  /-- The class the router chose. -/
  cls : Option String
  /-- `true` when a documented difference from `jq` is expected (the two fixtures above). -/
  intendedDiff : Bool := false

/-- A complete profile body (every required key but the fuse) to build fixtures from. -/
def core : String := "\"model\":\"m-1\",\"calls_per_hour\":60,\"verify_rounds\":6"

/-- The corpus. -/
def corpus : List Case :=
  [{ name := "host-fuse", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":\"5\"}", cls := none },
   { name := "host-fuse-number", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":3}", cls := none },
   { name := "class-with-fuse", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":\"5\",\"classes\":{\"deep\":{\"fuse_usd\":\"7.5\"}}}", cls := some "deep" },
   { name := "class-without-fuse", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":\"5\",\"classes\":{\"deep\":{\"model\":\"d\"}}}", cls := some "deep" },
   { name := "class-fuse-no-host", json := "{" ++ core ++ ",\"classes\":{\"deep\":{\"fuse_usd\":\"0.75\"}}}", cls := some "deep" },
   { name := "class-without-fuse-no-host", json := "{" ++ core ++ ",\"classes\":{\"deep\":{\"model\":\"d\"}}}", cls := some "deep" },
   { name := "unknown-class", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":\"4\",\"classes\":{\"deep\":{\"fuse_usd\":\"7.5\"}}}", cls := some "other" },
   { name := "no-fuse-anywhere", json := "{" ++ core ++ "}", cls := none },
   { name := "null-fuse", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":null}", cls := none },
   { name := "no-model", json := "{\"calls_per_hour\":60,\"verify_rounds\":6,\"orchestrate_fuse_usd\":\"5\"}", cls := none },
   { name := "no-calls", json := "{\"model\":\"m\",\"verify_rounds\":6,\"orchestrate_fuse_usd\":\"5\"}", cls := none },
   { name := "no-rounds", json := "{\"model\":\"m\",\"calls_per_hour\":60,\"orchestrate_fuse_usd\":\"5\"}", cls := none },
   { name := "null-calls", json := "{\"model\":\"m\",\"calls_per_hour\":null,\"verify_rounds\":6,\"orchestrate_fuse_usd\":\"5\"}", cls := none },
   { name := "empty", json := "{}", cls := some "deep" },
   { name := "optionals", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":\"5\",\"window\":200000,\"usd_per_mtok_in\":0.27,\"usd_per_mtok_cached\":0.07,\"usd_per_mtok_out\":1.1,\"agent_env\":{\"LUNG_REASONING\":\"high\",\"LUNG_EXCERPT_BYTES\":\"4096\",\"NOT_A_KEY\":\"x\"}}", cls := none },
   { name := "prices-as-text", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":\"2.50\",\"usd_per_mtok_in\":\"0.27\",\"usd_per_mtok_out\":\"1.10\"}", cls := none },
   { name := "class-fuse-text-zero", json := "{" ++ core ++ ",\"classes\":{\"deep\":{\"fuse_usd\":\"2.50\"}}}", cls := some "deep" },
   { name := "empty-fuse", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":\"\"}", cls := none, intendedDiff := true },
   { name := "number-trailing-zero", json := "{" ++ core ++ ",\"orchestrate_fuse_usd\":2.50}", cls := none, intendedDiff := true }]

/-- The five hosts, in the shape `docs/pool-hosts.md` documents for `~/.lung/host.json`: id, labels, model and the ceilings; no `calls_per_hour`, `verify_rounds` or fuse. -/
def hosts : List Case :=
  ["host-a", "host-b", "host-c", "host-d", "host-e"].map fun h =>
    { name := "host-" ++ h, cls := some "deep",
      json := "{\"id\":\"" ++ h ++ "\",\"labels\":[\"lean\"],\"model\":\"~deepseek/deepseek-v4-flash-latest\",\"pressureCeil\":250,\"memCeil\":750,\"diskFloorGB\":20,\"memFloorGB\":8}" }

/-- Run `jq -nr --argjson p <profile> --arg c <class> <program>`; the program starts from `$p`. -/
def jq (c : Case) (prog : String) : IO String := do
  let o ← IO.Process.output { cmd := "jq", args := #["-nr", "--argjson", "p", c.json, "--arg", "c", c.cls.getD "", prog] }
  if o.exitCode != 0 then throw (IO.userError s!"jq failed on {c.name}: {o.stderr}")
  pure o.stdout

/-- The claim's fuse read, with `// 2` replaced by `// empty` (so "nothing found" prints nothing). -/
def jqFuse (c : Case) : IO String :=
  jq c "$p | (.classes[$c].fuse_usd // .orchestrate_fuse_usd // empty)"

/-- The first of the four required keys that jq finds null or absent, else `ok`. -/
def jqFirstMissing (c : Case) : IO String :=
  jq c "$p | first((\"model\",\"calls_per_hour\",\"verify_rounds\",\"orchestrate_fuse_usd\") as $k | select(.[$k] == null) | $k) // \"ok\""

/-- The members jq reads from a complete profile, as lines: the claim's reads of the model, the numbers, the window, the prices and the `agent_env` entries (sorted by key). -/
def jqMembers (c : Case) : IO String :=
  jq c "$p | \"model=\\(.model)\", \"calls=\\(.calls_per_hour)\", \"rounds=\\(.verify_rounds)\", \"window=\\(.window // \"\")\", \"in=\\(.usd_per_mtok_in // \"\")\", \"cached=\\(.usd_per_mtok_cached // \"\")\", \"out=\\(.usd_per_mtok_out // \"\")\", (((.agent_env // {}) | to_entries | sort_by(.key))[] | \"env:\\(.key)=\\(.value)\")"

/-- The same lines from the spec's profile. -/
def specMembers (p : LungSpec.WorkEnv.Profile) : String :=
  let sorted := p.agentEnv.toArray.qsort (fun a b => a.1 < b.1) |>.toList
  String.intercalate "\n" ([s!"model={p.model}", s!"calls={p.callsPerHour}", s!"rounds={p.verifyRounds}", s!"window={(p.window.map toString).getD ""}",
    s!"in={p.priceIn.getD ""}", s!"cached={p.priceCached.getD ""}", s!"out={p.priceOut.getD ""}"] ++ sorted.map (fun kv => s!"env:{kv.1}={kv.2}")) ++ "\n"

/-- The JSON of a case, parsed (a fixture that does not parse is a suite error). -/
def parsed (c : Case) : IO Json :=
  match Json.parse c.json with
  | .ok j => pure j
  | .error e => throw (IO.userError s!"{c.name}: {e}")

/-- The disagreements between a fuse reader and the real jq read, on a case: jq printing nothing must be a refusal, else the same text. -/
def fuseDiff (f : Json → Option String → Except Refusal String) (c : Case) : IO (List String) := do
  let j ← parsed c
  let want := (← jqFuse c).trimAscii.toString
  let got := f j c.cls
  match got with
  | .ok s => pure (if s == want && !want.isEmpty then [] else [s!"{c.name}: fuse jq {repr want}, spec {repr s}"])
  | .error r => pure (if want.isEmpty then [] else [s!"{c.name}: fuse jq {repr want}, spec refuses {repr r}"])

/-- The disagreements of `profileOf` with jq: the same first missing required key, else the same members. -/
def profileDiff (c : Case) : IO (List String) := do
  let j ← parsed c
  let first := (← jqFirstMissing c).trimAscii.toString
  match profileOf j with
  | .error (.missing k) => pure (if k == first then [] else [s!"{c.name}: jq first missing {first}, spec {k}"])
  | .error r => pure [s!"{c.name}: spec refuses {repr r}"]
  | .ok p =>
    if first != "ok" then pure [s!"{c.name}: jq finds {first} missing, spec read a profile"]
    else
      let want ← jqMembers c
      let got := specMembers p
      pure (if got == want then [] else [s!"{c.name}: members jq {repr want}, spec {repr got}"])

/-- The fuse falling back to 2 where neither names one: the first mutant (the shell's `// 2`). -/
def mutantDefault2 (j : Json) (cls : Option String) : Except Refusal String :=
  match fuseOf j cls with
  | .error (.missing _) => .ok "2"
  | r => r

/-- The host's fuse ahead of the class's: the second mutant. -/
def mutantHostFirst (j : Json) (cls : Option String) : Except Refusal String :=
  match fieldOf j "orchestrate_fuse_usd" with
  | some v => textOf "orchestrate_fuse_usd" v
  | none => fuseOf j cls

/-- The intended differences, stated: the empty fuse is refused by the spec and printed (empty) by jq; the trailing-zero number differs only in text. -/
def intendedDifferences : IO (List String) := do
  let mut bad := []
  for c in corpus.filter (·.intendedDiff) do
    let j ← parsed c
    let want := (← jqFuse c).trimAscii.toString
    match c.name, fuseOf j c.cls with
    | "empty-fuse", .error (.empty _) => if !want.isEmpty then bad := bad ++ [s!"{c.name}: jq should print the empty text"]
    | "number-trailing-zero", .ok "2.5" => if want != "2.50" then bad := bad ++ [s!"{c.name}: jq printed {repr want}, expected 2.50"]
    | n, r => bad := bad ++ [s!"{n}: unexpected {repr r}"]
  pure bad

/-- Per host fixture: the required keys the documented shape lacks, by jq's reading. -/
def hostMissing (c : Case) : IO (List String) := do
  let out ← jq c "$p | [(\"model\",\"calls_per_hour\",\"verify_rounds\",\"orchestrate_fuse_usd\") as $k | select(.[$k] == null) | $k] | join(\",\")"
  pure ((out.trimAscii.toString.splitOn ",").filter (· != ""))

def selfTest : IO UInt32 := do
  let mut bad := 0
  let exact := corpus.filter (!·.intendedDiff)
  if exact.length < 12 then IO.eprintln s!"[work-profile] {exact.length} exact cases: fewer than 12"; bad := bad + 1
  for c in exact do
    for d in (← fuseDiff fuseOf c) do IO.eprintln s!"[work-profile] {d}"; bad := bad + 1
    for d in (← profileDiff c) do IO.eprintln s!"[work-profile] {d}"; bad := bad + 1
  for d in (← intendedDifferences) do IO.eprintln s!"[work-profile] {d}"; bad := bad + 1
  -- the five hosts: the spec and jq agree, and the shape lacks the required numbers
  let mut lacking : List String := []
  for c in hosts do
    for d in (← profileDiff c) do IO.eprintln s!"[work-profile] {d}"; bad := bad + 1
    for k in (← hostMissing c) do if !lacking.contains k then lacking := lacking ++ [k]
  IO.println s!"[work-profile] the five hosts' documented profile shape (docs/pool-hosts.md) lacks required keys: {lacking}"
  -- the suite can fail: the two mutants must be caught
  let mut caught2 := false
  let mut caughtHost := false
  for c in exact do
    if !(← fuseDiff mutantDefault2 c).isEmpty then caught2 := true
    if !(← fuseDiff mutantHostFirst c).isEmpty then caughtHost := true
  if !caught2 then IO.eprintln "[work-profile] a fuse that falls back to 2 passes (the suite cannot fail)"; bad := bad + 1
  if !caughtHost then IO.eprintln "[work-profile] a fuse that prefers the host's over the class's passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.WorkProfileCheck
