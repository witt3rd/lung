import LungSpec.WorkPrompt
import Lean.Data.Json
/-! # The worker's prompt and the dollar amount, against the real bash and jq of `pool/claim`

`LungSpec.WorkPrompt.prompt` is compared byte for byte with the assembly of `pool/claim` (the variable `prompt=` after "PREBUILD (S1 finding)"), run as a process: a JSON item is built, and
`prompt="$(jq -r '.intent' <<<"$item")` ... `$(jq -r '.done_when' <<<"$item")` ... `$(jq -r '.files // "discover"' <<<"$item")` ...` is evaluated by bash exactly as there (the command substitutions strip
the trailing newlines), on 30 FIXED cases: intents with 0, 1 and 3 trailing newlines, with trailing spaces (kept), with unicode and quotes, a done-when with trailing newlines, and files null, absent, false, "", "a,b" and a list with a trailing newline.

`LungSpec.WorkPrompt.picoOfUsd` is compared with `jq -nr --argjson u X '$u * 1000000000000 | floor'` for values EXACT in floating point ("0", "1", "2", "0.5", "0.25", "10", "123", "123.0078125", ...): byte equal.
It is NOT equal where jq's float is a picodollar low: the expected-difference fixture is "4.35" (jq 1.8.2: 4349999999999; spec: 4350000000000, exact), and "1.005" (jq 1004999999999). The suite checks that jq still
shows the difference (if a future jq were exact the fixture would say so and fail, to be dropped) and that the spec is exact.

The suite shows it can fail: a prompt that keeps trailing newlines and a `picoOfUsd` that truncates the fraction at 6 digits must each be caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.WorkPromptCheck
open LungSpec.WorkPrompt

/-- The claim script's assembly, verbatim: three `$(jq -r ...)` substitutions and the literal layout, then `printf '%s'`. -/
def bashScript : String :=
  "item=$1\n" ++
  "prompt=\"$(jq -r '.intent' <<<\"$item\")\n\nDone when: $(jq -r '.done_when' <<<\"$item\")\nFiles: $(jq -r '.files // \"discover\"' <<<\"$item\")\n\n" ++ trailer ++ "\"\n" ++
  "printf '%s' \"$prompt\"\n"

/-- How the item's files field is written: null, absent, false, or a string. -/
inductive Files where
  | null | absent | no | text (s : String)

def Files.spec : Files → Option String
  | .null => none
  | .absent => none
  | .no => none
  | .text s => some s

def itemJson (intent doneWhen : String) (f : Files) : String :=
  let base := [("intent", Lean.Json.str intent), ("done_when", Lean.Json.str doneWhen)]
  let fs := match f with
    | .null => [("files", Lean.Json.null)]
    | .absent => []
    | .no => [("files", Lean.Json.bool false)]
    | .text s => [("files", Lean.Json.str s)]
  (Lean.Json.mkObj (base ++ fs)).compress

def run (cmd : String) (args : Array String) : IO String := do
  let o ← IO.Process.output { cmd := cmd, args := args }
  if o.exitCode != 0 then throw (IO.userError s!"{cmd} failed: {o.stderr}")
  pure o.stdout

def bashPrompt (intent doneWhen : String) (f : Files) : IO String :=
  run "bash" #["-c", bashScript, "bash", itemJson intent doneWhen f]

/-- The fixed cases: (intent, done-when, files). -/
def cases : List (String × String × Files) :=
  [ ("fix the bug", "tests pass", .null)
  , ("fix the bug\n", "tests pass", .null)
  , ("fix the bug\n\n\n", "tests pass", .null)
  , ("fix the bug  ", "tests pass", .absent)
  , ("fix the bug \n", "tests pass", .absent)
  , ("fix the bug\n \n", "tests pass", .absent)
  , ("", "tests pass", .no)
  , ("\n\n", "tests pass", .no)
  , ("line one\nline two\n", "done", .text "")
  , ("line one\n\nline three\n\n\n", "done", .text "a,b")
  , ("grüße 日本語 🚀\n", "fertig ✓", .text "spec/Ü.lean")
  , ("say \"hi\" and 'bye' \\ back\n", "quote \"x\"\n", .text "a b,c")
  , ("tab\tinside\t\n", "x", .null)
  , ("intent", "done when\n", .null)
  , ("intent", "done when\n\n\n", .absent)
  , ("intent", "done when \n", .no)
  , ("intent", "", .text "a,b")
  , ("intent", "\n", .text "")
  , ("intent", "d", .text "a,b\n")
  , ("intent", "d", .text "a,b\n\n\n")
  , ("intent", "d", .text "a,b \n")
  , ("intent", "d", .text "\n")
  , ("intent", "d", .text "x\ny")
  , ("i\n", "d\n", .text "f\n")
  , ("i\n\n\n", "d\n\n\n", .text "f\n\n\n")
  , ("i  \n  ", "  d  ", .text "  f  ")
  , ("a\n\nb", "c\n\nd", .absent)
  , ("$HOME `date` $(echo hi)\n", "\\n literal", .text "$x")
  , ("héllo\n", "wörld\n", .no)
  , ("x\r\n", "y\r\n", .text "z\r\n") ]

/-- The cases where a prompt function disagrees with bash. -/
def promptDisagreements (cand : String → String → Option String → String) : IO (List String) := do
  let mut bad : List String := []
  for (i, d, f) in cases do
    let want ← bashPrompt i d f
    let got := cand i d f.spec
    if got != want then bad := bad ++ [s!"intent {repr i} done {repr d}: bash says {repr want}, lung says {repr got}"]
  pure bad

/-- The mutant that keeps trailing newlines. -/
def promptKeep (intent doneWhen : String) (files : Option String) : String :=
  intent ++ "\n\nDone when: " ++ doneWhen ++ "\nFiles: " ++ files.getD "discover" ++ "\n\n" ++ trailer

def jqPico (usd : String) : IO String := do
  pure (← run "jq" #["-nr", "--argjson", "u", usd, "$u * 1000000000000 | floor"]).trimAscii.toString

def showPico (o : Option Nat) : String := match o with | some n => toString n | none => "none"

/-- Values exact in floating point (dyadic fractions and integers): jq and the spec agree byte for byte. -/
def exactValues : List String := ["0", "1", "2", "0.5", "0.25", "10", "123", "0.125", "0.0078125", "123.0078125", "0.000244140625", "1000"]

/-- Decimals where jq's float is one picodollar low: the documented, intended difference (jq's value, the spec's exact value). -/
def lowValues : List (String × String × String) := [("4.35", "4349999999999", "4350000000000"), ("1.005", "1004999999999", "1005000000000")]

def picoDisagreements (cand : String → Option Nat) : IO (List String) := do
  let mut bad : List String := []
  for u in exactValues do
    let want ← jqPico u
    let got := showPico (cand u)
    if got != want then bad := bad ++ [s!"{u}: jq says {want}, lung says {got}"]
  pure bad

/-- The mutant that truncates the fractional part at 6 digits. -/
def picoTrunc6 (usd : String) : Option Nat :=
  match usd.splitOn "." with
  | [a, b] => picoOfUsd (a ++ "." ++ String.ofList (b.toList.take 6))
  | _ => picoOfUsd usd

/-- Expected values of the exact parser, including the refusals. -/
def fixtures : List (String × Option Nat) :=
  [("2", some 2000000000000), ("0.5", some 500000000000), ("0.35", some 350000000000), ("4.35", some 4350000000000), ("0.000000000001", some 1),
   ("", none), ("abc", none), ("1.2.3", none), ("1.", none), (".5", none), ("-1", none), ("1e3", none), (" 1", none), ("0.0000000000001", none), ("1.0000000000000", none)]

def selfTest : IO UInt32 := do
  let mut bad := 0
  if cases.length < 24 then IO.eprintln s!"[work-prompt] fewer than 24 cases ({cases.length})"; bad := bad + 1
  let ds ← promptDisagreements prompt
  unless ds.isEmpty do
    for d in ds.take 10 do IO.eprintln s!"[work-prompt] {d}"
    bad := bad + 1
  let ps ← picoDisagreements picoOfUsd
  unless ps.isEmpty do
    for d in ps.take 10 do IO.eprintln s!"[work-prompt] {d}"
    bad := bad + 1
  for (u, want) in fixtures do
    if picoOfUsd u != want then IO.eprintln s!"[work-prompt] picoOfUsd {repr u}: want {showPico want}, got {showPico (picoOfUsd u)}"; bad := bad + 1
  -- the documented difference: jq's float is a picodollar low, the spec is exact
  for (u, jqSays, specSays) in lowValues do
    let j ← jqPico u
    if j != jqSays then IO.eprintln s!"[work-prompt] jq now says {j} for {u} (was {jqSays}): the expected-difference fixture is stale"; bad := bad + 1
    if showPico (picoOfUsd u) != specSays then IO.eprintln s!"[work-prompt] picoOfUsd {u} is not {specSays}"; bad := bad + 1
  -- the suite can fail
  if (← promptDisagreements promptKeep).isEmpty then IO.eprintln "[work-prompt] a prompt that keeps trailing newlines passes (the suite cannot fail)"; bad := bad + 1
  if (← picoDisagreements picoTrunc6).isEmpty then IO.eprintln "[work-prompt] a picoOfUsd that truncates at 6 digits passes (the suite cannot fail)"; bad := bad + 1
  IO.println s!"[work-prompt] {cases.length} prompt cases, {exactValues.length} exact amounts, {lowValues.length} expected differences"
  pure (if bad == 0 then 0 else 1)

end Lung.WorkPromptCheck
