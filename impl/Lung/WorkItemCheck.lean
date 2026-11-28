import LeanJson.Compat
import LungSpec.WorkItem
/-! # WorkItem: the spec's decoding against the real `jq` expressions of `pool/claim`

`pool/claim` reads the item it claimed (`$item`, the queue's body) with `jq -r .intent`, `jq -r .done_when`, `jq -r '.files // "discover"'`, `jq -r .project`, `jq -r '.mock // "ok"'` (the prompt, the
repository, the pilot's mode) and, for the router, `jq -c '{intent: (.intent // ""), route_class: (.route_class // null), route_reasoning: (.route_reasoning // null)}'`. This suite runs those exact
expressions, with the claim's flags, on a fixed corpus of items (the shapes `pool/enqueue add` writes, and the ones it could be made to write), and compares them with `LungSpec.WorkItem.decode`:
the intent, done_when and project as the strings jq prints; `files` as `files.getD "discover"`; `mock` as `mock.getD "ok"`; and the router's object as `jq -S -c` of the three members.

INTENDED differences, each with its own fixture (`intended`): where jq prints the string `null` for a missing or null `intent`, `done_when` or `project`, or the JSON text of a wrong-typed value
(`5`, `true`), `decode` refuses with a typed `Refusal`; a project with a slash, which jq prints as the path, is `badProject`. For each the suite checks the Refusal AND what jq prints, so a
change in either side is seen. A non-object item is `notObject` (jq's `.intent` fails on an array).

Two mutants must be caught (the suite fails when they are not): a decoder that accepts a missing intent (as the empty string), and one that keeps `files: false` as `some "false"`. Test code: not part
of what `lung-agent` executes. -/
namespace Lung.WorkItemCheck
open LungSpec.WorkItem LeanJson.Compat

/-- One fixture: the item's JSON text; `none` when decode must agree with jq everywhere, or the refusal decode must give and what each jq expression prints instead (the intended difference). -/
structure Case where
  /-- The name, for the report. -/
  name : String
  /-- The item, as the queue's body text. -/
  text : String
  /-- The intended difference: the refusal, and the claim's `jq` expressions with what they print. -/
  intended : Option (Refusal × List (String × String)) := none

/-- Run `jq` with arguments and a standard input; the standard output, or an error. -/
def runJq (args : Array String) (input : String) : IO String := do
  let child ← IO.Process.spawn { cmd := "jq", args := args, stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr input
  stdin.flush
  let out ← child.stdout.readToEnd
  let err ← child.stderr.readToEnd
  let rc ← child.wait
  if rc != 0 then throw (IO.userError s!"jq {args} failed ({rc}): {err}")
  pure out

/-- The shell's `$(...)`: every trailing newline removed. -/
def dollarParen (s : String) : String := s.dropEndWhile (· == '\n') |>.toString

/-- The claim's reads: `jq -r EXPR` of the item. -/
def jqR (expr text : String) : IO String := do pure (dollarParen (← runJq #["-r", expr] text))

/-- The claim's router read, as sorted compact JSON. -/
def routerExpr : String := "{intent: (.intent // \"\"), route_class: (.route_class // null), route_reasoning: (.route_reasoning // null)}"

/-- The decoder under test. -/
abbrev Decoder := Json → Except Refusal Item

/-- The cases on which a decoder differs from jq (and the intended differences). -/
def check (dec : Decoder) (c : Case) : IO (List String) := do
  let j ← match Json.parse c.text with
    | .ok j => pure j
    | .error e => throw (IO.userError s!"{c.name}: fixture is not JSON: {e}")
  match c.intended, dec j with
  | none, .error e => pure [s!"{c.name}: refused ({repr e}) but jq reads it"]
  | none, .ok i =>
    let mut out := []
    let pairs : List (String × String) :=
      [(".intent", i.intent), (".done_when", i.doneWhen), (".files // \"discover\"", i.files.getD "discover"), (".project", i.project), (".mock // \"ok\"", i.mock.getD "ok")]
    for (e, want) in pairs do
      let got ← jqR e c.text
      if got != want then out := out ++ [s!"{c.name}: jq {e} = {repr got}, spec {repr want}"]
    let jr := dollarParen (← runJq #["-S", "-c", routerExpr] c.text)
    let sr := dollarParen (← runJq #["-S", "-c", "."] (Json.mkObj [("intent", Json.str i.intent), ("route_class", optJson i.routeClass), ("route_reasoning", optJson i.routeReasoning)]).compress)
    if jr != sr then out := out ++ [s!"{c.name}: router jq {jr}, spec {sr}"]
    pure out
  | some (want, jqs), r =>
    let mut out := []
    match r with
    | .error e => if e != want then out := out ++ [s!"{c.name}: refused {repr e}, expected {repr want}"]
    | .ok _ => out := out ++ [s!"{c.name}: accepted, expected the refusal {repr want}"]
    for (e, shown) in jqs do
      let got ← jqR e c.text
      if got != shown then out := out ++ [s!"{c.name}: jq {e} prints {repr got}, the fixture says {repr shown}"]
    pure out

/-- The items `pool/enqueue add` writes: sorted compact JSON, `files` always present. -/
def full (extra : String := "") : String :=
  "{" ++ extra ++ "\"class\":\"impl\",\"deps\":[],\"done_when\":\"it builds\",\"files\":\"discover\",\"intent\":\"do the thing WORK DISCIPLINE: read\",\"keys\":[],\"needs\":[\"lean\"],\"priority\":3,\"project\":\"lung\",\"retries\":1}"

/-- The corpus. -/
def cases : List Case :=
  [{ name := "enqueue-default", text := full },
   { name := "files-named", text := "{\"done_when\":\"d\",\"files\":\"a.lean,b/c.lean\",\"intent\":\"i\",\"project\":\"lung\"}" },
   { name := "files-absent", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"lung\"}" },
   { name := "files-null", text := "{\"done_when\":\"d\",\"files\":null,\"intent\":\"i\",\"project\":\"lung\"}" },
   { name := "files-false", text := "{\"done_when\":\"d\",\"files\":false,\"intent\":\"i\",\"project\":\"lung\"}" },
   { name := "files-empty-string", text := "{\"done_when\":\"d\",\"files\":\"\",\"intent\":\"i\",\"project\":\"lung\"}" },
   { name := "mock-slow", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"mock\":\"slow:3\",\"project\":\"lung\"}" },
   { name := "mock-false", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"mock\":false,\"project\":\"lung\"}" },
   { name := "mock-null", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"mock\":null,\"project\":\"lung\"}" },
   { name := "route-both", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"lung\",\"route_class\":\"frontier\",\"route_reasoning\":\"high\"}" },
   { name := "route-null-false", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"lung\",\"route_class\":null,\"route_reasoning\":false}" },
   { name := "route-class-only", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"lung\",\"route_class\":\"fast\"}" },
   { name := "unknown-keys", text := "{\"zzz\":{\"a\":[1,2]},\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"lung\",\"priority\":9,\"deps\":[\"x\"],\"class\":\"scout\",\"id\":\"item-7\"}" },
   { name := "intent-newlines-quotes", text := "{\"done_when\":\"line\\none\",\"intent\":\"say \\\"hi\\\"\\n\\ttab \\\\ back\",\"project\":\"lung\"}" },
   { name := "intent-unicode", text := "{\"done_when\":\"✓ 日本語\",\"intent\":\"héllo 😀 \\u00e9\",\"project\":\"lung\"}" },
   { name := "intent-empty", text := "{\"done_when\":\"d\",\"intent\":\"\",\"project\":\"lung\"}" },
   { name := "project-dotted", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"vbm-land.v2_x\"}" },
   { name := "project-digit-first", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"9lives\"}" },
   -- INTENDED differences: jq prints `null` or the JSON text, decode refuses
   { name := "INTENDED intent-missing", text := "{\"done_when\":\"d\",\"project\":\"lung\"}",
     intended := some (.missing "intent", [(".intent", "null")]) },
   { name := "INTENDED intent-null", text := "{\"done_when\":\"d\",\"intent\":null,\"project\":\"lung\"}",
     intended := some (.missing "intent", [(".intent", "null")]) },
   { name := "INTENDED done_when-missing", text := "{\"intent\":\"i\",\"project\":\"lung\"}",
     intended := some (.missing "done_when", [(".done_when", "null")]) },
   { name := "INTENDED project-missing", text := "{\"done_when\":\"d\",\"intent\":\"i\"}",
     intended := some (.missing "project", [(".project", "null")]) },
   { name := "INTENDED intent-number", text := "{\"done_when\":\"d\",\"intent\":5,\"project\":\"lung\"}",
     intended := some (.wrongType "intent", [(".intent", "5")]) },
   { name := "INTENDED files-true", text := "{\"done_when\":\"d\",\"files\":true,\"intent\":\"i\",\"project\":\"lung\"}",
     intended := some (.wrongType "files", [(".files // \"discover\"", "true")]) },
   { name := "INTENDED project-slash", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"a/b\"}",
     intended := some (.badProject "a/b", [(".project", "a/b")]) },
   { name := "INTENDED project-dotdot", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"a..b\"}",
     intended := some (.badProject "a..b", [(".project", "a..b")]) },
   { name := "INTENDED project-empty", text := "{\"done_when\":\"d\",\"intent\":\"i\",\"project\":\"\"}",
     intended := some (.badProject "", [(".project", "")]) }]

/-- The mutant that accepts a missing intent (as the empty string, a default no jq expression has). -/
def mutantMissingIntent (j : Json) : Except Refusal Item :=
  match j with
  | Json.obj _ => decodeFields (fun k => if k == "intent" then (raw j k).orElse (fun _ => some (Json.str "")) else raw j k)
  | _ => .error .notObject

/-- The mutant that keeps `files: false` as `some "false"`. -/
def mutantFilesFalse (j : Json) : Except Refusal Item :=
  match j with
  | Json.obj _ => decodeFields (fun k => if k == "files" && raw j k == some (Json.bool false) then some (Json.str "false") else raw j k)
  | _ => .error .notObject

def selfTest : IO UInt32 := do
  let mut bad := 0
  if cases.length < 15 then IO.eprintln s!"[work-item] {cases.length} cases: fewer than 15"; bad := bad + 1
  for c in cases do
    for d in (← check decode c) do IO.eprintln s!"[work-item] {d}"; bad := bad + 1
  -- a non-object item: jq's `.intent` fails on an array, decode gives `notObject`
  if (match decode (Json.arr #[]) with | .error .notObject => false | _ => true) then
    IO.eprintln "[work-item] an array item is not refused as notObject"; bad := bad + 1
  let arrFails ← (try let _ ← runJq #["-r", ".intent"] "[]"; pure false catch _ => pure true)
  if !arrFails then IO.eprintln "[work-item] jq reads .intent of an array"; bad := bad + 1
  -- the suite can fail: the two mutants must be caught
  let mut caughtIntent := false
  let mut caughtFiles := false
  for c in cases do
    if !(← check mutantMissingIntent c).isEmpty then caughtIntent := true
    if !(← check mutantFilesFalse c).isEmpty then caughtFiles := true
  if !caughtIntent then IO.eprintln "[work-item] a decoder that accepts a missing intent passes (the suite cannot fail)"; bad := bad + 1
  if !caughtFiles then IO.eprintln "[work-item] a decoder that keeps files:false as some passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.WorkItemCheck
