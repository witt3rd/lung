import LungSpec.WorkOutcome
/-! # WorkOutcome: the spec against the real shell `case` and the real jq program of `pool/claim`

`pool/claim` decides an item's terminal outcome in two places. This suite copies both, as one bash function (`bashScript`), and runs it with the real `bash` and the real `jq` on a fixed corpus,
then compares the pair `(o, k)` and the `close.json` object with `LungSpec.WorkOutcome.outcomeOf` and `closeJson`:

* the first table is the block after the comment "the item's terminal outcome, from TYPED DATA only": `case $(jq -r '.outcome // empty' <<<"$jout")` with its `done|done_with_assumptions`,
  `blocked`, `needs_clarification` and default arms, the inner `case $trc`, and the three lines after it (`[ "$o" != done ] || [ -n "$sha" ] || ...`, `[ "$o" = done ] && [ "$trc" = 0 ] && k=verified`,
  `[ "$o" = done ] && [ "${LUNG_LAND:-}" = mock ] && o=landed`);
* the second is the `jq -nc --arg o "$o" --arg k "$k" --argjson spec '[...]'` program that writes `close.json` (the `if ($o == "landed" or $o == "done") ... end`), compared as `jq -S -c` on both sides.

The corpus is the product of nine run ends (done, done_with_assumptions, blocked with a kind of the spec, with another kind, with none and with a null one, needs_clarification, an unknown
tag, a non-string tag, no document) with six task exits (0, 2, 3, 124, 137, 9), plus fixed cases for the sha (empty), `LUNG_LAND` (mock, off) and exits 1, and a corpus of `(o, k)` pairs for the
close mapping alone. Two mutants must be caught (the suite fails when they are not): the exit table with 2 and 3 swapped, and a `closeJson` that keeps a kind the spec does not know.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.WorkOutcomeCheck
open LungSpec.WorkOutcome Lean

/-- One case: the run's end document as `lung-agent outcome` printed it (empty: it printed nothing), the exit of `scripts/task`, the commit sha and `LUNG_LAND`. -/
structure Case where
  /-- The document (`jout`). -/
  jout : String
  /-- The exit of `scripts/task` (`trc`). -/
  trc : Nat
  /-- The commit sha (`sha`; empty: no commit). -/
  sha : String
  /-- `LUNG_LAND` (empty: unset). -/
  land : String

/-- The claim's two tables as one bash script reading `JOUT`, `TRC`, `SHA`, `LAND`: prints `o`, `k`, then the `close.json` object (`jq -S -c`). The text of both tables is copied from `pool/claim`. -/
def bashScript : String := "jout=$JOUT; trc=$TRC; sha=$SHA; LUNG_LAND=$LAND
k=
case $(jq -r '.outcome // empty' <<<\"$jout\" 2>/dev/null) in
  done|done_with_assumptions)
    case $trc in
      0) o=done; k=verified;;
      1) o=blocked; k=finishCheckFailed;;
      2) o=blocked; k=noChange;;
      3) o=needsClarification; k=finishUnjudged;;
      124|137) o=blocked; k=timeout;;
      *) o=blocked; k=taskFailed;;
    esac;;
  blocked) o=blocked; k=$(jq -r '.kind // empty' <<<\"$jout\");;
  needs_clarification) o=needsClarification; k=agentAsked;;
  *) o=blocked; k=noOutcome;;
esac
[ \"$o\" != done ] || [ -n \"$sha\" ] || { o=blocked; k=noChange; }
[ \"$o\" = done ] && [ \"$trc\" = 0 ] && k=verified
[ \"$o\" = done ] && [ \"${LUNG_LAND:-}\" = mock ] && o=landed
printf '%s\\n%s\\n' \"$o\" \"$k\"
jq -nc --arg o \"$o\" --arg k \"$k\" --argjson spec '[\"readOnlyPath\",\"protectedPath\",\"badPath\",\"redBase\",\"missingInput\",\"noAccess\",\"contradiction\",\"budget\",\"runFailed\",\"noFinish\",\"providerStall\"]' \\
    'if ($o == \"landed\" or $o == \"done\") then {outcome:\"done\"}
     elif $o == \"needsClarification\" then {outcome:\"needs_clarification\", question:($k // \"the item needs a decision\"), default:\"hold the item and ask\"}
     elif ($spec | index($k)) then {outcome:\"blocked\", kind:$k, reason:(\"the pool ended the item: \" + $k)}
     else {outcome:\"blocked\", kind:\"runFailed\", reason:(\"the pool ended the item: \" + $o + \" (\" + $k + \")\")} end' | jq -S -c .
"

/-- The close mapping alone, on a given `(o, k)`: only the second table. -/
def closeScript : String := "jq -nc --arg o \"$O\" --arg k \"$K\" --argjson spec '[\"readOnlyPath\",\"protectedPath\",\"badPath\",\"redBase\",\"missingInput\",\"noAccess\",\"contradiction\",\"budget\",\"runFailed\",\"noFinish\",\"providerStall\"]' \\
    'if ($o == \"landed\" or $o == \"done\") then {outcome:\"done\"}
     elif $o == \"needsClarification\" then {outcome:\"needs_clarification\", question:($k // \"the item needs a decision\"), default:\"hold the item and ask\"}
     elif ($spec | index($k)) then {outcome:\"blocked\", kind:$k, reason:(\"the pool ended the item: \" + $k)}
     else {outcome:\"blocked\", kind:\"runFailed\", reason:(\"the pool ended the item: \" + $o + \" (\" + $k + \")\")} end' | jq -S -c .
"

/-- Run a bash script with the given environment: its standard output, split into lines. -/
def runBash (script : String) (env : Array (String × Option String)) : IO (List String) := do
  let o ← IO.Process.output { cmd := "bash", args := #["-c", script], env := env }
  if o.exitCode != 0 then throw (IO.userError s!"bash failed ({o.exitCode}): {o.stderr}")
  pure ((o.stdout.splitOn "\n").dropLast)

/-- Normalise a JSON text to `jq -S -c`. -/
def normalise (text : String) : IO String := do
  let child ← IO.Process.spawn { cmd := "jq", args := #["-S", "-c", "."], stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  stdin.putStr text
  stdin.flush
  let out ← child.stdout.readToEnd
  let rc ← child.wait
  if rc != 0 then throw (IO.userError "jq could not read the spec's JSON")
  pure (out.dropEndWhile (· == '\n')).toString

/-- The run's end from a document, as the claim's jq reads it: unreadable or empty is no end. -/
def endOfText (jout : String) : Option RunEnd :=
  match Json.parse jout with
  | .ok j => endOf j
  | .error _ => none

/-- The exit table with 2 and 3 swapped: the first mutant. -/
def swapped : Nat → String × String
  | 2 => doneTable 3
  | 3 => doneTable 2
  | n => doneTable n

/-- A close mapping that keeps every kind, known or not: the second mutant. -/
def keepsUnknown (o k : String) : Json := closeWith (fun _ => true) o k

/-- The spec's answer for a case, through a done table: the lines the bash script prints. -/
def specLines (tbl : Nat → String × String) (c : Case) : IO (List String) := do
  let p := outcomeWith tbl (endOfText c.jout) c.trc (some c.sha) c.land
  pure [p.1, p.2, ← normalise (closeJson p.1 p.2).compress]

/-- The real script's answer for a case. -/
def realLines (c : Case) : IO (List String) :=
  runBash bashScript #[("JOUT", some c.jout), ("TRC", some (toString c.trc)), ("SHA", some c.sha), ("LAND", some c.land)]

/-- The run ends of the corpus: the documents `lung-agent outcome` can print and the ones it cannot. -/
def ends : List String :=
  ["{\"outcome\":\"done\"}", "{\"outcome\":\"done_with_assumptions\"}", "{\"outcome\":\"blocked\",\"kind\":\"redBase\"}", "{\"outcome\":\"blocked\",\"kind\":\"timeout\"}",
   "{\"outcome\":\"blocked\"}", "{\"outcome\":\"blocked\",\"kind\":null}", "{\"outcome\":\"needs_clarification\",\"question\":\"which?\"}", "{\"outcome\":\"frobnicate\"}",
   "{\"outcome\":7}", "", "not json", "[]"]

/-- The corpus: every run end with every exit in the table's arms, then fixed cases for the sha, `LUNG_LAND` and exit 1. -/
def cases : List Case :=
  (ends.flatMap fun j => [0, 2, 3, 124, 137, 9].map fun t => { jout := j, trc := t, sha := "abc1234", land := "" }) ++
  [{ jout := "{\"outcome\":\"done\"}", trc := 1, sha := "abc1234", land := "" },
   { jout := "{\"outcome\":\"done\"}", trc := 0, sha := "", land := "" },
   { jout := "{\"outcome\":\"done\"}", trc := 0, sha := "", land := "mock" },
   { jout := "{\"outcome\":\"done\"}", trc := 0, sha := "abc1234", land := "mock" },
   { jout := "{\"outcome\":\"done_with_assumptions\"}", trc := 0, sha := "abc1234", land := "off" },
   { jout := "{\"outcome\":\"done\"}", trc := 2, sha := "abc1234", land := "mock" },
   { jout := "{\"outcome\":\"blocked\",\"kind\":\"budget\"}", trc := 0, sha := "abc1234", land := "mock" },
   { jout := "{\"outcome\":\"needs_clarification\"}", trc := 0, sha := "", land := "mock" },
   { jout := "{\"outcome\":\"done\"}", trc := 255, sha := "abc1234", land := "" },
   { jout := "{\"outcome\":\"done\"}", trc := 3, sha := "", land := "" }]

/-- `(o, k)` pairs for the close mapping alone: every first word, kinds in and out of the spec's list, the empty kind. -/
def pairs : List (String × String) :=
  [("landed", "verified"), ("done", "verified"), ("needsClarification", "finishUnjudged"), ("needsClarification", "agentAsked"), ("needsClarification", ""),
   ("blocked", "redBase"), ("blocked", "providerStall"), ("blocked", "runFailed"), ("blocked", "noFinish"), ("blocked", "timeout"), ("blocked", "noOutcome"),
   ("blocked", "taskFailed"), ("blocked", ""), ("blocked", "land Refused \"x\""), ("blocked", "noChange")]

/-- The disagreements of a done table with the real script on the corpus. -/
def checkTable (tbl : Nat → String × String) : IO (List String) := do
  let mut out := []
  for c in cases do
    let want ← realLines c
    let got ← specLines tbl c
    if want != got then out := out ++ [s!"{c.jout} trc={c.trc} sha={c.sha} land={c.land}: shell {want}, spec {got}"]
  pure out

/-- The disagreements of a close mapping with the real jq program on the pairs. -/
def checkClose (f : String → String → Json) : IO (List String) := do
  let mut out := []
  for (o, k) in pairs do
    let want ← runBash closeScript #[("O", some o), ("K", some k)]
    let got ← normalise (f o k).compress
    if want != [got] then out := out ++ [s!"close {o} {k}: jq {want}, spec {got}"]
  pure out

def selfTest : IO UInt32 := do
  let mut bad := 0
  if cases.length < 25 then IO.eprintln s!"[work-outcome] {cases.length} cases: fewer than 25"; bad := bad + 1
  for d in (← checkTable doneTable) do IO.eprintln s!"[work-outcome] {d}"; bad := bad + 1
  for d in (← checkClose closeJson) do IO.eprintln s!"[work-outcome] {d}"; bad := bad + 1
  -- the suite can fail: the two mutants must be caught
  if (← checkTable swapped).isEmpty then IO.eprintln "[work-outcome] an exit table with 2 and 3 swapped passes (the suite cannot fail)"; bad := bad + 1
  if (← checkClose keepsUnknown).isEmpty then IO.eprintln "[work-outcome] a close mapping that keeps an unknown kind passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.WorkOutcomeCheck
