import LeanJson.Compat
import LungSpec.WorkSpec
/-! # WorkSpec: the spec against the real `jq -n` program of `pool/claim`

`pool/claim` (the orchestrated block) builds the agent's environment object with the loop `ej=$(jq -c --arg k "$v" '.[$k] = null' <<<"$ej")` / `ej=$(jq -c --arg k .. --arg v .. '.[$k] = $v' <<<"$ej")`, the lander's argv
with `jq -nc --arg l "$lcmd" '["mise","exec","--"] + ($l | split(" "))'`, and the spec with `jq -n --argjson fuse .. --argjson dl .. --arg work .. --arg jf .. --arg scratch .. --arg tid .. --arg prompt ..
--argjson lander "$landj" --argjson env "$ej" --arg tooldir .. --arg wall .. --arg wrapper .. '{fuse:$fuse, ...}'`. This suite runs those three programs, with the flags and the program text copied from the claim, on a fixed corpus of
plans, and compares the result with `LungSpec.WorkSpec.spec` as sorted compact JSON: `jq -S -c` on the jq side, `Lean.Json.compress` on the Lean side (`Lean.Json.compress`, read back through `jq -S -c` because Lean spells a tab `\u0009` where jq writes `\t`: one JSON, two spellings). `Lean.Json.compress` of an object walks its tree map in key
order (`Std.TreeMap.Raw`, `compare` on strings, which for UTF-8 is codepoint order, the order `jq -S` uses), so it is already key-sorted: the suite verifies that on every case (`jq -c` of the Lean text equals `jq -S -c` of it), and a case with keys that sort differently from how they are written (`Z`, `a`, `B`, a non-ASCII key) is in the corpus.

Two mutants must be caught (the suite fails when they are not): a spec whose reviewers member is not empty, and one that keeps the FIRST value of a repeated environment key. Test code: not part of what `lung-agent` executes. -/
namespace Lung.WorkSpecCheck
open LungSpec.WorkSpec LeanJson.Compat

/-- A case's plan with the claim's own variables: the wrapper script, the tool directory and the wall are the three the claim puts in `agent.command`. -/
structure Case where
  /-- The name, for the report. -/
  name : String
  /-- The plan the spec reads. -/
  plan : Plan
  /-- The wrapper script text (`$wrapper`). -/
  wrapper : String
  /-- The tool directory (`$tooldir`, also the agent's cwd). -/
  tooldir : String
  /-- The wall (`$wall`). -/
  wall : String

/-- Run `jq` with arguments and a standard input; the standard output, or an error naming the case. -/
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

/-- The environment object, built by the claim's loop: one `jq -c` per pair, the object passed through standard input. -/
def realEnv (l : List (String × Option String)) : IO String := do
  let mut ej := "{}"
  for kv in l do
    match kv.2 with
    | none => ej := dollarParen (← runJq #["-c", "--arg", "k", kv.1, ".[$k] = null"] (ej ++ "\n"))
    | some v => ej := dollarParen (← runJq #["-c", "--arg", "k", kv.1, "--arg", "v", v, ".[$k] = $v"] (ej ++ "\n"))
  pure ej

/-- The real program: the lander argv, then the spec, then `jq -S -c` over it. -/
def realSpec (c : Case) : IO String := do
  let p := c.plan
  let landj := dollarParen (← runJq #["-nc", "--arg", "l", p.landCmd, "[\"mise\",\"exec\",\"--\"] + ($l | split(\" \"))"] "")
  let ej ← realEnv p.agentEnv
  let raw ← runJq #["-n", "--argjson", "fuse", toString p.fusePico, "--argjson", "dl", toString p.deadlineMs, "--arg", "work", p.workdir, "--arg", "jf", p.journal,
      "--arg", "scratch", p.scratch, "--arg", "tid", p.taskId, "--arg", "prompt", p.prompt, "--argjson", "lander", landj, "--argjson", "env", ej,
      "--arg", "tooldir", c.tooldir, "--arg", "wall", c.wall, "--arg", "wrapper", c.wrapper,
      "{fuse:$fuse, reviewers:[], deadlineMs:$dl, workdir:$work, journal:$jf, scratch:$scratch, taskId:$tid, prompt:$prompt, lander:$lander, agent:{command:[\"bash\",\"-c\",$wrapper,\"_\",$tooldir,$wall], cwd:$tooldir, session:true, env:$env}}"] ""
  pure (dollarParen (← runJq #["-S", "-c", "."] raw))

/-- One case: the plan's agent launch is the claim's `["bash","-c",wrapper,"_",tooldir,wall]` in `tooldir`. -/
def mk (name : String) (fuse dl : Nat) (landCmd prompt : String) (env : List (String × Option String)) : Case :=
  let wrapper := "cd \"$1\" && timeout --kill-after=20 \"$2\" mise exec -- scripts/task \"${@:3}\" 2>&1\nexit \"${PIPESTATUS[0]}\""
  { name, wrapper, tooldir := "/tools/lung", wall := "900",
    plan := { fusePico := fuse, deadlineMs := dl, workdir := "/w/tree", journal := "/s/j.jsonl", scratch := "/s/x", taskId := "item-1", prompt, landCmd,
              agentCommand := ["bash", "-c", wrapper, "_", "/tools/lung", "900"], agentCwd := "/tools/lung", agentEnv := env } }

/-- The corpus: empty and null-bearing environments, repeated keys, awkward prompts, lander commands with one word and with two spaces in a row, large numbers. -/
def cases : List Case :=
  [mk "plain" 5000000000000 1794000000000 ".land/land-direct" "do the thing" [],
   mk "big-fuse" 2000000000000 1794000000000 "scripts/land-direct" "p" [("A", some "1")],
   mk "zero-fuse" 0 0 "land" "p" [],
   mk "huge-fuse" 123456789012345678 1794000000000 "land" "p" [],
   mk "null-env" 1000000000000 1794000000000 ".land/land-direct" "p" [("TMPDIR", none), ("HOME", some "/h"), ("X", none)],
   mk "all-null" 1000000000000 1794000000000 "scripts/land-direct" "p" [("A", none), ("B", none)],
   mk "repeat-string" 1000000000000 1794000000000 "scripts/land-direct" "p" [("A", some "1"), ("B", some "b"), ("A", some "2")],
   mk "repeat-null-last" 1000000000000 1794000000000 "scripts/land-direct" "p" [("A", some "1"), ("A", none)],
   mk "repeat-null-first" 1000000000000 1794000000000 "scripts/land-direct" "p" [("A", none), ("A", some "9")],
   mk "repeat-thrice" 1000000000000 1794000000000 "scripts/land-direct" "p" [("K", some "1"), ("K", some "2"), ("K", some "3"), ("J", some "j")],
   mk "key-order" 1000000000000 1794000000000 "scripts/land-direct" "p" [("Z", some "z"), ("a", some "a"), ("B", some "b"), ("é", some "e"), ("_", none)],
   mk "prompt-newlines" 1000000000000 1794000000000 "scripts/land-direct" "line one\n\nline three\n\ttabbed\n" [],
   mk "prompt-quotes" 1000000000000 1794000000000 "scripts/land-direct" "say \"hi\" and 'bye' \\ back\\slash $HOME `x` {\"a\":1}" [],
   mk "prompt-unicode" 1000000000000 1794000000000 "scripts/land-direct" "héllo wörld ✓ 日本語 😀 \u00e9" [("LUNG_X", some "ünï")],
   mk "prompt-empty" 1000000000000 1794000000000 "scripts/land-direct" "" [],
   mk "lander-one-word" 1000000000000 1794000000000 "land" "p" [],
   mk "lander-two-spaces" 1000000000000 1794000000000 "scripts/land-direct  --hold" "p" [],
   mk "lander-many-words" 1000000000000 1794000000000 "scripts/land-direct --foo bar  baz " "p" [("A", some "")],
   mk "env-empty-value" 1000000000000 1794000000000 ".land/land-direct" "p" [("A", some ""), ("", some "emptykey")],
   mk "env-value-special" 1000000000000 1794000000000 ".land/land-direct" "p" [("PATH", some "/a:/b"), ("Q", some "a\"b\\c\nd"), ("U", some "✓")]]

/-- The mutant that is wrong about reviewers: the member is not empty. -/
def mutantReviewers (p : Plan) : Json := specWith [Json.str "r1"] envObject p

/-- The environment of a spec that keeps the FIRST value of a repeated key. -/
def envFirst (l : List (String × Option String)) : Json :=
  Json.obj (l.foldl (fun (m : EnvMap) kv => if m.contains kv.1 then m else m.insert kv.1 (envValue kv.2)) SMap.empty)

/-- The mutant that keeps the first value of a repeated environment key. -/
def mutantFirstWins (p : Plan) : Json := specWith [] envFirst p

/-- The cases on which a spec function differs from the real jq program. -/
def check (f : Plan → Json) (c : Case) : IO (List String) := do
  let want ← realSpec c
  let text := (f c.plan).compress
  -- Lean writes a tab as `\u0009` where jq writes `\t`: the same JSON, so both sides are read back through `jq -S -c` to one spelling
  let got := dollarParen (← runJq #["-S", "-c", "."] text)
  -- and the Lean text's own key order is already the sorted one: `jq -c` (order kept) of it equals `jq -S -c`
  let kept := dollarParen (← runJq #["-c", "."] text)
  if kept != got then pure [s!"{c.name}: Lean.Json.compress is not key-sorted:\n  kept   {kept}\n  sorted {got}"]
  else if got == want then pure [] else pure [s!"{c.name}:\n  jq   {want}\n  spec {got}"]

def selfTest : IO UInt32 := do
  let mut bad := 0
  if cases.length < 15 then IO.eprintln s!"[work-spec] {cases.length} cases: fewer than 15"; bad := bad + 1
  for c in cases do
    for d in (← check spec c) do IO.eprintln s!"[work-spec] {d}"; bad := bad + 1
  -- the suite can fail: the two mutants must be caught
  let mut caughtRev := false
  let mut caughtFirst := false
  for c in cases do
    if !(← check mutantReviewers c).isEmpty then caughtRev := true
    if !(← check mutantFirstWins c).isEmpty then caughtFirst := true
  if !caughtRev then IO.eprintln "[work-spec] a spec whose reviewers member is not empty passes (the suite cannot fail)"; bad := bad + 1
  if !caughtFirst then IO.eprintln "[work-spec] a spec that keeps the first value of a repeated env key passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.WorkSpecCheck
