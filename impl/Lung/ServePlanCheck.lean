import LeanJson.Compat
import LungSpec.JsonBridge
import LungSpec.ServePlan
/-! # ServePlan: the spec against the real `jq -n` program of `pool/claim`

`pool/claim` (the supervised branch, lines 168-180) builds the run spec with `jq -n --argjson wcmd "$wcmd" --argjson msg .. --argjson gen .. --argjson lease .. --argjson beat .. --argjson dl .. --arg cwd .. --arg from .. --arg pidf .. --arg rptf ..
--arg id .. --arg host .. --arg project .. --arg what "$(jq -r '.intent | sub(" WORK DISCIPLINE:.*"; "") | .[0:70]' <<<"$item")" --arg summary .. '{queue:"pool", msg:$msg, ...}'`. This suite runs those two programs, with the flags and the
program text copied from the claim, on a fixed corpus (an intent without the marker, with it, longer than 70 characters, with unicode, `LUNG_KEEP_RUN` unset, empty and a custom directory, ...), and compares the result with
`LungSpec.ServePlan.runSpec` as sorted compact JSON: `jq -S -c` on both sides (Lean spells a tab `\u0009` where jq writes `\t`: one JSON, two spellings). The shell's own arithmetic (`keepd`, the deadline, the beat) is written out in
`shellKeep` and `real`. The worker's command is `["lung-work","run"]` (the claim's `work` = 1 branch).

Two mutants must be caught (the suite fails when they are not): a deadline without the 600 seconds, and a label not cut at 70 characters. Test code: not part of what `lung-agent` executes. -/
namespace Lung.ServePlanCheck
open LungSpec.ServePlan LeanJson.Compat

/-- One case: the claim and facts, and the claim's `$run` (run directory), which the spec derives from the home and the id. -/
structure Case where
  /-- The name, for the report. -/
  name : String
  /-- The claim. -/
  claim : Claim
  /-- The facts. -/
  facts : Facts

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

/-- The shell's `keepd=${LUNG_KEEP_RUN:-$HOME_/kept}`. -/
def shellKeep (home : String) (keep : Option String) : String :=
  match keep with | some k => if k == "" then home ++ "/kept" else k | none => home ++ "/kept"

/-- The real program: the label's `jq -r` over the item, then the spec's `jq -n`, then `jq -S -c` over it. -/
def real (c : Case) : IO String := do
  let cl := c.claim
  let f := c.facts
  let r := f.home ++ "/runs/" ++ cl.id
  let keepd := shellKeep f.home f.keepRoot
  let item := (Json.mkObj [("id", Json.str cl.id), ("project", Json.str cl.project), ("intent", Json.str cl.intent)]).compress
  let what := dollarParen (← runJq #["-r", ".intent | sub(\" WORK DISCIPLINE:.*\"; \"\") | .[0:70]"] (item ++ "\n"))
  let dl := (f.nowSeconds + f.orchestrateWallSeconds + 600) * 1000
  -- the scope is NEW (no shell original): the replica is written from its decision (decision 0051 and ServePlan.scopeWrapper)
  let wcmd := match f.slice with
    | none => "[\"lung-work\",\"run\"]"
    | some s =>
      let bind := match f.bindUnit with
        | none => ""
        | some u => "\"-p\",\"BindsTo=" ++ u ++ "\",\"-p\",\"After=" ++ u ++ "\","
      "[\"systemd-run\",\"--user\",\"--scope\",\"--quiet\",\"--slice=" ++ s ++ "\",\"--unit=lung-" ++ cl.id ++ "-" ++ toString cl.msg ++ "-" ++ toString cl.gen ++ ".scope\"," ++ bind ++ "\"lung-work\",\"run\"]"
  let enqAtS := match cl.enq with | some n => toString n | none => "null"
  let claimedAtS := match cl.dbNow with | some n => toString n | none => "null"
  let raw ← runJq #["-n", "--argjson", "wcmd", wcmd, "--argjson", "msg", toString cl.msg, "--argjson", "gen", toString cl.gen, "--argjson", "lease", toString f.lease,
      "--argjson", "enqAtS", enqAtS, "--argjson", "claimedAtS", claimedAtS,
      "--argjson", "beat", toString f.beatSeconds, "--argjson", "dl", toString dl, "--arg", "cwd", f.cwd, "--arg", "from", r ++ "/claimed.json", "--arg", "pidf", r ++ "/worker.pid",
      "--arg", "rptf", keepd ++ "/" ++ cl.id ++ "/report.json", "--arg", "id", cl.id, "--arg", "host", cl.host, "--arg", "project", cl.project, "--arg", "what", what,
      "--arg", "summary", keepd ++ "/" ++ cl.id ++ "/summary.json",
      "{queue:\"pool\", msg:$msg, gen:$gen, lease:$lease, beatMs:($beat*1000), pollMs:500, killAfterMs:20000, deadlineMs:$dl,
      worker:{command:$wcmd, cwd:$cwd, env:{LUNG_CLAIM_WORKER:\"1\", LUNG_CLAIM_FROM:$from}, pidFile:$pidf, reportFile:$rptf},
      base:{id:$id, host:$host, project:$project, what:$what, queue:\"pool\", enqAtS:$enqAtS, claimedAtS:$claimedAtS}, summaryFile:$summary}"] ""
  pure (dollarParen (← runJq #["-S", "-c", "."] raw))

/-- One case. -/
def mk (name : String) (intent : String) (keep : Option String) (id : String := "item-1") (now : Nat := 1794000000) (wall : Nat := 21600) (slice : Option String := none) (bindUnit : Option String := none) (enq : Option Nat := none) (dbNow : Option Nat := none) : Case :=
  { name, claim := { id, msg := 41, gen := 3, project := "lung", intent, host := "roger", enq, dbNow },
    facts := { home := "/home/dt/.lung", keepRoot := keep, cwd := "/work/lung", lease := 120, beatSeconds := 30, nowSeconds := now, orchestrateWallSeconds := wall, slice, bindUnit } }

/-- A text of exactly `n` copies of one character. -/
def rep (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

/-- The corpus: intents without and with the marker, short and long, with unicode and quotes; the keep root unset, `off`, empty and custom; other numbers. -/
def cases : List Case :=
  [mk "plain" "fix the thing" none,
   mk "with-marker" "fix the thing WORK DISCIPLINE: read first, then edit" none,
   mk "marker-first" " WORK DISCIPLINE: only the rules" none,
   mk "marker-twice" "a WORK DISCIPLINE: b WORK DISCIPLINE: c" none,
   mk "marker-no-space" "a.WORK DISCIPLINE: b" none,
   mk "empty-intent" "" none,
   mk "exactly-70" (rep 70 'x') none,
   mk "exactly-71" (rep 71 'x') none,
   mk "long-no-marker" (rep 200 'y') none,
   mk "long-before-marker" (rep 100 'z' ++ " WORK DISCIPLINE: tail") none,
   mk "marker-at-70" (rep 70 'm' ++ " WORK DISCIPLINE: tail") none,
   mk "unicode" "héllo wörld ✓ 日本語 and more" none,
   mk "unicode-long" (rep 80 'é' ++ " WORK DISCIPLINE: x") none,
   mk "emoji-cut" (rep 69 'a' ++ "😀😀 tail") none,
   mk "quotes" "say \"hi\" and 'bye' \\ back $HOME `x` {\"a\":1}" none,
   mk "newline-before-marker" "line one\nline two WORK DISCIPLINE: x" none,
   mk "tab" "a\tb WORK DISCIPLINE: x" none,
   mk "keep-custom" "p" (some "/var/keep"),
   mk "keep-empty" "p" (some ""),
   mk "keep-off-like" "p" (some "offline"),
   mk "other-id" "p" none (id := "a.b-c_9"),
   mk "other-numbers" "p" none (now := 0) (wall := 0),
   mk "big-wall" "p" none (now := 4102444800) (wall := 86400),
   mk "scoped" "p" none (slice := some "lung-pool.slice"),
   mk "scoped-odd-name" "p" none (slice := some "a-b.c_d.slice"),
   mk "scoped-bound" "p" none (slice := some "lung-pool.slice") (bindUnit := some "a-b.c_d.service"),
   mk "with-db-times" "p" none (enq := some 1793999000) (dbNow := some 1794000000)]

/-- The cases on which a spec function differs from the real jq program. -/
def check (g : Claim → Facts → Json) (c : Case) : IO (List String) := do
  let want ← real c
  let text := (g c.claim c.facts).compress
  let got := dollarParen (← runJq #["-S", "-c", "."] text)
  let kept := dollarParen (← runJq #["-c", "."] text)
  if kept != got then pure [s!"{c.name}: Lean.Json.compress is not key-sorted:\n  kept   {kept}\n  sorted {got}"]
  else if got == want then pure [] else pure [s!"{c.name}:\n  jq   {want}\n  spec {got}"]

/-- The mutant with no 600 seconds of slack in the deadline. -/
def mutantDeadline (c : Claim) (f : Facts) : Json := runSpecWith 0 70 c f

/-- The mutant whose label is cut at 71 characters, not 70. -/
def mutantCut (c : Claim) (f : Facts) : Json := runSpecWith 600 71 c f

/-- The mutant that forgets the slice: no scope. -/
def mutantNoScope (c : Claim) (f : Facts) : Json := runSpec c { f with slice := none }

/-- The mutant that ignores `scope_bind_unit`. -/
def mutantNoBind (c : Claim) (f : Facts) : Json := runSpec c { f with bindUnit := none }

/-- The decode the spec must pass: the spec's own reader accepts every case. -/
def decodes (c : Case) : Bool := (LungSpec.RunSpecRead.read (LungSpec.JsonBridge.toLean (runSpec c.claim c.facts))).toOption.isSome

def selfTest : IO UInt32 := do
  let mut bad := 0
  if cases.length < 15 then IO.eprintln s!"[serve-plan] {cases.length} cases: fewer than 15"; bad := bad + 1
  for c in cases do
    if !decodes c then IO.eprintln s!"[serve-plan] {c.name}: RunSpecRead refuses the spec"; bad := bad + 1
    for d in (← check runSpec c) do IO.eprintln s!"[serve-plan] {d}"; bad := bad + 1
  -- the suite can fail: the two mutants must be caught
  let mut caughtDl := false
  let mut caughtCut := false
  let mut caughtScope := false
  let mut caughtBind := false
  for c in cases do
    if !(← check mutantDeadline c).isEmpty then caughtDl := true
    if !(← check mutantCut c).isEmpty then caughtCut := true
    if !(← check mutantNoScope c).isEmpty then caughtScope := true
    if !(← check mutantNoBind c).isEmpty then caughtBind := true
  if !caughtDl then IO.eprintln "[serve-plan] a deadline without the 600 seconds passes (the suite cannot fail)"; bad := bad + 1
  if !caughtCut then IO.eprintln "[serve-plan] a label not cut at 70 passes (the suite cannot fail)"; bad := bad + 1
  if !caughtScope then IO.eprintln "[serve-plan] a spec that drops the slice passes (the suite cannot fail)"; bad := bad + 1
  if !caughtBind then IO.eprintln "[serve-plan] a spec that ignores scope_bind_unit passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.ServePlanCheck
