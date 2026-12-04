import LungSpec.Feasibility
import Lung.FlagCheck
/-! Shared runner for `lung-check` and per-area `lung-check-<area>` binaries: runs a given list of suites
`(name, action)` in parallel across per-suite processes, handles `--item-files`, `--flag-check`, `--bool-switches`, `--unwired-spec`, `--help`, `--list`, `--only`,
and optionally wraps the default run with `scripts/gate-cache.sh` (for `lung-check`). -/
namespace Lung.CheckRunner

/-- The gate cache (scripts/gate-cache.sh, decision 0014): `gate-cache.sh lookup|store lung-check`. The gate is keyed on the BYTES of this binary, the goldens it reads, the host tools it
runs and the jail probe (scripts/test_gate_cache.sh), so a pass replays only for the same binary on the same host. An unreachable cache is a miss, a store that cannot write is not an error. -/
def gateCache (cmd : String) (input : String := "") : IO (Option String) := do
  try
    let c ← IO.Process.spawn { cmd := "scripts/gate-cache.sh", args := #[cmd, "lung-check"], stdin := .piped, stdout := .piped, stderr := .inherit }
    let (stdin, c) ← c.takeStdin
    stdin.putStr input
    stdin.flush
    let out ← c.stdout.readToEnd
    return if (← c.wait) == 0 then some out else none
  catch _ => return none

/-- `lung-check --item-files REPO FILE...`: the pool's enqueue asks whether an item may name these files (`LungSpec.Feasibility.itemBlocked`, the delegation's own `judge`): the jail's read-only list
(`LUNG_JAIL_PROTECT`, else `scripts/task`'s default) and `REPO`'s `scripts/protected-paths.txt`. Exit 0: every file may be named; exit 1: the words of the refusal on stdout. -/
def itemFiles (repo : String) (files : List String) : IO UInt32 := do
  let w : LungSpec.Feasibility.World :=
    { jailEnv := ← IO.getEnv "LUNG_JAIL_PROTECT", taskRepo := none, repo,
      protectedText := ← (IO.FS.readFile (repo ++ "/scripts/protected-paths.txt")).catchExceptions fun _ => pure "" }
  let bs := LungSpec.Feasibility.itemBlocked (w.facts .unknown) files
  if bs.isEmpty then return 0
  IO.println (LungSpec.Feasibility.itemRefusal bs)
  return 1

/-- The machine's core count (`nproc`): how many suites run at once. It protects the machine (a run of every suite at once would starve the host); unreadable or 0 is 1, the one-at-a-time run. -/
def cores : IO Nat := do
  let o ← IO.Process.output { cmd := "nproc" }
  pure (max 1 ((o.stdout.trimAscii.toString.toNat?).getD 1))

abbrev SuiteResult := String × UInt32 × String × String

/-- The first of the running suites to finish (the list is non-empty by its shape). -/
def waitFirst : List (String × Task (Except IO.Error SuiteResult)) → IO SuiteResult
  | [] => throw (IO.userError "lung-check: nothing to wait for")
  | x :: xs => do
    match ← IO.waitAny ((x :: xs).map (·.2)) (by simp) with
    | .ok r => pure r
    | .error e => throw e

/-- A sliding window over the suites: keep `jobs` children running (`self --only NAME`), take each result as one finishes. A suite that cannot be started is a thrown error: the gate fails loudly. -/
partial def slide (self : String) (jobs : Nat) (pending : List String)
    (inflight : List (String × Task (Except IO.Error SuiteResult))) (done : Array SuiteResult) : IO (Array SuiteResult) := do
  match pending with
  | n :: rest =>
    if inflight.length < jobs || inflight.isEmpty then
      let t ← IO.asTask (do
        let o ← IO.Process.output { cmd := self, args := #["--only", n] }
        pure (n, o.exitCode, o.stdout, o.stderr))
      slide self jobs rest ((n, t) :: inflight) done
    else
      let r ← waitFirst inflight
      slide self jobs pending (inflight.filter (·.1 != r.1)) (done.push r)
  | [] =>
    if inflight.isEmpty then pure done
    else
      let r ← waitFirst inflight
      slide self jobs [] (inflight.filter (·.1 != r.1)) (done.push r)

def runSuites (suites : List (String × IO UInt32)) (args : List String) : IO UInt32 := do
  if args.head? == some "--item-files" then return ← itemFiles (args.getD 1 ".") (args.drop 2)
  if args.head? == some "--flag-check" then return ← Lung.FlagCheck.runCli .both args.tail!
  if args.head? == some "--bool-switches" then return ← Lung.FlagCheck.runCli .boolSwitches args.tail!
  if args.head? == some "--unwired-spec" then return ← Lung.FlagCheck.runCli .unwiredSpec args.tail!
  if args.head? == some "--help" then
    IO.println "lung-check: journal, inbox and verifier conformance (incl. two broken backends each must reject), provider-error classification, the python executor, stream folding, and every other registered suite (--list names them); subcommands: --item-files, --flag-check, --bool-switches, --unwired-spec, --no-cache"
    return 0
  if args.head? == some "--list" then
    for (n, _) in suites do IO.println n
    return 0
  if args.head? == some "--only" then   -- one suite, in this process: what each child of the parallel run below is
    let n := args.getD 1 ""
    match suites.find? (·.1 == n) with
    | some (_, run) => return ← run
    | none => IO.eprintln s!"lung-check: no suite named {n}"; return 2
  -- every suite as a process of its own (its pid-named scratch directories cannot collide), a sliding window of as many as the machine has cores, the output of each printed in registry
  -- order afterwards: the same lines, in the same order, as the one-process run that took minutes (the suites do not depend on each other)
  let jobs := (← cores)
  let results ← slide (← IO.appPath).toString jobs (suites.map (·.1)) [] #[]
  let mut failed : List String := []
  for (n, _) in suites do
    match results.find? (·.1 == n) with
    | some (_, rc, out, err) =>
      IO.print out
      IO.eprint err
      if rc != 0 then failed := n :: failed
    | none => failed := n :: failed
  IO.println s!"lung-check: {suites.length} suites run, {failed.length} failed"
  for n in failed.reverse do IO.eprintln s!"lung-check: FAILED {n}"
  return if failed.isEmpty then 0 else 1

/-- Entry point for a check binary over `suites`. When `useGateCache` is true (used by `lung-check`),
a no-argument run replays a passing result on the exact same bytes via `gateCache` and stores new passes
unless `SKIPPED` appears. Passing `--no-cache` bypasses the gate cache. Per-area check binaries pass `useGateCache := false` (or run directly). -/
def mainWith (suites : List (String × IO UInt32)) (args : List String) (useGateCache : Bool := true) : IO UInt32 := do
  if !useGateCache || args != [] then
    return ← runSuites suites (args.filter (· != "--no-cache"))
  if let some out ← gateCache "lookup" then IO.print out; return 0
  let c ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := #["--no-cache"], stdout := .piped }
  let out ← c.stdout.readToEnd
  let rc ← c.wait
  IO.print out
  if rc == 0 && !out.contains "SKIPPED" then discard <| gateCache "store" out
  return rc

end Lung.CheckRunner
