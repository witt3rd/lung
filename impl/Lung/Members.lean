/-! # Members: starting, watching and ending the processes of a fleet (decision 0007 section 11)

The port is `Spawner`. The contract: a started member runs with exactly the environment it was given (an entry with `none` is
removed, not inherited) in the given directory; `poll` never blocks and returns each finished member **exactly once**; `awaitAll`
returns every member still running (and none already returned); `kill` ends a member and it is then reported like any other;
`running` lists the members alive. `Fleet` and `Chief` both use it, so the process handling that each used to carry is one handler
with one suite (`selfTest`, run by `lung-check`), including a broken spawner the suite must reject. -/
namespace Lung.Members

abbrev Child := IO.Process.Child { stdout := .piped, stdin := .null, stderr := .piped }

/-- A member that finished: its exit code and what it printed, or why it could not be waited for. -/
structure Done where
  id     : Nat
  kind   : String
  result : Except String (UInt32 × String × String)

instance : Inhabited Done := ⟨{ id := 0, kind := "", result := .error "" }⟩

structure Spawner where
  start    : Nat → String → String → Array String → System.FilePath → Array (String × Option String) → IO Unit
  poll     : IO (Array Done)
  awaitAll : IO (Array Done)
  kill     : Nat → IO Unit
  running  : IO (Array (Nat × String))

private structure Proc where
  id   : Nat
  kind : String
  child : Child
  task : Task (Except IO.Error (UInt32 × String × String))

private def finish (p : Proc) : IO Done := do
  match ← IO.wait p.task with
  | .ok r => pure { id := p.id, kind := p.kind, result := .ok r }
  | .error e => pure { id := p.id, kind := p.kind, result := .error (toString e) }

/-- The real spawner: one OS process per member, its output read on its own task. -/
def processSpawner : IO Spawner := do
  let procs ← IO.mkRef (#[] : Array Proc)
  pure {
    start := fun id kind cmd args cwd env => do
      let child ← IO.Process.spawn { cmd, args, cwd := some cwd, stdout := .piped, stderr := .piped, stdin := .null, env }
      -- a dedicated thread: this task blocks in read(2) for as long as the member lives, so on the shared pool (one worker per CPU) as many
      -- long-lived members as CPUs would starve every other member's reader and `poll` would never see a finished one
      let t ← IO.asTask (prio := .dedicated) (do
        let out ← child.stdout.readToEnd
        let err ← child.stderr.readToEnd
        let rc ← child.wait
        pure (rc, out, err))
      procs.modify (·.push { id, kind, child, task := t })
    poll := do
      let mut done := #[]
      let mut keep := #[]
      for p in ← procs.get do
        if ← IO.hasFinished p.task then done := done.push (← finish p) else keep := keep.push p
      procs.set keep
      pure done
    awaitAll := do
      let mut done := #[]
      for p in ← procs.get do done := done.push (← finish p)
      procs.set #[]
      pure done
    kill := fun id => do
      for p in ← procs.get do
        if p.id == id then (try p.child.kill catch _ => pure ())
    running := do pure ((← procs.get).map fun p => (p.id, p.kind)) }

/-! ## The conformance suite -/

def conformance (name : String) (mk : IO Spawner) (quiet : Bool := false) : IO Bool := do
  let sp ← mk
  let mut ok := true
  let check (what : String) (c : Bool) : IO Bool := do
    unless c || quiet do IO.eprintln s!"[members conformance] {name}: FAILED: {what}"
    pure c
  let cwd : System.FilePath := "/tmp"
  sp.start 1 "crew" "bash" #["-c", "echo out; echo err >&2; echo \"v=$LUNG_T1 w=${LUNG_T2:-unset} d=$PWD\"; exit 3"] cwd #[("LUNG_T1", some "one"), ("LUNG_T2", none)]
  let first ← sp.awaitAll
  ok := (← check "awaitAll returns the member that was running" (first.size == 1 && first[0]!.id == 1 && first[0]!.kind == "crew")) && ok
  match (first[0]?).map (·.result) with
  | some (Except.ok (rc, out, err)) =>
    ok := (← check "the exit code is reported" (rc == 3)) && ok
    ok := (← check "stdout and stderr are kept apart" (out.contains "out\n" && err == "err\n")) && ok
    ok := (← check "the environment is exactly what was given (set, and removed)" (out.contains "v=one w=unset")) && ok
    ok := (← check "the member runs in the given directory" (out.contains "d=/tmp")) && ok
  | _ => ok := (← check "the member's result is readable" false) && ok
  ok := (← check "a member already returned is not returned again" ((← sp.awaitAll).size == 0 && (← sp.poll).size == 0)) && ok
  -- poll does not block, and returns a finished member exactly once
  sp.start 2 "validator" "bash" #["-c", "sleep 4"] cwd #[]
  sp.start 3 "land" "bash" #["-c", "exit 0"] cwd #[]
  let mut got : Array Nat := #[]
  for _ in [0:100] do
    for d in ← sp.poll do got := got.push d.id
    if got.size > 0 then break
    IO.sleep 50
  ok := (← check "poll returns the finished member without waiting for the running one" (got == #[3])) && ok
  ok := (← check "a finished member is returned exactly once" ((← sp.poll).size == 0)) && ok
  ok := (← check "running lists the members alive" ((← sp.running).map (·.1) == #[2])) && ok
  -- kill ends a member, and it is then reported like any other
  let t0 ← IO.monoMsNow
  sp.kill 2
  let killed ← sp.awaitAll
  let waited := (← IO.monoMsNow) - t0
  ok := (← check "a killed member is reported" (killed.size == 1 && killed[0]!.id == 2)) && ok
  ok := (← check "a killed member ends promptly (it did not run out its sleep)" (waited < 2500)) && ok
  -- many long-lived members do not starve the reader of a finished one (whatever the number of CPUs: more sleepers than any pool has workers)
  for i in [0:64] do sp.start (100 + i) "crew" "bash" #["-c", "sleep 2"] cwd #[]
  sp.start 99 "land" "bash" #["-c", "exit 0"] cwd #[]
  let mut quick : Array Nat := #[]
  for _ in [0:30] do
    for d in ← sp.poll do quick := quick.push d.id
    if quick.size > 0 then break
    IO.sleep 50
  ok := (← check "a finished member is seen while many others still run" (quick == #[99])) && ok
  for d in ← sp.awaitAll do if d.id >= 100 then quick := quick.push d.id
  ok := (← check "the long-lived members are all returned" (quick.size == 65)) && ok
  ok := (← check "nothing is left running" ((← sp.running).size == 0)) && ok
  pure ok

/-- What a validator's output says: the last line with `VERDICT:` and whether it passes (`""` and false when it gave none). One reading, for the
steward and the chief. -/
def verdict (out : String) : Bool × String :=
  let line := ((out.splitOn "\n").reverse.find? (·.contains "VERDICT:")).getD ""
  (line.contains "VERDICT: PASS" || line.contains "VERDICT:PASS", line.trimAscii.toString)

/-- The reading is pinned: a pass needs the PASS verdict on the last verdict line, a FAIL or a missing line never passes. -/
def verdictChecks : Bool :=
  (verdict "ok\nVERDICT: PASS\n").1 && !(verdict "VERDICT: FAIL\nnotes").1 && !(verdict "no verdict at all").1 && !(verdict "").1
  && !(verdict "VERDICT: PASS\nVERDICT: FAIL").1 && (verdict "VERDICT: FAIL\nVERDICT: PASS").1 && (verdict "x\nVERDICT: FAIL").2 == "VERDICT: FAIL"
  && (verdict "none").2 == ""

def selfTest : IO UInt32 := do
  unless verdictChecks do IO.eprintln "members conformance: the verdict reading is wrong"; return 1
  let real ← conformance "process" processSpawner
  -- the suite can fail: a spawner whose poll returns a finished member again, and one whose kill does nothing
  let twice ← conformance "returns twice" (quiet := true) do
    let sp ← processSpawner
    let seen ← IO.mkRef (#[] : Array Done)
    pure { sp with
      poll := do
        let d ← sp.poll
        seen.modify (· ++ d)
        pure (← seen.get)
      awaitAll := do
        let d ← sp.awaitAll
        seen.modify (· ++ d)
        pure (← seen.get) }
  let nokill ← conformance "kill does nothing" (quiet := true) do
    let sp ← processSpawner
    pure { sp with kill := fun _ => pure () }
  if twice || nokill then IO.eprintln "members conformance: the suite accepted a broken spawner (it cannot fail)"; return 1
  if real then IO.println "members conformance: the process spawner keeps the contract (environment, directory, exit code, poll exactly once, kill): ok"; return 0
  else return 1

end Lung.Members
