import Lung.DispatchRun
/-! # The run supervisor's ports, with a fake psql and fake workers

The queue is a fake psql that logs every query and answers `t` or `f` to renewals and finishes as the test sets; the workers are shell scripts. Checked: a worker that prints the typed report and exits is finished once with that report, the
lease was renewed while it ran and the cleanup ran once; a worker that exits with no report finishes nothing; a refused renewal stops a worker that would otherwise run for six seconds (an honest stop takes a fraction of a second; the suite's broken supervisor, which never stops it, is shown up by the clock, so the worker runs six seconds and not sixty: sixty made this suite the one that held the whole gate for a minute) (the whole session, here a child of its own) and finishes nothing;
the deadline stops it too. The suite shows it can fail: a supervisor that never cleans up and one that finishes a lost lease are caught. Test code: not part of what `lung-agent` executes. -/
namespace Lung.DispatchRunCheck
open LeanJson.Compat VbmDispatcher Lung.Dispatch Lung.DispatchRun

def has (s sub : String) : Bool := (s.splitOn sub).length > 1
def count (s sub : String) : Nat := (s.splitOn sub).length - 1

def reportLine : String := "{\"outcome\":{\"outcome\":\"done\",\"citations\":[]},\"landed\":\"abc1234\",\"spent\":5}"

/-- A scratch directory with a fake psql (it logs each query; renewals answer `$RENEW`, finishes answer `$FINISH`). -/
def withScratch {α : Type} (act : String → IO α) : IO α := do
  let dir := s!"{(← IO.getEnv "TMPDIR").getD "/tmp"}/dispatch-run-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  IO.FS.writeFile s!"{dir}/psql" "#!/bin/sh\nq=$(cat)\nprintf '%s\\n' \"$@\" \"$q\" >> \"$LOGF\"\ncase \"$q\" in *lung.renew*) printf '%s\\n' \"$RENEW\";; *lung.finish*) printf '%s\\n' \"$FINISH\";; esac\n"
  let rwx : IO.AccessRight := { read := true, write := true, execution := true }
  IO.setAccessRights s!"{dir}/psql" { user := rwx, group := rwx, other := rwx }
  try act dir finally IO.FS.removeDirAll dir

def specOf (dir : String) (renew finish : String) (worker : String) (deadlineMs : Option Nat := none) (cleaned : IO.Ref Nat) : Spec :=
  { conn := { psql := #[s!"{dir}/psql"], env := #[("LOGF", some s!"{dir}/log"), ("RENEW", some renew), ("FINISH", some finish)] }, queue := "pool", msg := 7, gen := 2, lease := 120,
    beatMs := 150, pollMs := 20, killAfterMs := 2000, deadlineMs, command := #["sh", "-c", worker], cwd := dir, pidFile := s!"{dir}/pid", reportFile := s!"{dir}/report.json", cleanup := cleaned.modify (· + 1) }

def body (supervise : Spec → IO RunPhase) : IO (List String) := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  -- (a) a worker that reports and exits (and keeps talking after the report: its words are for people, the typed report is the file): renewed while it ran, finished once with its report, cleaned once
  withScratch fun dir => do
    let cleaned ← IO.mkRef 0
    let s ← supervise (specOf dir "t" "t" s!"sleep 0.6; echo '{reportLine}' > \"$LUNG_REPORT_FILE\"; echo 'trap: destroyed the worktree after the report'; echo 'and a line on stderr' >&2" none cleaned)
    let log ← (IO.FS.readFile s!"{dir}/log") <|> pure ""
    if s != .closed then note "(a) the run did not close"
    if count log "lung.renew" < 2 then note s!"(a) the lease was renewed {count log "lung.renew"} times while a 0.6 s worker ran with a 0.15 s beat"
    if count log "lung.finish" != 1 then note s!"(a) the item was finished {count log "lung.finish"} times"
    unless has log "abc1234" do note "(a) the finish did not carry the worker's report"
    if (← cleaned.get) != 1 then note s!"(a) cleanup ran {← cleaned.get} times"
  -- (b) a worker that exits with no report: nothing is finished, cleanup runs once
  withScratch fun dir => do
    let cleaned ← IO.mkRef 0
    let s ← supervise (specOf dir "t" "t" "echo not a report; echo also not > \"$LUNG_REPORT_FILE\"" none cleaned)
    let log ← (IO.FS.readFile s!"{dir}/log") <|> pure ""
    if s != .closed then note "(b) the run did not close"
    if count log "lung.finish" != 0 then note "(b) a worker with no typed report was finished"
    if (← cleaned.get) != 1 then note "(b) cleanup did not run exactly once"
  -- (c) a refused renewal: the worker (it would run a minute) is stopped, nothing is finished
  withScratch fun dir => do
    let cleaned ← IO.mkRef 0
    let t0 ← IO.monoMsNow
    let s ← supervise (specOf dir "f" "t" s!"sleep 6; echo '{reportLine}' > \"$LUNG_REPORT_FILE\"" none cleaned)
    let took := (← IO.monoMsNow) - t0
    let log ← (IO.FS.readFile s!"{dir}/log") <|> pure ""
    if s != .closed then note "(c) the run did not close"
    if count log "lung.finish" != 0 then note "(c) a lost lease was finished"
    if took > 3500 then note s!"(c) the worker was not stopped: the run took {took} ms (it would have run 6 s)"
    if (← cleaned.get) != 1 then note "(c) cleanup did not run exactly once"
  -- (d) the deadline stops a worker that never reports
  withScratch fun dir => do
    let cleaned ← IO.mkRef 0
    let d := (← nowMs) + 500
    let t0 ← IO.monoMsNow
    let s ← supervise (specOf dir "t" "t" "sleep 6" (some d) cleaned)
    let took := (← IO.monoMsNow) - t0
    if took > 3500 then note s!"(d) the deadline did not stop the worker: the run took {took} ms (it would have run 6 s)"
    let log ← (IO.FS.readFile s!"{dir}/log") <|> pure ""
    if s != .closed then note "(d) the run did not close"
    if count log "lung.finish" != 0 then note "(d) a run that hit its deadline was finished"
    if (← cleaned.get) != 1 then note "(d) cleanup did not run exactly once"
  -- (g) the stop does not depend on the pid FILE: a worker whose file can never be written is still stopped by its deadline (the race that left a 6 s worker running under load)
  withScratch fun dir => do
    let cleaned ← IO.mkRef 0
    let d := (← nowMs) + 500
    let t0 ← IO.monoMsNow
    let s ← supervise { specOf dir "t" "t" "sleep 6" (some d) cleaned with pidFile := "/nonexistent-dir/worker.pid" }
    let took := (← IO.monoMsNow) - t0
    if took > 3500 then note s!"(g) a worker with no pid file was not stopped by its deadline: the run took {took} ms (it would have run 6 s)"
    if s != .closed then note "(g) the run did not close"
    if (← cleaned.get) != 1 then note "(g) cleanup did not run exactly once"
  badR.get

def runEventLineFailures (lineOf : Spec → RunEvent → Option String) : IO (List String) := do
  let badR ← IO.mkRef ([] : List String)
  let note (m : String) : IO Unit := badR.modify (· ++ [m])
  let sp : Spec :=
    { conn := { psql := #["true"] }, queue := "pool", msg := 7, gen := 2, lease := 120,
      beatMs := 150, pollMs := 20, killAfterMs := 2000, deadlineMs := none,
      command := #["true"], cwd := "/tmp", pidFile := "/tmp/p", reportFile := "/tmp/r", cleanup := pure () }
  let allEvents : List RunEvent :=
    [.beat, .renewed, .renewRefused, .renewUnreachable,
     .workerReported ⟨.done [], none⟩, .workerGone, .workerStopped,
     .finished, .finishRefused, .finishUnreachable, .cleaned, .deadline]
  for ev in allEvents do
    match ev, lineOf sp ev with
    | .beat, none => pure ()
    | .beat, some l => note s!"beat emitted a line: {l}"
    | _, none => note s!"non-beat event {repr ev} emitted no line"
    | _, some l =>
      match LeanJson.Compat.Json.parse l with
      | .error e => note s!"invalid JSON for {repr ev}: {e}"
      | .ok j =>
        if (j.getObjVal? "ev").toOption != some (LeanJson.Compat.Json.str "run") then note s!"bad ev field in {l}"
        if (j.getObjVal? "queue").toOption != some (LeanJson.Compat.Json.str "pool") then note s!"bad queue field in {l}"
        if (j.getObjVal? "msg").toOption != some (7 : LeanJson.Compat.Json) then note s!"bad msg field in {l}"
        if (j.getObjVal? "gen").toOption != some (2 : LeanJson.Compat.Json) then note s!"bad gen field in {l}"
        if (j.getObjVal? "event").toOption != some (LeanJson.Compat.Json.str (LungSpec.DispatchRunRead.runEventName ev)) then note s!"bad event field in {l}"
  badR.get

def selfTest : IO UInt32 := do
  let mut bad := 0
  let honest ← body supervise
  unless honest.isEmpty do
    for l in honest do IO.eprintln s!"[dispatch-run] {l}"
    bad := bad + 1
  -- the suite can fail: a supervisor that never cleans up, and one whose cleanup is silent
  let neverCleans (sp : Spec) : IO RunPhase := supervise { sp with cleanup := pure () }
  if (← body neverCleans).isEmpty then IO.eprintln "[dispatch-run] a supervisor that never cleans up passes (the suite cannot fail)"; bad := bad + 1
  let finishesLost (sp : Spec) : IO RunPhase := do
    let w ← start sp
    let p := portsOf sp w
    superviseRun { p with renew := do let _ ← p.renew; pure .renewed }
  if (← body finishesLost).isEmpty then IO.eprintln "[dispatch-run] a supervisor that ignores a refused renewal passes (the suite cannot fail)"; bad := bad + 1
  let rel ← runEventLineFailures fun sp ev => LungSpec.DispatchRunRead.runEventLine 1000 sp.queue sp.msg sp.gen ev
  unless rel.isEmpty do
    for l in rel do IO.eprintln s!"[dispatch-run] {l}"
    bad := bad + 1
  let emitsBeat (sp : Spec) (ev : RunEvent) : Option String :=
    match ev with
    | .beat => some (LeanJson.Compat.Json.mkObj [("ev", "run"), ("t", (1000 : Nat)), ("queue", "pool"), ("msg", (7 : Nat)), ("gen", (2 : Nat)), ("event", "beat")]).compress
    | _ => LungSpec.DispatchRunRead.runEventLine 1000 sp.queue sp.msg sp.gen ev
  if (← runEventLineFailures emitsBeat).isEmpty then IO.eprintln "[dispatch-run] a beat line emitted passes (the suite cannot fail)"; bad := bad + 1
  pure (if bad == 0 then 0 else 1)

end Lung.DispatchRunCheck
