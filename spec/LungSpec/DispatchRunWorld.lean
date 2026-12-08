import Std.Time
import LungSpec.DispatchRunRead
import LungSpec.DispatchRunCliRead
/-! # DispatchRunWorld: the run supervisor's stop protocol and its look at the world, as proved functions (decision 0043; roadmap section 3; study `docs/studies/unverified-mass/part-b.md`, item D2)

`impl/Lung/DispatchRun.lean` stops the worker's session (`stopSession`), raises the world's events (`worldEvent`) and waits for one (`waitWorld`). The order of those steps was written in the interpreter. Here it is a pure function of typed data and
the impl only signals, looks at the child, reads the report file and sleeps (`Lung.DispatchRunCheck` runs the real signals against fake workers and stays the differential check).

* **The stop is TERM, a grace, then KILL.** `graceLook` asks whether to look at the worker again (while the grace has not passed), `graceNext` is the time waited after one more poll, `hardStop` is the hard stop after the grace, none when the worker is gone. `stopTrace` is the whole protocol over the looks' answers: TERM first (`stopTrace_head`), no look once the worker is gone (`graceRun_gone`), no KILL for a worker that was gone (`hardStop_gone`), KILL then reap for one that was not (`hardStop_live`), the grace ends after `killAfter` polls (`graceLook_ends`, with a poll of at least 1 ms), and a zero grace kills at once (`stopTrace_zero`).
* **One look at the world** (`worldStep`): an exited worker raises nothing (`worldStep_exited`); the worker's exit now is the exit event of its report and keeps its JSON (`worldStep_exit`); otherwise the clock decides (`worldStep_clock`). The exit stays raised (`worldStep_exit_stays`) and the deadline is raised once (`worldStep_deadline_once`).
* **The wait** (`waitStep`): an event is the answer; no event from an exited worker is the answer "none"; otherwise sleep and look again (`waitStep_event`, `waitStep_exited`, `waitStep_again`).

Not proved: that `kill` and the child's `tryWait` do what their names say, and the I/O around them. -/
namespace LungSpec.DispatchRunWorld
open LeanJson.Compat VbmDispatcher LungSpec.DispatchRunRead

/-! ## The stop -/

/-- While the grace has not passed (`waited < killAfter`, ms) the worker is looked at again. -/
def graceLook (killAfter waited : Nat) : Option Unit := if waited < killAfter then some () else none

/-- The time waited after one more poll that found the worker still there. -/
def graceNext (waited pollMs : Nat) : Nat := waited + pollMs

/-- After the grace the worker is stopped hard only if it is still there. -/
def hardStop (gone : Bool) : Option Unit := if gone then none else some ()

/-- What the stop does, in order. -/
inductive Act where
  | term
  | look
  | kill
  | reap
  deriving DecidableEq, Repr

/-- The looks of the grace over the answers of the child (`true`: gone): the acts done, and whether the worker was seen gone. -/
def graceRun (killAfter pollMs : Nat) : List Bool → Nat → List Act × Bool
  | [], waited => (match graceLook killAfter waited with | none => ([], false) | some _ => ([.look], false))
  | l :: ls, waited =>
    match graceLook killAfter waited with
    | none => ([], false)
    | some _ =>
      if l then ([.look], true)
      else
        let r := graceRun killAfter pollMs ls (graceNext waited pollMs)
        (.look :: r.1, r.2)

/-- The whole stop: TERM, the looks, and KILL then reap when the worker was not seen gone. -/
def stopTrace (killAfter pollMs : Nat) (looks : List Bool) : List Act :=
  let r := graceRun killAfter pollMs looks 0
  .term :: r.1 ++ (match hardStop r.2 with | some _ => [.kill, .reap] | none => [])

theorem stopTrace_head (k p : Nat) (ls : List Bool) : (stopTrace k p ls).head? = some .term := rfl

/-- A worker seen gone is not looked for again, and no hard stop follows. -/
theorem graceRun_gone (k p w : Nat) (ls : List Bool) (h : w < k) : graceRun k p (true :: ls) w = ([.look], true) := by
  simp [graceRun, graceLook, h]

theorem hardStop_gone : hardStop true = none := rfl

theorem hardStop_live : hardStop false = some () := rfl

/-- A grace of zero kills at once, without a look. -/
theorem stopTrace_zero (p : Nat) (ls : List Bool) : stopTrace 0 p ls = [.term, .kill, .reap] := by
  have : graceRun 0 p ls 0 = ([], false) := by cases ls <;> simp [graceRun, graceLook]
  simp [stopTrace, this, hardStop]

/-- The grace ends: after `killAfter` polls of at least a millisecond no look is asked. -/
theorem graceLook_ends (k p : Nat) (hp : 1 ≤ p) : graceLook k (k * p) = none := by
  have : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  simp [graceLook]; omega

/-- A look is asked while the grace has not passed. -/
theorem graceLook_within (k w : Nat) (h : w < k) : graceLook k w = some () := by
  simp [graceLook, h]

/-- Non-vacuity: concrete stops. A worker gone at the second look is never killed; one that is never gone is killed after the grace, TERM before KILL. -/
example : stopTrace 100 40 [false, true] = [.term, .look, .look] := by decide
example : stopTrace 100 40 [false, false, false, false] = [.term, .look, .look, .look, .kill, .reap] := by decide
example : stopTrace 0 40 [] = [.term, .kill, .reap] := by decide
example : graceLook 100 99 = some () ∧ graceLook 100 100 = none := by decide
example : graceNext 40 20 = 60 := by decide

/-! ## One look at the world -/

/-- The world's state: has the worker's exit been raised, has the deadline fired, when was the last beat (ms). -/
structure World where
  exited : Bool
  fired : Bool
  lastBeat : Nat
  deriving DecidableEq, Repr

/-- The state after a look, the event raised, and the JSON the worker's exit left (none: unchanged). -/
structure Look where
  world : World
  event : Option RunEvent
  json : Option (Option Json)

/-- One look. `gone` is the worker's exit seen just now with the report read from its file (none: still running, or it had exited before: it is not looked at again). -/
def worldStep (s : World) (gone : Option (Option Report × Option Json)) (now : Nat) (deadline : Option Nat) (beatMs : Nat) : Look :=
  if s.exited then ⟨s, none, none⟩ else
  match gone with
  | some (r, j) => ⟨{ s with exited := true }, some (exitEvent r), some j⟩
  | none =>
    match clockStep now deadline s.fired s.lastBeat beatMs with
    | some (ev, fired, beat) => ⟨{ s with fired := fired, lastBeat := beat }, some ev, none⟩
    | none => ⟨s, none, none⟩

/-- The same look from the three parts of the state the interpreter keeps in its cells. -/
def worldLook (exited fired : Bool) (lastBeat : Nat) (gone : Option (Option Report × Option Json)) (now : Nat) (deadline : Option Nat) (beatMs : Nat) : Look :=
  worldStep ⟨exited, fired, lastBeat⟩ gone now deadline beatMs

theorem worldStep_exited (s : World) (g : Option (Option Report × Option Json)) (now : Nat) (d : Option Nat) (b : Nat) (h : s.exited = true) :
    (worldStep s g now d b).event = none := by
  simp [worldStep, h]

theorem worldStep_exit (s : World) (r : Option Report) (j : Option Json) (now : Nat) (d : Option Nat) (b : Nat) (h : s.exited = false) :
    (worldStep s (some (r, j)) now d b).event = some (exitEvent r) ∧ (worldStep s (some (r, j)) now d b).json = some j ∧ (worldStep s (some (r, j)) now d b).world.exited = true := by
  simp [worldStep, h]

/-- With the worker running the clock decides: its event, and its new state. -/
theorem worldStep_clock (s : World) (now : Nat) (d : Option Nat) (b : Nat) (h : s.exited = false) :
    (worldStep s none now d b).event = (clockStep now d s.fired s.lastBeat b).map (·.1) := by
  unfold worldStep
  cases hc : clockStep now d s.fired s.lastBeat b <;> simp [h]

/-- Once the exit is raised it stays raised. -/
theorem worldStep_exit_stays (s : World) (g : Option (Option Report × Option Json)) (now : Nat) (d : Option Nat) (b : Nat) (h : s.exited = true) :
    (worldStep s g now d b).world.exited = true := by
  simp [worldStep, h]

/-- After the deadline fired the clock raises no deadline (only a beat or nothing). -/
theorem clockStep_fired_not_deadline (now : Nat) (d : Option Nat) (lastBeat b : Nat) (e : RunEvent) (s : Bool × Nat)
    (h : clockStep now d true lastBeat b = some (e, s)) : e = .beat := by
  cases d with
  | some dd => exact clockStep_deadline_once now dd lastBeat b e s h
  | none =>
    unfold clockStep at h
    by_cases hb : now - lastBeat ≥ b <;> simp [hb] at h
    exact h.1.symm

/-- The deadline is raised once: after it fired no look raises it again. -/
theorem worldStep_deadline_once (s : World) (g : Option (Option Report × Option Json)) (now : Nat) (d : Option Nat) (b : Nat) (h : s.fired = true) :
    (worldStep s g now d b).event ≠ some .deadline := by
  unfold worldStep
  by_cases he : s.exited = true
  · simp [he]
  · cases g with
    | some p => rcases p with ⟨r, _⟩; cases r <;> simp [he, exitEvent]
    | none =>
      cases hc : clockStep now d s.fired s.lastBeat b with
      | none => simp [he]
      | some t =>
        have := clockStep_fired_not_deadline now d s.lastBeat b t.1 t.2 (by rw [← h]; exact hc)
        simp [he, this]

/-! ## The wait -/

/-- The answer of the wait after one look: `some answer` ends it, none sleeps and looks again. -/
def waitStep (ev : Option RunEvent) (exited : Bool) : Option (Option RunEvent) :=
  match ev with
  | some e => some (some e)
  | none => if exited then some none else none

theorem waitStep_event (e : RunEvent) (x : Bool) : waitStep (some e) x = some (some e) := rfl

theorem waitStep_exited : waitStep none true = some none := rfl

theorem waitStep_again : waitStep none false = none := rfl

/-- Generic monadic grace-period polling loop over `graceLook`, `graceNext`, and `hardStop`.
Each poll advances `waited` by at least 1 ms (`max pollMs 1`) so the grace always terminates. -/
def stopGraceLoopM {m : Type → Type} [Monad m] (killAfterMs pollMs : Nat)
    (tryWait : m Bool) (sleep : m Unit) (waited : Nat := 0) : m Bool :=
  if _h : waited < killAfterMs then do
    if ← tryWait then pure true
    else
      sleep
      stopGraceLoopM killAfterMs pollMs tryWait sleep (graceNext waited (max pollMs 1))
  else pure false
termination_by killAfterMs - waited
decreasing_by
  simp [graceNext]; omega

/-- Generic monadic session stop: TERM, grace polling (`stopGraceLoopM`), then KILL and reap when still alive. -/
def stopSessionM {m : Type → Type} [Monad m]
    (pid : String) (killAfterMs pollMs : Nat)
    (sendKill : IO.Process.SpawnArgs → m Unit)
    (tryWait : m Bool) (sleep : m Unit) (waitReap : m Unit) : m Unit := do
  if let some args := termSpawnArgs pid then
    sendKill args
  let gone ← stopGraceLoopM killAfterMs pollMs tryWait sleep
  if let some _ := hardStop gone then
    if let some args := killNowSpawnArgs pid then
      sendKill args
    waitReap

/-- Generic monadic world-event look over `worldStep`, reading `World` and `gone` only when not exited. -/
def worldEventM {m : Type → Type} [Monad m]
    (readWorld : m World) (writeWorld : World → m Unit)
    (tryGone : m (Option (Option Report × Option Json)))
    (writeJson : Option Json → m Unit) (nowMs : m Nat)
    (deadlineMs : Option Nat) (beatMs : Nat) : m (Option RunEvent) := do
  let s ← readWorld
  let gone ← if s.exited then pure none else tryGone
  let l := worldStep s gone (← nowMs) deadlineMs beatMs
  writeWorld l.world
  if let some j := l.json then writeJson j
  pure l.event

/-- Generic monadic renew port step. -/
def renewPortM {m : Type → Type} [Monad m] {ε : Type} (doRenew : m (Except ε Bool)) : m RunEvent := do
  pure (renewEvent (← doRenew))

/-- Generic monadic stopWorker port step. -/
def stopWorkerPortM {m : Type → Type} [Monad m] (doStop : m Unit) (markExited : m Unit) : m RunEvent := do
  doStop
  markExited
  pure .workerStopped

/-- Generic monadic finish port step. -/
def finishPortM {m : Type → Type} [Monad m] {ε : Type}
    (finishBody : Report → Option Json → Nat → String)
    (r : Report) (readJson : m (Option Json)) (nowMs : m Nat) (startMs : Nat)
    (doFinish : String → m (Except ε Bool)) (onFinish : String → m Unit) : m RunEvent := do
  let body := finishBody r (← readJson) (wallSeconds (← nowMs) startMs)
  let ev := finishEvent (← doFinish body)
  onFinish body
  pure ev

/-- Generic monadic cleanup port step. -/
def cleanupPortM {m : Type → Type} [Monad m] (doCleanup : m Unit) : m RunEvent := do
  doCleanup
  pure .cleaned

/-- One step of `waitWorld`: look for a world event, then apply `waitStep` to decide whether to return `some answer` or `sleep` and continue. -/
def waitWorldStepM {m : Type → Type} [Monad m]
    (lookEvent : m (Option RunEvent)) (isExited : m Bool) (sleep : m Unit) : m (Option (Option RunEvent)) := do
  let ev ← lookEvent
  match waitStep ev (← isExited) with
  | some a => pure (some a)
  | none => sleep; pure none

/-- Generic monadic wait loop: repeatedly run `waitWorldStepM` until `waitStep` returns an answer. -/
partial def waitWorldM {m : Type → Type} [Monad m]
    (lookEvent : m (Option RunEvent)) (isExited : m Bool) (sleep : m Unit) : m (Option RunEvent) := do
  match ← waitWorldStepM lookEvent isExited sleep with
  | some a => pure a
  | none => waitWorldM lookEvent isExited sleep

theorem stopGraceLoopM_zero {m : Type → Type} [Monad m] (pollMs : Nat)
    (tryWait : m Bool) (sleep : m Unit) :
    stopGraceLoopM 0 pollMs tryWait sleep = pure false := by
  simp [stopGraceLoopM]

theorem worldEventM_exited {m : Type → Type} [Monad m] [LawfulMonad m]
    (s : World) (h : s.exited = true)
    (writeWorld : World → m Unit) (tryGone : m (Option (Option Report × Option Json)))
    (writeJson : Option Json → m Unit) (nowMs : m Nat) (deadlineMs : Option Nat) (beatMs : Nat) :
    worldEventM (pure s) writeWorld tryGone writeJson nowMs deadlineMs beatMs =
      (do let _ ← nowMs; writeWorld s; pure none) := by
  simp [worldEventM, h, worldStep]

theorem waitWorldStepM_event {m : Type → Type} [Monad m] [LawfulMonad m]
    (e : RunEvent) (isExited : m Bool) (sleep : m Unit) :
    waitWorldStepM (pure (some e)) isExited sleep = (do let _ ← isExited; pure (some (some e))) := by
  simp [waitWorldStepM, waitStep]

theorem waitWorldStepM_exited {m : Type → Type} [Monad m] [LawfulMonad m]
    (sleep : m Unit) :
    waitWorldStepM (pure none) (pure true) sleep = pure (some none) := by
  simp [waitWorldStepM, waitStep]

theorem waitWorldStepM_again {m : Type → Type} [Monad m] [LawfulMonad m]
    (sleep : m Unit) :
    waitWorldStepM (pure none) (pure false) sleep = (do sleep; pure none) := by
  simp [waitWorldStepM, waitStep]

theorem stopWorkerPortM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (doStop markExited : m Unit) :
    stopWorkerPortM doStop markExited = (do doStop; markExited; pure .workerStopped) := rfl

theorem cleanupPortM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (doCleanup : m Unit) :
    cleanupPortM doCleanup = (do doCleanup; pure .cleaned) := rfl

/-- Wrap a `RunPortsM m` so every event returned by any port is passed to `f` first, then returned unchanged. -/
def observeRunPortsM {m : Type → Type} [Monad m] (f : RunEvent → m Unit) (p : RunPortsM m) : RunPortsM m :=
  let tell (x : m RunEvent) : m RunEvent := do let e ← x; f e; pure e
  let tellO (x : m (Option RunEvent)) : m (Option RunEvent) := do let e ← x; e.forM f; pure e
  { renew := tell p.renew
    stopWorker := tell p.stopWorker
    finish := fun r => tell (p.finish r)
    cleanup := tell p.cleanup
    poll := tellO p.poll
    wait := tellO p.wait }

/-- Effect callbacks required by `portsOfM` to assemble `RunPortsM m`. -/
structure RunPortsEnv (m : Type → Type) (ε : Type) where
  doRenew : m (Except ε Bool)
  doStop : m Unit
  markExited : m Unit
  finishBody : Report → Option Json → Nat → String
  readJson : m (Option Json)
  nowMs : m Nat
  startMs : Nat
  doFinish : String → m (Except ε Bool)
  onFinish : String → m Unit
  doCleanup : m Unit
  poll : m (Option RunEvent)
  wait : m (Option RunEvent)

/-- Assemble `RunPortsM m` from typed effect callbacks. -/
def portsOfM {m : Type → Type} [Monad m] {ε : Type} (env : RunPortsEnv m ε) : RunPortsM m where
  renew := renewPortM env.doRenew
  stopWorker := stopWorkerPortM env.doStop env.markExited
  finish := fun r => finishPortM env.finishBody r env.readJson env.nowMs env.startMs env.doFinish env.onFinish
  cleanup := cleanupPortM env.doCleanup
  poll := env.poll
  wait := env.wait

/-- Supervise one run in `m` from `start` and `portsOf`, observing every event via `emitEventWith`. -/
def superviseM {m : Type → Type} [Monad m] {ε : Type}
    (refuse : m RunPhase) (start : m (RunPortsEnv m ε))
    (emitLine onEvent : RunEvent → m Unit) : m RunPhase := do
  let env ← start
  superviseRunM refuse (observeRunPortsM (emitEventWith emitLine onEvent) (portsOfM env))

theorem observeRunPortsM_renew {m : Type → Type} [Monad m] (f : RunEvent → m Unit) (p : RunPortsM m) :
    (observeRunPortsM f p).renew = (do let e ← p.renew; f e; pure e) := rfl

theorem observeRunPortsM_stopWorker {m : Type → Type} [Monad m] (f : RunEvent → m Unit) (p : RunPortsM m) :
    (observeRunPortsM f p).stopWorker = (do let e ← p.stopWorker; f e; pure e) := rfl

theorem observeRunPortsM_finish {m : Type → Type} [Monad m] (f : RunEvent → m Unit) (p : RunPortsM m) (r : Report) :
    (observeRunPortsM f p).finish r = (do let e ← p.finish r; f e; pure e) := rfl

theorem observeRunPortsM_cleanup {m : Type → Type} [Monad m] (f : RunEvent → m Unit) (p : RunPortsM m) :
    (observeRunPortsM f p).cleanup = (do let e ← p.cleanup; f e; pure e) := rfl

theorem observeRunPortsM_poll {m : Type → Type} [Monad m] (f : RunEvent → m Unit) (p : RunPortsM m) :
    (observeRunPortsM f p).poll = (do let e ← p.poll; e.forM f; pure e) := rfl

theorem observeRunPortsM_wait {m : Type → Type} [Monad m] (f : RunEvent → m Unit) (p : RunPortsM m) :
    (observeRunPortsM f p).wait = (do let e ← p.wait; e.forM f; pure e) := rfl

private theorem tellO_pure {m : Type → Type} [Monad m] [LawfulMonad m] (x : m (Option RunEvent)) :
    (do let e ← x; e.forM (fun _ => pure ()); pure e) = x := by
  have h : (fun e : Option RunEvent => (do e.forM (fun _ => pure ()); pure e)) = (pure : Option RunEvent → m (Option RunEvent)) := by
    funext e; cases e <;> simp [Option.forM]
  calc (do let e ← x; e.forM (fun _ => pure ()); pure e)
      = x >>= (fun e => (do e.forM (fun _ => pure ()); pure e)) := rfl
    _ = x >>= pure := by rw [h]
    _ = x := bind_pure x

theorem observeRunPortsM_pure {m : Type → Type} [Monad m] [LawfulMonad m]
    (p : RunPortsM m) :
    observeRunPortsM (fun _ => pure ()) p = p := by
  cases p
  simp only [observeRunPortsM]
  congr 1
  · simp
  · simp
  · funext r; simp
  · simp
  · exact tellO_pure _
  · exact tellO_pure _

theorem portsOfM_renew {m : Type → Type} [Monad m] {ε : Type} (env : RunPortsEnv m ε) :
    (portsOfM env).renew = renewPortM env.doRenew := rfl

theorem portsOfM_stopWorker {m : Type → Type} [Monad m] {ε : Type} (env : RunPortsEnv m ε) :
    (portsOfM env).stopWorker = stopWorkerPortM env.doStop env.markExited := rfl

theorem portsOfM_finish {m : Type → Type} [Monad m] {ε : Type} (env : RunPortsEnv m ε) (r : Report) :
    (portsOfM env).finish r = finishPortM env.finishBody r env.readJson env.nowMs env.startMs env.doFinish env.onFinish := rfl

theorem portsOfM_cleanup {m : Type → Type} [Monad m] {ε : Type} (env : RunPortsEnv m ε) :
    (portsOfM env).cleanup = cleanupPortM env.doCleanup := rfl

theorem portsOfM_poll {m : Type → Type} [Monad m] {ε : Type} (env : RunPortsEnv m ε) :
    (portsOfM env).poll = env.poll := rfl

theorem portsOfM_wait {m : Type → Type} [Monad m] {ε : Type} (env : RunPortsEnv m ε) :
    (portsOfM env).wait = env.wait := rfl

theorem superviseM_eq {m : Type → Type} [Monad m] {ε : Type}
    (refuse : m RunPhase) (start : m (RunPortsEnv m ε))
    (emitLine onEvent : RunEvent → m Unit) :
    superviseM refuse start emitLine onEvent =
      (do let env ← start; superviseRunM refuse (observeRunPortsM (emitEventWith emitLine onEvent) (portsOfM env))) := rfl

/-- Initial world state at worker start time `t0`: not exited, deadline not fired, last beat at `t0`. -/
def initWorld (t0 : Nat) : World := ⟨false, false, t0⟩

theorem initWorld_exited (t0 : Nat) : (initWorld t0).exited = false := rfl
theorem initWorld_fired (t0 : Nat) : (initWorld t0).fired = false := rfl
theorem initWorld_lastBeat (t0 : Nat) : (initWorld t0).lastBeat = t0 := rfl

/-- Generic monadic report-file read: decode `readOpt` via `DispatchRunRead.reportRead`. -/
def readReportM {m : Type → Type} [Monad m] (readOpt : m (Option String)) : m (Option Report × Option Json) := do
  pure (reportRead (← readOpt))

theorem readReportM_eq {m : Type → Type} [Monad m] (readOpt : m (Option String)) :
    readReportM readOpt = (do let t ← readOpt; pure (reportRead t)) := rfl

theorem readReportM_none {m : Type → Type} [Monad m] [LawfulMonad m] :
    readReportM (m := m) (pure none) = pure (none, none) := by
  simp [readReportM, reportRead]

theorem readReportM_some {m : Type → Type} [Monad m] [LawfulMonad m] (t : String) :
    readReportM (m := m) (pure (some t)) = pure (reportRead (some t)) := by
  simp [readReportM]

/-- Generic monadic worker start: remove any stale report file, spawn the session process from `spawnArgs`, read `nowMs`, and build the live state. -/
def startM {m : Type → Type} [Monad m] {C : IO.Process.StdioConfig → Type} {L : Type}
    (command : Array String) (env : Array (String × Option String)) (cwd pidFile reportFile : String)
    (removeFile : String → m Unit)
    (spawn : (sa : IO.Process.SpawnArgs) → m (C sa.toStdioConfig))
    (nowMs : m Nat)
    (mkLive : C (spawnArgs command env cwd pidFile reportFile).toStdioConfig → Nat → m L) : m L := do
  removeFile reportFile
  let child ← spawn (spawnArgs command env cwd pidFile reportFile)
  let t0 ← nowMs
  mkLive child t0

theorem startM_eq {m : Type → Type} [Monad m] {C : IO.Process.StdioConfig → Type} {L : Type}
    (command : Array String) (env : Array (String × Option String)) (cwd pidFile reportFile : String)
    (removeFile : String → m Unit) (spawn : (sa : IO.Process.SpawnArgs) → m (C sa.toStdioConfig))
    (nowMs : m Nat) (mkLive : C (spawnArgs command env cwd pidFile reportFile).toStdioConfig → Nat → m L) :
    startM command env cwd pidFile reportFile removeFile spawn nowMs mkLive =
      (do removeFile reportFile
          let child ← spawn (spawnArgs command env cwd pidFile reportFile)
          let t0 ← nowMs
          mkLive child t0) := rfl

theorem startM_pure {m : Type → Type} [Monad m] [LawfulMonad m] {C : IO.Process.StdioConfig → Type} {L : Type}
    (command : Array String) (env : Array (String × Option String)) (cwd pidFile reportFile : String)
    (spawn : (sa : IO.Process.SpawnArgs) → m (C sa.toStdioConfig))
    (c : C (spawnArgs command env cwd pidFile reportFile).toStdioConfig) (t0 : Nat)
    (hspawn : spawn (spawnArgs command env cwd pidFile reportFile) = pure c)
    (mkLive : C (spawnArgs command env cwd pidFile reportFile).toStdioConfig → Nat → m L) :
    startM command env cwd pidFile reportFile (fun _ => pure ()) spawn (pure t0) mkLive =
      mkLive c t0 := by
  simp [startM, hspawn]

/-- Generic monadic non-beat `RunEvent` line emission: skip `.beat` without reading the clock, otherwise format via `runEventLine` at `nowMs` and emit via `say`. -/
def emitRunEventLineM {m : Type → Type} [Monad m]
    (say : String → m Unit) (nowMs : m Nat) (queue : String) (msg gen : Nat) : RunEvent → m Unit
  | .beat => pure ()
  | e => do emitRunEventLineWith say (← nowMs) queue msg gen e

theorem emitRunEventLineM_beat {m : Type → Type} [Monad m]
    (say : String → m Unit) (nowMs : m Nat) (queue : String) (msg gen : Nat) :
    emitRunEventLineM say nowMs queue msg gen .beat = pure () := rfl

theorem emitRunEventLineM_nonBeat {m : Type → Type} [Monad m]
    (say : String → m Unit) (nowMs : m Nat) (queue : String) (msg gen : Nat)
    {e : RunEvent} (h : e ≠ .beat) :
    emitRunEventLineM say nowMs queue msg gen e =
      (do emitRunEventLineWith say (← nowMs) queue msg gen e) := by
  cases e <;> simp_all [emitRunEventLineM]


/-- Catch wrapper for file removal: invokes `removeFile ⟨f⟩` and ignores any thrown exception. -/
def tryRemoveFileM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (removeFile : System.FilePath → m Unit) (f : String) : m Unit :=
  try removeFile ⟨f⟩ catch _ => pure ()

/-- Catch wrapper for file reading: invokes `readFile ⟨f⟩`, returning `some` contents or `none` on any thrown exception. -/
def tryReadFileM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String) (f : String) : m (Option String) :=
  try pure (some (← readFile ⟨f⟩)) catch _ => pure none

/-- Generic monadic report-file read with exception catching: reads `file` via `tryReadFileM` and decodes with `reportRead`. -/
def readReportFromM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String) (file : String) : m (Option Report × Option Json) :=
  readReportM (tryReadFileM readFile file)

/-- Generic live worker state parameterized by child handle `C` and mutable cell `R`. -/
structure LiveState (C : Type) (R : Type → Type) where
  child : C
  lastBeat : R Nat
  startMs : Nat
  lastJson : R (Option Json)
  exited : R Bool
  deadlineFired : R Bool

/-- Initialize `LiveState` from a spawned child and start time `t0` using `mkRef`. -/
def mkLiveStateM {m : Type → Type} [Monad m] {C : Type} {R : Type → Type}
    (mkRef : ∀ {α : Type}, α → m (R α)) (child : C) (t0 : Nat) : m (LiveState C R) := do
  pure
    { child
      lastBeat := ← mkRef t0
      startMs := t0
      lastJson := ← mkRef none
      exited := ← mkRef false
      deadlineFired := ← mkRef false }

/-- Generic monadic worker start with catch-wrapped stale-report removal and `LiveState` initialization. -/
def startLiveM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type}
    (command : Array String) (env : Array (String × Option String)) (cwd pidFile reportFile : String)
    (removeFile : System.FilePath → m Unit)
    (spawn : (sa : IO.Process.SpawnArgs) → m (C sa.toStdioConfig))
    (nowMs : m Nat)
    (mkRef : ∀ {α : Type}, α → m (R α)) :
    m (LiveState (C (spawnArgs command env cwd pidFile reportFile).toStdioConfig) R) :=
  startM command env cwd pidFile reportFile
    (tryRemoveFileM removeFile) spawn nowMs (mkLiveStateM mkRef)

/-- Generic monadic session stop over a child handle `C`: TERM, grace polling, then KILL and reap if still alive. -/
def stopChildSessionM {m : Type → Type} [Monad m] {C O E : Type}
    (childPid : C → String)
    (runOutput : IO.Process.SpawnArgs → m O)
    (tryWait : C → m (Option E))
    (sleep : UInt32 → m Unit)
    (waitChild : C → m E)
    (child : C) (killAfterMs pollMs : Nat) : m Unit :=
  stopSessionM (pidOf (childPid child)) killAfterMs pollMs
    (fun sa => do let _ ← runOutput sa)
    (do pure (← tryWait child).isSome)
    (sleep pollMs.toUInt32)
    (do let _ ← waitChild child)

/-- Read `World` from `LiveState` cells via `getRef`. -/
def readWorldRefsM {m : Type → Type} [Monad m] {C : Type} {R : Type → Type}
    (getRef : ∀ {α : Type}, R α → m α) (w : LiveState C R) : m World := do
  pure ⟨← getRef w.exited, ← getRef w.deadlineFired, ← getRef w.lastBeat⟩

/-- Write `World` into `LiveState` cells via `setRef`. -/
def writeWorldRefsM {m : Type → Type} [Monad m] {C : Type} {R : Type → Type}
    (setRef : ∀ {α : Type}, R α → α → m Unit) (w : LiveState C R) (s : World) : m Unit := do
  setRef w.exited s.exited
  setRef w.deadlineFired s.fired
  setRef w.lastBeat s.lastBeat

/-- Poll `tryWait child`; if exited, read and decode `reportFile` via `readRep`. -/
def tryGoneChildM {m : Type → Type} [Monad m] {C E : Type}
    (tryWait : C → m (Option E)) (readRep : String → m (Option Report × Option Json))
    (child : C) (reportFile : String) : m (Option (Option Report × Option Json)) := do
  match ← tryWait child with
  | some _ => pure (some (← readRep reportFile))
  | none => pure none

/-- Generic monadic world-event poll over `LiveState`: reads/writes `World` and `lastJson` cells and polls child exit + report file. -/
def worldEventLiveM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] {C E : Type} {R : Type → Type}
    (getRef : ∀ {α : Type}, R α → m α)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (tryWait : C → m (Option E))
    (readFile : System.FilePath → m String)
    (nowMs : m Nat)
    (w : LiveState C R) (reportFile : String) (deadlineMs : Option Nat) (beatMs : Nat) : m (Option RunEvent) :=
  worldEventM
    (readWorldRefsM getRef w)
    (writeWorldRefsM setRef w)
    (tryGoneChildM tryWait (readReportFromM readFile) w.child reportFile)
    (setRef w.lastJson)
    nowMs deadlineMs beatMs

/-- Generic monadic wait over `LiveState`: repeatedly polls `lookEvent` until an event arrives or `w.exited` is true. -/
def waitWorldLiveM {m : Type → Type} [Monad m] {C : Type} {R : Type → Type}
    (lookEvent : m (Option RunEvent))
    (getRef : ∀ {α : Type}, R α → m α)
    (sleep : UInt32 → m Unit)
    (w : LiveState C R) (pollMs : Nat) : m (Option RunEvent) :=
  waitWorldM lookEvent (getRef w.exited) (sleep pollMs.toUInt32)

/-- `tryRemoveFileM` returns `()` when `removeFile` succeeds under `Except`. -/
theorem tryRemoveFileM_ok {ε : Type} (removeFile : System.FilePath → Except ε Unit) (f : String)
    (h : removeFile ⟨f⟩ = .ok ()) :
    tryRemoveFileM removeFile f = .ok () := by
  simp [tryRemoveFileM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]

/-- `tryRemoveFileM` swallows any exception thrown by `removeFile` under `Except`. -/
theorem tryRemoveFileM_catch {ε : Type} (removeFile : System.FilePath → Except ε Unit) (f : String) (e : ε)
    (h : removeFile ⟨f⟩ = .error e) :
    tryRemoveFileM removeFile f = .ok () := by
  simp [tryRemoveFileM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `tryReadFileM` returns `some s` when `readFile` succeeds under `Except`. -/
theorem tryReadFileM_ok {ε : Type} (readFile : System.FilePath → Except ε String) (f s : String)
    (h : readFile ⟨f⟩ = .ok s) :
    tryReadFileM readFile f = .ok (some s) := by
  simp [tryReadFileM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `tryReadFileM` returns `none` when `readFile` throws under `Except`. -/
theorem tryReadFileM_catch {ε : Type} (readFile : System.FilePath → Except ε String) (f : String) (e : ε)
    (h : readFile ⟨f⟩ = .error e) :
    tryReadFileM readFile f = .ok none := by
  simp [tryReadFileM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `readReportFromM` returns `(none, none)` when `readFile` throws under `Except`. -/
theorem readReportFromM_catch {ε : Type} (readFile : System.FilePath → Except ε String) (file : String) (e : ε)
    (h : readFile ⟨file⟩ = .error e) :
    readReportFromM readFile file = .ok (none, none) := by
  simp [readReportFromM, tryReadFileM_catch readFile file e h, readReportM, reportRead]; rfl

/-- `readReportFromM` decodes via `reportRead (some s)` when `readFile` succeeds under `Except`. -/
theorem readReportFromM_ok {ε : Type} (readFile : System.FilePath → Except ε String) (file s : String)
    (h : readFile ⟨file⟩ = .ok s) :
    readReportFromM readFile file = .ok (reportRead (some s)) := by
  simp [readReportFromM, tryReadFileM_ok readFile file s h, readReportM]; rfl

/-- `mkLiveStateM` initializes `startMs` to `t0` and invokes `mkRef` on `t0`, `none`, `false`, `false`. -/
theorem mkLiveStateM_eq {m : Type → Type} [Monad m] {C : Type} {R : Type → Type}
    (mkRef : ∀ {α : Type}, α → m (R α)) (child : C) (t0 : Nat) :
    mkLiveStateM mkRef child t0 = (do
      pure
        { child
          lastBeat := ← mkRef t0
          startMs := t0
          lastJson := ← mkRef none
          exited := ← mkRef false
          deadlineFired := ← mkRef false }) := rfl

/-- `startLiveM` unfolds to `startM` with `tryRemoveFileM` and `mkLiveStateM`. -/
theorem startLiveM_eq {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type}
    (command : Array String) (env : Array (String × Option String)) (cwd pidFile reportFile : String)
    (removeFile : System.FilePath → m Unit) (spawn : (sa : IO.Process.SpawnArgs) → m (C sa.toStdioConfig))
    (nowMs : m Nat) (mkRef : ∀ {α : Type}, α → m (R α)) :
    startLiveM command env cwd pidFile reportFile removeFile spawn nowMs mkRef =
      startM command env cwd pidFile reportFile (tryRemoveFileM removeFile) spawn nowMs (mkLiveStateM mkRef) := rfl

/-- `stopChildSessionM` delegates to `stopSessionM` with `pidOf (childPid child)`. -/
theorem stopChildSessionM_eq {m : Type → Type} [Monad m] {C O E : Type}
    (childPid : C → String) (runOutput : IO.Process.SpawnArgs → m O)
    (tryWait : C → m (Option E)) (sleep : UInt32 → m Unit) (waitChild : C → m E)
    (child : C) (killAfterMs pollMs : Nat) :
    stopChildSessionM childPid runOutput tryWait sleep waitChild child killAfterMs pollMs =
      stopSessionM (pidOf (childPid child)) killAfterMs pollMs
        (fun sa => do let _ ← runOutput sa)
        (do pure (← tryWait child).isSome)
        (sleep pollMs.toUInt32)
        (do let _ ← waitChild child) := rfl

/-- `tryGoneChildM` returns `none` without reading the report file when `tryWait child` returns `none`. -/
theorem tryGoneChildM_none {m : Type → Type} [Monad m] [LawfulMonad m] {C E : Type}
    (tryWait : C → m (Option E)) (readRep : String → m (Option Report × Option Json))
    (child : C) (reportFile : String) (h : tryWait child = pure none) :
    tryGoneChildM tryWait readRep child reportFile = pure none := by
  simp [tryGoneChildM, h]

/-- `tryGoneChildM` reads the report file when `tryWait child` returns `some _`. -/
theorem tryGoneChildM_some {m : Type → Type} [Monad m] [LawfulMonad m] {C E : Type}
    (tryWait : C → m (Option E)) (readRep : String → m (Option Report × Option Json))
    (child : C) (reportFile : String) (e : E) (h : tryWait child = pure (some e)) :
    tryGoneChildM tryWait readRep child reportFile = (do let r ← readRep reportFile; pure (some r)) := by
  simp [tryGoneChildM, h]

/-- `waitWorldLiveM` delegates to `waitWorldM` with `getRef w.exited` and `sleep pollMs.toUInt32`. -/
theorem waitWorldLiveM_eq {m : Type → Type} [Monad m] {C : Type} {R : Type → Type}
    (lookEvent : m (Option RunEvent)) (getRef : ∀ {α : Type}, R α → m α)
    (sleep : UInt32 → m Unit) (w : LiveState C R) (pollMs : Nat) :
    waitWorldLiveM lookEvent getRef sleep w pollMs =
      waitWorldM lookEvent (getRef w.exited) (sleep pollMs.toUInt32) := rfl

/-- `worldEventLiveM` skips `tryWait` and `readFile` and returns `none` when `w.exited` is already `true`. -/
theorem worldEventLiveM_exited {m : Type → Type} {ε : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m]
    {C E : Type} {R : Type → Type}
    (getRef : ∀ {α : Type}, R α → m α) (setRef : ∀ {α : Type}, R α → α → m Unit)
    (tryWait : C → m (Option E)) (readFile : System.FilePath → m String) (nowMs : m Nat)
    (w : LiveState C R) (reportFile : String) (deadlineMs : Option Nat) (beatMs : Nat)
    (b0 : Nat) (f0 : Bool)
    (he : getRef w.exited = pure true) (hf : getRef w.deadlineFired = pure f0) (hb : getRef w.lastBeat = pure b0) :
    worldEventLiveM getRef setRef tryWait readFile nowMs w reportFile deadlineMs beatMs =
      (do let _ ← nowMs; writeWorldRefsM setRef w ⟨true, f0, b0⟩; pure none) := by
  have hr : readWorldRefsM getRef w = pure ⟨true, f0, b0⟩ := by
    simp [readWorldRefsM, he, hf, hb]
  simp [worldEventLiveM, hr, worldEventM_exited ⟨true, f0, b0⟩ rfl]

private def samplePortsId : RunPortsM Id :=
  { renew := .renewed, stopWorker := .workerStopped, finish := fun _ => .finished, cleanup := .cleaned, poll := none, wait := none }

example : (observeRunPortsM (m := Id) (fun _ => ()) samplePortsId).renew = .renewed := rfl
example : (observeRunPortsM (m := Id) (fun _ => ()) samplePortsId).poll = none := rfl
example : (portsOfM (m := Id) (ε := String)
    { doRenew := .ok true, doStop := (), markExited := (), finishBody := defaultFinishBody,
      readJson := none, nowMs := 1000, startMs := 0, doFinish := fun _ => .ok true,
      onFinish := fun _ => (), doCleanup := (), poll := none, wait := none }).cleanup = .cleaned := rfl

example : (worldStep ⟨false, false, 0⟩ none 1000 (some 900) 150).event = some .deadline := by decide +kernel
example : (worldStep ⟨false, true, 0⟩ none 1000 (some 900) 150).event = some .beat := by decide +kernel
example : (worldStep ⟨false, false, 0⟩ (some (none, none)) 0 none 150).event = some .workerGone := by decide +kernel
example : (worldStep ⟨true, false, 0⟩ (some (none, none)) 0 none 150).event = none := by decide +kernel
example : readReportM (m := Id) none = (none, none) := rfl
example : (readReportM (m := Id) (some "{\"outcome\":{\"outcome\":\"done\",\"citations\":[]},\"landed\":\"abc\"}")).1 =
    (reportRead (some "{\"outcome\":{\"outcome\":\"done\",\"citations\":[]},\"landed\":\"abc\"}")).1 := rfl
example : startM (m := Id) (C := fun _ => String) #["true"] #[] "/tmp" "/tmp/p" "/tmp/r"
    (fun _ => ()) (fun sa => sa.cmd) 1000 (fun cmd t0 => (cmd, initWorld t0)) =
    ("setsid", ⟨false, false, 1000⟩) := rfl
example : emitRunEventLineM (m := Id) (fun _ => ()) 1000 "pool" 7 2 .beat = () := rfl


example : tryRemoveFileM (fun _ => (Except.error "enoent" : Except String Unit)) "/tmp/x" = .ok () :=
  tryRemoveFileM_catch _ "/tmp/x" "enoent" rfl
example : tryReadFileM (fun _ => (Except.error "enoent" : Except String String)) "/tmp/x" = .ok none :=
  tryReadFileM_catch _ "/tmp/x" "enoent" rfl
example : readReportFromM (fun _ => (Except.error "enoent" : Except String String)) "/tmp/r" = .ok (none, none) :=
  readReportFromM_catch _ "/tmp/r" "enoent" rfl
example : (mkLiveStateM (m := Id) (R := fun α => α) (fun x => x) "child" 500).startMs = 500 := rfl
example : (readWorldRefsM (m := Id) (R := fun α => α) (fun x => x)
    { child := (), lastBeat := 42, startMs := 10, lastJson := none, exited := false, deadlineFired := true }) =
    ⟨false, true, 42⟩ := rfl
example : Id.run (tryGoneChildM (m := Id) (fun _ => (none : Option UInt32))
    (fun _ => (none, none)) () "/tmp/r") = none := rfl
example : Id.run (worldEventLiveM (m := ExceptT String Id) (R := fun α => α)
    (fun x => pure x) (fun _ _ => pure ())
    (fun _ => pure (none : Option UInt32)) (fun _ => throw "no") (pure 1000)
    { child := (), lastBeat := 0, startMs := 0, lastJson := none, exited := true, deadlineFired := false }
    "/tmp/r" none 150) = .ok none := rfl



/-- Read current epoch milliseconds from a `Std.Time.Timestamp` clock action `now`. -/
def nowMsM {m : Type → Type} [Functor m] (now : m Std.Time.Timestamp) : m Nat :=
  (fun t => t.toMillisecondsSinceUnixEpoch.val.toNat) <$> now

/-- Pure `Std.Time.Timestamp` to epoch milliseconds conversion. -/
theorem nowMsM_pure (t : Std.Time.Timestamp) :
    nowMsM (m := Id) t = t.toMillisecondsSinceUnixEpoch.val.toNat := rfl

theorem nowMsM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (now : m Std.Time.Timestamp) (t : Std.Time.Timestamp) (h : now = pure t) :
    nowMsM now = pure t.toMillisecondsSinceUnixEpoch.val.toNat := by
  simp [nowMsM, h]

/-- Assemble `RunPortsEnv m ε` from a `LiveState C R` and typed port callbacks without wrapper lambdas in `impl/`. -/
def mkRunPortsEnvM {m : Type → Type} [Monad m] {ε C : Type} {R : Type → Type}
    (getRef : ∀ {α : Type}, R α → m α)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (doRenew : m (Except ε Bool))
    (doStop : m Unit)
    (finishBody : Report → Option Json → Nat → String)
    (nowMs : m Nat)
    (doFinish : String → m (Except ε Bool))
    (onFinish : String → m Unit)
    (doCleanup : m Unit)
    (poll wait : m (Option RunEvent))
    (w : LiveState C R) : RunPortsEnv m ε where
  doRenew := doRenew
  doStop := doStop
  markExited := setRef w.exited true
  finishBody := finishBody
  readJson := getRef w.lastJson
  nowMs := nowMs
  startMs := w.startMs
  doFinish := doFinish
  onFinish := onFinish
  doCleanup := doCleanup
  poll := poll
  wait := wait

theorem mkRunPortsEnvM_markExited {m : Type → Type} [Monad m] {ε C : Type} {R : Type → Type}
    (getRef : ∀ {α : Type}, R α → m α) (setRef : ∀ {α : Type}, R α → α → m Unit)
    (doRenew : m (Except ε Bool)) (doStop : m Unit)
    (finishBody : Report → Option Json → Nat → String) (nowMs : m Nat)
    (doFinish : String → m (Except ε Bool)) (onFinish : String → m Unit)
    (doCleanup : m Unit) (poll wait : m (Option RunEvent)) (w : LiveState C R) :
    (mkRunPortsEnvM getRef setRef doRenew doStop finishBody nowMs doFinish onFinish doCleanup poll wait w).markExited =
      setRef w.exited true := rfl

theorem mkRunPortsEnvM_readJson {m : Type → Type} [Monad m] {ε C : Type} {R : Type → Type}
    (getRef : ∀ {α : Type}, R α → m α) (setRef : ∀ {α : Type}, R α → α → m Unit)
    (doRenew : m (Except ε Bool)) (doStop : m Unit)
    (finishBody : Report → Option Json → Nat → String) (nowMs : m Nat)
    (doFinish : String → m (Except ε Bool)) (onFinish : String → m Unit)
    (doCleanup : m Unit) (poll wait : m (Option RunEvent)) (w : LiveState C R) :
    (mkRunPortsEnvM getRef setRef doRenew doStop finishBody nowMs doFinish onFinish doCleanup poll wait w).readJson =
      getRef w.lastJson := rfl

theorem mkRunPortsEnvM_startMs {m : Type → Type} [Monad m] {ε C : Type} {R : Type → Type}
    (getRef : ∀ {α : Type}, R α → m α) (setRef : ∀ {α : Type}, R α → α → m Unit)
    (doRenew : m (Except ε Bool)) (doStop : m Unit)
    (finishBody : Report → Option Json → Nat → String) (nowMs : m Nat)
    (doFinish : String → m (Except ε Bool)) (onFinish : String → m Unit)
    (doCleanup : m Unit) (poll wait : m (Option RunEvent)) (w : LiveState C R) :
    (mkRunPortsEnvM getRef setRef doRenew doStop finishBody nowMs doFinish onFinish doCleanup poll wait w).startMs =
      w.startMs := rfl

/-- Supervise one run in `m` from a `start` action returning `L`, an `envOf` builder, and a multi-action refusal. -/
def superviseLiveM {m : Type → Type} [Monad m] {ε L : Type}
    (refuse : m RunPhase) (start : m L) (envOf : L → RunPortsEnv m ε)
    (emitLine onEvent : RunEvent → m Unit) : m RunPhase :=
  superviseM refuse (do pure (envOf (← start))) emitLine onEvent

theorem superviseLiveM_eq {m : Type → Type} [Monad m] [LawfulMonad m] {ε L : Type}
    (refuse : m RunPhase) (start : m L) (envOf : L → RunPortsEnv m ε)
    (emitLine onEvent : RunEvent → m Unit) :
    superviseLiveM refuse start envOf emitLine onEvent =
      (do let w ← start; superviseRunM refuse (observeRunPortsM (emitEventWith emitLine onEvent) (portsOfM (envOf w)))) := by
  simp [superviseLiveM, superviseM]

-- Non-vacuity witnesses for `nowMsM`, `mkRunPortsEnvM`, and `superviseLiveM`.
example : nowMsM (m := Id) (Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 12345) = 12345 := rfl

example :
    (mkRunPortsEnvM (m := Id) (ε := String) (R := fun α => α)
      (fun x => x) (fun _ _ => ())
      (.ok true) () defaultFinishBody 1000 (fun _ => .ok true) (fun _ => ()) () none none
      { child := (), lastBeat := 10, startMs := 77, lastJson := none, exited := false, deadlineFired := false }).startMs = 77 := rfl

example :
    superviseLiveM (m := Id) (ε := String)
      .closed () (fun _ =>
        { doRenew := .ok true, doStop := (), markExited := (), finishBody := defaultFinishBody,
          readJson := none, nowMs := 1000, startMs := 0, doFinish := fun _ => .ok true,
          onFinish := fun _ => (), doCleanup := (), poll := some .workerGone, wait := none })
      (fun _ => ()) (fun _ => ()) =
      superviseRunM (m := Id) .closed
        (observeRunPortsM (emitEventWith (fun _ => ()) (fun _ => ()))
          (portsOfM (m := Id) (ε := String)
            { doRenew := .ok true, doStop := (), markExited := (), finishBody := defaultFinishBody,
              readJson := none, nowMs := 1000, startMs := 0, doFinish := fun _ => .ok true,
              onFinish := fun _ => (), doCleanup := (), poll := some .workerGone, wait := none })) := rfl

/-- Pure IO-hook record for `DispatchRun` process, filesystem, clock, and reference operations. -/
structure DispatchHooks (m : Type → Type) (C : IO.Process.StdioConfig → Type) (R : Type → Type) (O E : Type) where
  removeFile : System.FilePath → m Unit
  spawn : (sa : IO.Process.SpawnArgs) → m (C sa.toStdioConfig)
  now : m Std.Time.Timestamp
  mkRef : ∀ {α : Type}, α → m (R α)
  getRef : ∀ {α : Type}, R α → m α
  setRef : ∀ {α : Type}, R α → α → m Unit
  readFile : System.FilePath → m String
  childPid : ∀ {cfg : IO.Process.StdioConfig}, C cfg → String
  runOutput : IO.Process.SpawnArgs → m O
  tryWait : ∀ {cfg : IO.Process.StdioConfig}, C cfg → m (Option E)
  waitChild : ∀ {cfg : IO.Process.StdioConfig}, C cfg → m E
  sleep : UInt32 → m Unit
  eprintln : String → m Unit

/-- Pure run configuration record for `DispatchRun`, decoupled from concrete queue connections. -/
structure DispatchCfg (m : Type → Type) (ε : Type) where
  renew : String → Nat → Nat → Nat → m (Except ε Bool)
  finish : String → Nat → Nat → String → m (Except ε Bool)
  queue : String
  msg : Nat
  gen : Nat
  lease : Nat
  beatMs : Nat
  pollMs : Nat
  killAfterMs : Nat
  deadlineMs : Option Nat
  command : Array String
  cwd : String
  env : Array (String × Option String)
  pidFile : String
  reportFile : String
  cleanup : m Unit
  finishBody : Report → Option Json → Nat → String
  onFinish : String → m Unit
  onEvent : RunEvent → m Unit

/-- Standard stdio configuration for a supervised worker child process. -/
abbrev workerStdio : IO.Process.StdioConfig :=
  { stdin := .null, stdout := .inherit, stderr := .inherit }

/-- Generic monadic worker start from `DispatchHooks` and `DispatchCfg`. -/
def dispatchStartM {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ) :
    m (LiveState (C (spawnArgs cfg.command cfg.env cfg.cwd cfg.pidFile cfg.reportFile).toStdioConfig) R) :=
  startLiveM cfg.command cfg.env cfg.cwd cfg.pidFile cfg.reportFile
    h.removeFile h.spawn (nowMsM h.now) h.mkRef

/-- Generic monadic session stop from `DispatchHooks` and `DispatchCfg`. -/
def dispatchStopSessionM {m : Type → Type} {εQ : Type} [Monad m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ)
    (w : LiveState (C workerStdio) R) : m Unit :=
  stopChildSessionM h.childPid h.runOutput h.tryWait h.sleep h.waitChild w.child cfg.killAfterMs cfg.pollMs

/-- Generic monadic world-event poll from `DispatchHooks` and `DispatchCfg`. -/
def dispatchWorldEventM {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ)
    (w : LiveState (C workerStdio) R) : m (Option RunEvent) :=
  worldEventLiveM h.getRef h.setRef h.tryWait h.readFile (nowMsM h.now) w cfg.reportFile cfg.deadlineMs cfg.beatMs

/-- Generic monadic wait loop from `DispatchHooks` and `DispatchCfg`. -/
def dispatchWaitWorldM {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ)
    (w : LiveState (C workerStdio) R) : m (Option RunEvent) :=
  waitWorldLiveM (dispatchWorldEventM (εEx := εEx) h cfg w) h.getRef h.sleep w cfg.pollMs

/-- Generic monadic `RunPortsEnv` assembly from `DispatchHooks` and `DispatchCfg`. -/
def dispatchEnvOfM {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ)
    (w : LiveState (C workerStdio) R) : RunPortsEnv m εQ :=
  mkRunPortsEnvM h.getRef h.setRef
    (cfg.renew cfg.queue cfg.msg cfg.gen cfg.lease)
    (dispatchStopSessionM h cfg w)
    cfg.finishBody
    (nowMsM h.now)
    (cfg.finish cfg.queue cfg.msg cfg.gen)
    cfg.onFinish
    cfg.cleanup
    (dispatchWorldEventM (εEx := εEx) h cfg w)
    (dispatchWaitWorldM (εEx := εEx) h cfg w)
    w

/-- Generic monadic non-beat `RunEvent` line emission from `DispatchHooks` and `DispatchCfg`. -/
def dispatchEmitRunEventLineM {m : Type → Type} {εQ : Type} [Monad m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ) (e : RunEvent) : m Unit :=
  emitRunEventLineM h.eprintln (nowMsM h.now) cfg.queue cfg.msg cfg.gen e

/-- Generic monadic supervision from `DispatchHooks` and `DispatchCfg`. -/
def dispatchSuperviseM {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (refuse : m RunPhase) (cfg : DispatchCfg m εQ) : m RunPhase :=
  superviseLiveM refuse
    (dispatchStartM (εEx := εEx) h cfg)
    (dispatchEnvOfM (εEx := εEx) h cfg)
    (dispatchEmitRunEventLineM h cfg)
    cfg.onEvent

theorem dispatchStartM_eq {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ) :
    dispatchStartM (εEx := εEx) h cfg =
      startLiveM cfg.command cfg.env cfg.cwd cfg.pidFile cfg.reportFile
        h.removeFile h.spawn (nowMsM h.now) h.mkRef := rfl

theorem dispatchStopSessionM_eq {m : Type → Type} {εQ : Type} [Monad m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ)
    (w : LiveState (C workerStdio) R) :
    dispatchStopSessionM h cfg w =
      stopChildSessionM h.childPid h.runOutput h.tryWait h.sleep h.waitChild w.child cfg.killAfterMs cfg.pollMs := rfl

theorem dispatchWorldEventM_exited {m : Type → Type} {εEx εQ : Type} [Monad m] [LawfulMonad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ)
    (w : LiveState (C workerStdio) R) (b0 : Nat) (f0 : Bool)
    (he : h.getRef w.exited = pure true) (hf : h.getRef w.deadlineFired = pure f0) (hb : h.getRef w.lastBeat = pure b0) :
    dispatchWorldEventM (εEx := εEx) h cfg w =
      (do let _ ← nowMsM h.now; writeWorldRefsM h.setRef w ⟨true, f0, b0⟩; pure none) :=
  worldEventLiveM_exited h.getRef h.setRef h.tryWait h.readFile (nowMsM h.now) w cfg.reportFile cfg.deadlineMs cfg.beatMs b0 f0 he hf hb

theorem dispatchWaitWorldM_eq {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ)
    (w : LiveState (C workerStdio) R) :
    dispatchWaitWorldM (εEx := εEx) h cfg w =
      waitWorldLiveM (dispatchWorldEventM (εEx := εEx) h cfg w) h.getRef h.sleep w cfg.pollMs := rfl

theorem dispatchEnvOfM_markExited {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ)
    (w : LiveState (C workerStdio) R) :
    (dispatchEnvOfM (εEx := εEx) h cfg w).markExited = h.setRef w.exited true := rfl

theorem dispatchEmitRunEventLineM_beat {m : Type → Type} {εQ : Type} [Monad m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (cfg : DispatchCfg m εQ) :
    dispatchEmitRunEventLineM h cfg .beat = pure () := rfl

theorem dispatchSuperviseM_eq {m : Type → Type} {εEx εQ : Type} [Monad m] [LawfulMonad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (refuse : m RunPhase) (cfg : DispatchCfg m εQ) :
    dispatchSuperviseM (εEx := εEx) h refuse cfg =
      (do
        let w ← dispatchStartM (εEx := εEx) h cfg
        superviseRunM refuse (observeRunPortsM (emitEventWith (dispatchEmitRunEventLineM h cfg) cfg.onEvent) (portsOfM (dispatchEnvOfM (εEx := εEx) h cfg w)))) :=
  superviseLiveM_eq refuse (dispatchStartM (εEx := εEx) h cfg) (dispatchEnvOfM (εEx := εEx) h cfg) (dispatchEmitRunEventLineM h cfg) cfg.onEvent

-- Non-vacuity witnesses for `DispatchHooks`, `DispatchCfg`, and the `dispatch*M` bindings.
private def sampleHooksId : DispatchHooks (ExceptT String Id) (fun _ => String) (fun α => α) Unit UInt32 where
  removeFile := fun _ => pure ()
  spawn := fun sa => pure sa.cmd
  now := pure (Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 1000)
  mkRef := fun x => pure x
  getRef := fun x => pure x
  setRef := fun _ _ => pure ()
  readFile := fun _ => throw "enoent"
  childPid := fun c => c
  runOutput := fun _ => pure ()
  tryWait := fun _ => pure none
  waitChild := fun _ => pure 0
  sleep := fun _ => pure ()
  eprintln := fun _ => pure ()

private def sampleCfgId : DispatchCfg (ExceptT String Id) String where
  renew := fun _ _ _ _ => pure (.ok true)
  finish := fun _ _ _ _ => pure (.ok true)
  queue := "pool"
  msg := 7
  gen := 2
  lease := 120
  beatMs := 150
  pollMs := 20
  killAfterMs := 2000
  deadlineMs := none
  command := #["true"]
  cwd := "/tmp"
  env := #[]
  pidFile := "/tmp/p"
  reportFile := "/tmp/r"
  cleanup := pure ()
  finishBody := defaultFinishBody
  onFinish := fun _ => pure ()
  onEvent := fun _ => pure ()

example :
    (dispatchStartM (m := ExceptT String Id) sampleHooksId sampleCfgId).run.map (·.startMs) = Except.ok 1000 := rfl

example :
    (dispatchWorldEventM (m := ExceptT String Id) sampleHooksId sampleCfgId
      { child := "1", lastBeat := 0, startMs := 0, lastJson := none, exited := true, deadlineFired := false }).run =
      Except.ok none := rfl

example :
    (dispatchEmitRunEventLineM (m := ExceptT String Id) sampleHooksId sampleCfgId .beat).run = Except.ok () := rfl

/-- Generic `DispatchHooks` builder from individual primitive callbacks, keeping record assembly in spec. -/
def mkDispatchHooks {m : Type → Type} {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (removeFile : System.FilePath → m Unit)
    (spawn : (sa : IO.Process.SpawnArgs) → m (C sa.toStdioConfig))
    (now : m Std.Time.Timestamp)
    (mkRef : ∀ {α : Type}, α → m (R α))
    (getRef : ∀ {α : Type}, R α → m α)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (readFile : System.FilePath → m String)
    (childPid : ∀ {cfg : IO.Process.StdioConfig}, C cfg → String)
    (runOutput : IO.Process.SpawnArgs → m O)
    (tryWait : ∀ {cfg : IO.Process.StdioConfig}, C cfg → m (Option E))
    (waitChild : ∀ {cfg : IO.Process.StdioConfig}, C cfg → m E)
    (sleep : UInt32 → m Unit)
    (eprintln : String → m Unit) : DispatchHooks m C R O E where
  removeFile := removeFile
  spawn := spawn
  now := now
  mkRef := mkRef
  getRef := getRef
  setRef := setRef
  readFile := readFile
  childPid := childPid
  runOutput := runOutput
  tryWait := tryWait
  waitChild := waitChild
  sleep := sleep
  eprintln := eprintln

/-- Generic `DispatchCfg` builder from individual fields and queue callbacks, keeping config assembly in spec. -/
def mkDispatchCfg {m : Type → Type} {ε : Type}
    (renew : String → Nat → Nat → Nat → m (Except ε Bool))
    (finish : String → Nat → Nat → String → m (Except ε Bool))
    (queue : String)
    (msg gen lease beatMs pollMs killAfterMs : Nat)
    (deadlineMs : Option Nat)
    (command : Array String)
    (cwd : String)
    (env : Array (String × Option String))
    (pidFile reportFile : String)
    (cleanup : m Unit)
    (finishBody : Report → Option Json → Nat → String)
    (onFinish : String → m Unit)
    (onEvent : RunEvent → m Unit) : DispatchCfg m ε where
  renew := renew
  finish := finish
  queue := queue
  msg := msg
  gen := gen
  lease := lease
  beatMs := beatMs
  pollMs := pollMs
  killAfterMs := killAfterMs
  deadlineMs := deadlineMs
  command := command
  cwd := cwd
  env := env
  pidFile := pidFile
  reportFile := reportFile
  cleanup := cleanup
  finishBody := finishBody
  onFinish := onFinish
  onEvent := onEvent

/-- Supervise one run from raw `DispatchHooks` + `DispatchCfg` and a multi-action refusal, delegating to `dispatchSuperviseM`. -/
def superviseWithHooksM {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (throwUserError : String → m RunPhase) (cfg : DispatchCfg m εQ) : m RunPhase :=
  dispatchSuperviseM (εEx := εEx) h (throwUserError "the run asked for more than one action at once") cfg

theorem mkDispatchHooks_removeFile {m : Type → Type} {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (removeFile : System.FilePath → m Unit)
    (spawn : (sa : IO.Process.SpawnArgs) → m (C sa.toStdioConfig))
    (now : m Std.Time.Timestamp)
    (mkRef : ∀ {α : Type}, α → m (R α))
    (getRef : ∀ {α : Type}, R α → m α)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (readFile : System.FilePath → m String)
    (childPid : ∀ {cfg : IO.Process.StdioConfig}, C cfg → String)
    (runOutput : IO.Process.SpawnArgs → m O)
    (tryWait : ∀ {cfg : IO.Process.StdioConfig}, C cfg → m (Option E))
    (waitChild : ∀ {cfg : IO.Process.StdioConfig}, C cfg → m E)
    (sleep : UInt32 → m Unit)
    (eprintln : String → m Unit) :
    (mkDispatchHooks removeFile spawn now mkRef getRef setRef readFile childPid runOutput tryWait waitChild sleep eprintln).removeFile =
      removeFile := rfl

theorem mkDispatchHooks_eprintln {m : Type → Type} {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (removeFile : System.FilePath → m Unit)
    (spawn : (sa : IO.Process.SpawnArgs) → m (C sa.toStdioConfig))
    (now : m Std.Time.Timestamp)
    (mkRef : ∀ {α : Type}, α → m (R α))
    (getRef : ∀ {α : Type}, R α → m α)
    (setRef : ∀ {α : Type}, R α → α → m Unit)
    (readFile : System.FilePath → m String)
    (childPid : ∀ {cfg : IO.Process.StdioConfig}, C cfg → String)
    (runOutput : IO.Process.SpawnArgs → m O)
    (tryWait : ∀ {cfg : IO.Process.StdioConfig}, C cfg → m (Option E))
    (waitChild : ∀ {cfg : IO.Process.StdioConfig}, C cfg → m E)
    (sleep : UInt32 → m Unit)
    (eprintln : String → m Unit) :
    (mkDispatchHooks removeFile spawn now mkRef getRef setRef readFile childPid runOutput tryWait waitChild sleep eprintln).eprintln =
      eprintln := rfl

theorem mkDispatchCfg_queue {m : Type → Type} {ε : Type}
    (renew : String → Nat → Nat → Nat → m (Except ε Bool))
    (finish : String → Nat → Nat → String → m (Except ε Bool))
    (queue : String) (msg gen lease beatMs pollMs killAfterMs : Nat) (deadlineMs : Option Nat)
    (command : Array String) (cwd : String) (env : Array (String × Option String))
    (pidFile reportFile : String) (cleanup : m Unit)
    (finishBody : Report → Option Json → Nat → String)
    (onFinish : String → m Unit) (onEvent : RunEvent → m Unit) :
    (mkDispatchCfg renew finish queue msg gen lease beatMs pollMs killAfterMs deadlineMs
      command cwd env pidFile reportFile cleanup finishBody onFinish onEvent).queue = queue := rfl

theorem mkDispatchCfg_pollMs {m : Type → Type} {ε : Type}
    (renew : String → Nat → Nat → Nat → m (Except ε Bool))
    (finish : String → Nat → Nat → String → m (Except ε Bool))
    (queue : String) (msg gen lease beatMs pollMs killAfterMs : Nat) (deadlineMs : Option Nat)
    (command : Array String) (cwd : String) (env : Array (String × Option String))
    (pidFile reportFile : String) (cleanup : m Unit)
    (finishBody : Report → Option Json → Nat → String)
    (onFinish : String → m Unit) (onEvent : RunEvent → m Unit) :
    (mkDispatchCfg renew finish queue msg gen lease beatMs pollMs killAfterMs deadlineMs
      command cwd env pidFile reportFile cleanup finishBody onFinish onEvent).pollMs = pollMs := rfl

theorem superviseWithHooksM_eq {m : Type → Type} {εEx εQ : Type} [Monad m] [LawfulMonad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (throwUserError : String → m RunPhase) (cfg : DispatchCfg m εQ) :
    superviseWithHooksM (εEx := εEx) h throwUserError cfg =
      (do
        let w ← dispatchStartM (εEx := εEx) h cfg
        superviseRunM (throwUserError "the run asked for more than one action at once")
          (observeRunPortsM (emitEventWith (dispatchEmitRunEventLineM h cfg) cfg.onEvent)
            (portsOfM (dispatchEnvOfM (εEx := εEx) h cfg w)))) :=
  dispatchSuperviseM_eq h (throwUserError "the run asked for more than one action at once") cfg

-- Non-vacuity witnesses for `mkDispatchHooks`, `mkDispatchCfg`, and `superviseWithHooksM`.
private def sampleMkHooksId :
    DispatchHooks (ExceptT String Id) (fun _ => String) (fun α => α) Unit UInt32 :=
  mkDispatchHooks
    (fun _ => pure ()) (fun sa => pure sa.cmd)
    (pure (Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 1000))
    (fun x => pure x) (fun x => pure x) (fun _ _ => pure ())
    (fun _ => throw "enoent") (fun c => c) (fun _ => pure ())
    (fun _ => pure none) (fun _ => pure 0) (fun _ => pure ()) (fun _ => pure ())

private def sampleMkCfgId : DispatchCfg (ExceptT String Id) String :=
  mkDispatchCfg
    (fun _ _ _ _ => pure (.ok true)) (fun _ _ _ _ => pure (.ok true))
    "pool" 7 2 120 150 20 2000 none #["true"] "/tmp" #[] "/tmp/p" "/tmp/r"
    (pure ()) defaultFinishBody (fun _ => pure ()) (fun _ => pure ())

example :
    (dispatchStartM (m := ExceptT String Id) sampleMkHooksId sampleMkCfgId).run.map (·.startMs) = Except.ok 1000 := rfl

example :
    (superviseWithHooksM (m := ExceptT String Id)
      { sampleMkHooksId with tryWait := fun _ => pure (some 0) }
      (fun msg => throw msg)
      sampleMkCfgId) =
      dispatchSuperviseM (m := ExceptT String Id)
        { sampleMkHooksId with tryWait := fun _ => pure (some 0) }
        (throw "the run asked for more than one action at once")
        sampleMkCfgId := rfl

/-- Concrete `IO` binding of `DispatchHooks` over `IO.FS`, `IO.Process`, `Std.Time.Timestamp.now`, `IO.Ref`, and `IO.eprintln`. -/
def ioDispatchHooks : DispatchHooks IO IO.Process.Child IO.Ref IO.Process.Output UInt32 :=
  mkDispatchHooks
    IO.FS.removeFile
    IO.Process.spawn
    Std.Time.Timestamp.now
    (fun a => IO.mkRef a)
    ST.Ref.get
    ST.Ref.set
    IO.FS.readFile
    (fun c => toString c.pid)
    IO.Process.output
    IO.Process.Child.tryWait
    IO.Process.Child.wait
    (fun ms => IO.sleep ms)
    IO.eprintln

/-- `IO` clock helper reading current epoch milliseconds via `Std.Time.Timestamp.now`. -/
def ioNowMs : IO Nat := nowMsM Std.Time.Timestamp.now

/-- `IO` report-file reader decoding via `readReportFromM IO.FS.readFile`. -/
def ioReadReport (file : String) : IO (Option Report × Option Json) :=
  readReportFromM IO.FS.readFile file

/-- `IO` worker start using `ioDispatchHooks` and a `DispatchCfg IO ε`. -/
def ioDispatchStart {ε : Type} (cfg : DispatchCfg IO ε) :
    IO (LiveState (IO.Process.Child (spawnArgs cfg.command cfg.env cfg.cwd cfg.pidFile cfg.reportFile).toStdioConfig) IO.Ref) :=
  dispatchStartM ioDispatchHooks cfg

/-- `IO` session stop using `ioDispatchHooks` and a `DispatchCfg IO ε`. -/
def ioDispatchStopSession {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) : IO Unit :=
  dispatchStopSessionM ioDispatchHooks cfg w

/-- `IO` world-event poll using `ioDispatchHooks` and a `DispatchCfg IO ε`. -/
def ioDispatchWorldEvent {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) : IO (Option RunEvent) :=
  dispatchWorldEventM ioDispatchHooks cfg w

/-- `IO` wait loop using `ioDispatchHooks` and a `DispatchCfg IO ε`. -/
def ioDispatchWaitWorld {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) : IO (Option RunEvent) :=
  dispatchWaitWorldM ioDispatchHooks cfg w

/-- `IO` `RunPortsEnv` assembly using `ioDispatchHooks` and a `DispatchCfg IO ε`. -/
def ioDispatchEnvOf {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) : RunPortsEnv IO ε :=
  dispatchEnvOfM ioDispatchHooks cfg w

/-- `IO` `RunPortsM IO` assembly from `ioDispatchHooks` and a `DispatchCfg IO ε`. -/
def ioDispatchPortsOf {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) : RunPortsM IO :=
  portsOfM (ioDispatchEnvOf cfg w)

/-- `IO` non-beat `RunEvent` line emission using `ioDispatchHooks` and a `DispatchCfg IO ε`. -/
def ioDispatchEmitRunEventLine {ε : Type} (cfg : DispatchCfg IO ε) (e : RunEvent) : IO Unit :=
  dispatchEmitRunEventLineM ioDispatchHooks cfg e

/-- `IO` run supervision using `ioDispatchHooks`, `IO.userError` on multi-action refusal, and a `DispatchCfg IO ε`. -/
def ioDispatchSupervise {ε : Type} (cfg : DispatchCfg IO ε) : IO RunPhase :=
  superviseWithHooksM ioDispatchHooks (fun msg => throw (IO.userError msg)) cfg

theorem ioDispatchHooks_removeFile :
    ioDispatchHooks.removeFile = IO.FS.removeFile := rfl

theorem ioDispatchHooks_eprintln :
    ioDispatchHooks.eprintln = IO.eprintln := rfl

theorem ioNowMs_eq :
    ioNowMs = nowMsM Std.Time.Timestamp.now := rfl

theorem ioReadReport_eq (file : String) :
    ioReadReport file = readReportFromM IO.FS.readFile file := rfl

theorem ioDispatchStart_eq {ε : Type} (cfg : DispatchCfg IO ε) :
    ioDispatchStart cfg = dispatchStartM ioDispatchHooks cfg := rfl

theorem ioDispatchStopSession_eq {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) :
    ioDispatchStopSession cfg w = dispatchStopSessionM ioDispatchHooks cfg w := rfl

theorem ioDispatchWorldEvent_eq {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) :
    ioDispatchWorldEvent cfg w = dispatchWorldEventM ioDispatchHooks cfg w := rfl

theorem ioDispatchWaitWorld_eq {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) :
    ioDispatchWaitWorld cfg w = dispatchWaitWorldM ioDispatchHooks cfg w := rfl

theorem ioDispatchEnvOf_eq {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) :
    ioDispatchEnvOf cfg w = dispatchEnvOfM ioDispatchHooks cfg w := rfl

theorem ioDispatchPortsOf_eq {ε : Type} (cfg : DispatchCfg IO ε)
    (w : LiveState (IO.Process.Child workerStdio) IO.Ref) :
    ioDispatchPortsOf cfg w = portsOfM (ioDispatchEnvOf cfg w) := rfl

theorem ioDispatchEmitRunEventLine_eq {ε : Type} (cfg : DispatchCfg IO ε) (e : RunEvent) :
    ioDispatchEmitRunEventLine cfg e = dispatchEmitRunEventLineM ioDispatchHooks cfg e := rfl

theorem ioDispatchEmitRunEventLine_beat {ε : Type} (cfg : DispatchCfg IO ε) :
    ioDispatchEmitRunEventLine cfg .beat = pure () := rfl

theorem ioDispatchSupervise_eq {ε : Type} (cfg : DispatchCfg IO ε) :
    ioDispatchSupervise cfg =
      superviseWithHooksM ioDispatchHooks (fun msg => throw (IO.userError msg)) cfg := rfl

-- Non-vacuity witnesses for `ioDispatchHooks` and `ioDispatch*` wrappers.
example : ioDispatchHooks.removeFile = IO.FS.removeFile ∧ ioDispatchHooks.eprintln = IO.eprintln :=
  ⟨rfl, rfl⟩

example (cfg : DispatchCfg IO String) :
    ioDispatchEmitRunEventLine cfg .beat = pure () :=
  ioDispatchEmitRunEventLine_beat cfg


/-- Build a `DispatchCfg m ε` from `DispatchRunCliRead.bindSpec` fields with `cleanup := pure ()`. -/
def mkCliDispatchCfg {m : Type → Type} [Applicative m] {ε : Type}
    (renew : String → Nat → Nat → Nat → m (Except ε Bool))
    (finish : String → Nat → Nat → String → m (Except ε Bool))
    (onEvent : RunEvent → m Unit)
    (queue : String) (msg gen lease beatMs pollMs killAfterMs : Nat) (deadlineMs : Option Nat)
    (command : Array String) (cwd : String) (env : Array (String × Option String))
    (pidFile reportFile : String)
    (finishBody : Report → Option Json → Nat → String)
    (onFinish : String → m Unit) : DispatchCfg m ε :=
  mkDispatchCfg renew finish queue msg gen lease beatMs pollMs killAfterMs deadlineMs
    command cwd env pidFile reportFile (pure ()) finishBody onFinish onEvent

/-- Generic monadic CLI runner for `lung-dispatch run SPEC.json`: reads/decodes the spec via `DispatchRunCliRead.runWithHooksM`, builds `DispatchCfg`, and supervises via `superviseWithHooksM`. -/
def dispatchRunCliM {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E)
    (throwUserError : String → m RunPhase)
    (readFile : System.FilePath → m String)
    (removeFile : System.FilePath → m Unit)
    (writeFile : String → String → m Unit)
    (fileExists : String → m Bool)
    (eprintln : String → m Unit)
    (renew : String → Nat → Nat → Nat → m (Except εQ Bool))
    (finish : String → Nat → Nat → String → m (Except εQ Bool))
    (onEvent : RunEvent → m Unit)
    (args : List String) : m UInt32 :=
  DispatchRunCliRead.runWithHooksM
    readFile removeFile writeFile fileExists eprintln
    (mkCliDispatchCfg renew finish onEvent)
    (superviseWithHooksM (εEx := εEx) h throwUserError)
    args

/-- `IO` CLI runner for `Lung.DispatchRunCli.main`, binding `ioDispatchSupervise` and `DispatchRunCliRead.ioRunWithHooks`. -/
def ioDispatchRunCli {ε : Type}
    (renew : String → Nat → Nat → Nat → IO (Except ε Bool))
    (finish : String → Nat → Nat → String → IO (Except ε Bool))
    (onEvent : RunEvent → IO Unit)
    (args : List String) : IO UInt32 :=
  DispatchRunCliRead.ioRunWithHooks
    (mkCliDispatchCfg renew finish onEvent)
    ioDispatchSupervise
    args

/-- Default no-op `onEvent` handler in spec so `impl/` needs no default-arg lambda. -/
def defaultOnEvent : RunEvent → IO Unit := fun _ => pure ()

/-- `IO` CLI runner with the default no-op `onEvent` handler (`defaultOnEvent`) in spec so `impl/` needs no default-arg lambda. -/
def ioDispatchRunCliDefault {ε : Type}
    (renew : String → Nat → Nat → Nat → IO (Except ε Bool))
    (finish : String → Nat → Nat → String → IO (Except ε Bool))
    (args : List String) : IO UInt32 :=
  ioDispatchRunCli renew finish defaultOnEvent args

theorem mkCliDispatchCfg_queue {m : Type → Type} [Applicative m] {ε : Type}
    (renew : String → Nat → Nat → Nat → m (Except ε Bool))
    (finish : String → Nat → Nat → String → m (Except ε Bool))
    (onEvent : RunEvent → m Unit)
    (queue : String) (msg gen lease beatMs pollMs killAfterMs : Nat) (deadlineMs : Option Nat)
    (command : Array String) (cwd : String) (env : Array (String × Option String))
    (pidFile reportFile : String)
    (finishBody : Report → Option Json → Nat → String)
    (onFinish : String → m Unit) :
    (mkCliDispatchCfg renew finish onEvent queue msg gen lease beatMs pollMs killAfterMs deadlineMs
      command cwd env pidFile reportFile finishBody onFinish).queue = queue := rfl

theorem dispatchRunCliM_eq {m : Type → Type} {εEx εQ : Type} [Monad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (throwUserError : String → m RunPhase)
    (readFile : System.FilePath → m String) (removeFile : System.FilePath → m Unit)
    (writeFile : String → String → m Unit) (fileExists : String → m Bool)
    (eprintln : String → m Unit)
    (renew : String → Nat → Nat → Nat → m (Except εQ Bool))
    (finish : String → Nat → Nat → String → m (Except εQ Bool))
    (onEvent : RunEvent → m Unit) (args : List String) :
    dispatchRunCliM (εEx := εEx) h throwUserError readFile removeFile writeFile fileExists eprintln renew finish onEvent args =
      DispatchRunCliRead.runWithHooksM readFile removeFile writeFile fileExists eprintln
        (mkCliDispatchCfg renew finish onEvent)
        (superviseWithHooksM (εEx := εEx) h throwUserError)
        args := rfl

theorem dispatchRunCliM_badArgs {m : Type → Type} {εEx εQ : Type} [Monad m] [LawfulMonad m] [MonadExcept εEx m]
    {C : IO.Process.StdioConfig → Type} {R : Type → Type} {O E : Type}
    (h : DispatchHooks m C R O E) (throwUserError : String → m RunPhase)
    (readFile : System.FilePath → m String) (removeFile : System.FilePath → m Unit)
    (writeFile : String → String → m Unit) (fileExists : String → m Bool)
    (eprintln : String → m Unit)
    (renew : String → Nat → Nat → Nat → m (Except εQ Bool))
    (finish : String → Nat → Nat → String → m (Except εQ Bool))
    (onEvent : RunEvent → m Unit) (args : List String)
    (hargs : DispatchRunCliRead.specPathOf args = .error DispatchRunCliRead.usage) :
    dispatchRunCliM (εEx := εEx) h throwUserError readFile removeFile writeFile fileExists eprintln renew finish onEvent args =
      (do eprintln DispatchRunCliRead.usage; pure DispatchRunCliRead.exitRefused) :=
  DispatchRunCliRead.runWithHooksM_badArgs readFile removeFile writeFile fileExists eprintln
    (mkCliDispatchCfg renew finish onEvent)
    (superviseWithHooksM (εEx := εEx) h throwUserError)
    args hargs

theorem ioDispatchRunCli_eq {ε : Type}
    (renew : String → Nat → Nat → Nat → IO (Except ε Bool))
    (finish : String → Nat → Nat → String → IO (Except ε Bool))
    (onEvent : RunEvent → IO Unit) (args : List String) :
    ioDispatchRunCli renew finish onEvent args =
      DispatchRunCliRead.ioRunWithHooks (mkCliDispatchCfg renew finish onEvent) ioDispatchSupervise args := rfl

theorem ioDispatchRunCli_badArgs {ε : Type}
    (renew : String → Nat → Nat → Nat → IO (Except ε Bool))
    (finish : String → Nat → Nat → String → IO (Except ε Bool))
    (onEvent : RunEvent → IO Unit) (args : List String)
    (hargs : DispatchRunCliRead.specPathOf args = .error DispatchRunCliRead.usage) :
    ioDispatchRunCli renew finish onEvent args =
      (do IO.eprintln DispatchRunCliRead.usage; pure DispatchRunCliRead.exitRefused) :=
  DispatchRunCliRead.ioRunWithHooks_badArgs (mkCliDispatchCfg renew finish onEvent) ioDispatchSupervise args hargs

theorem defaultOnEvent_eq (e : RunEvent) :
    defaultOnEvent e = pure () := rfl

theorem ioDispatchRunCliDefault_eq {ε : Type}
    (renew : String → Nat → Nat → Nat → IO (Except ε Bool))
    (finish : String → Nat → Nat → String → IO (Except ε Bool))
    (args : List String) :
    ioDispatchRunCliDefault renew finish args =
      ioDispatchRunCli renew finish defaultOnEvent args := rfl

theorem ioDispatchRunCliDefault_badArgs {ε : Type}
    (renew : String → Nat → Nat → Nat → IO (Except ε Bool))
    (finish : String → Nat → Nat → String → IO (Except ε Bool))
    (args : List String)
    (hargs : DispatchRunCliRead.specPathOf args = .error DispatchRunCliRead.usage) :
    ioDispatchRunCliDefault renew finish args =
      (do IO.eprintln DispatchRunCliRead.usage; pure DispatchRunCliRead.exitRefused) :=
  ioDispatchRunCli_badArgs renew finish (fun _ => pure ()) args hargs

-- Non-vacuity witnesses for `mkCliDispatchCfg`, `dispatchRunCliM`, and `ioDispatchRunCli`.
example :
    (mkCliDispatchCfg (m := ExceptT String Id) (ε := String)
      (fun _ _ _ _ => pure (.ok true)) (fun _ _ _ _ => pure (.ok true)) (fun _ => pure ())
      "pool" 7 2 120 150 20 2000 none #["true"] "/tmp" #[] "/tmp/p" "/tmp/r"
      defaultFinishBody (fun _ => pure ())).queue = "pool" := rfl

example :
    (dispatchRunCliM (m := ExceptT String Id) (εEx := String) (εQ := String)
      sampleMkHooksId (fun msg => throw msg)
      (fun _ => throw "enoent") (fun _ => pure ()) (fun _ _ => pure ()) (fun _ => pure false) (fun _ => pure ())
      (fun _ _ _ _ => pure (.ok true)) (fun _ _ _ _ => pure (.ok true)) (fun _ => pure ())
      []).run = Except.ok DispatchRunCliRead.exitRefused := by
  rw [dispatchRunCliM_badArgs _ _ _ _ _ _ _ _ _ _ [] rfl]; rfl

example :
    ioDispatchRunCli (ε := String)
      (fun _ _ _ _ => pure (.ok true)) (fun _ _ _ _ => pure (.ok true)) (fun _ => pure ()) [] =
      (do IO.eprintln DispatchRunCliRead.usage; pure DispatchRunCliRead.exitRefused) :=
  ioDispatchRunCli_badArgs _ _ _ [] rfl

example :
    ioDispatchRunCliDefault (ε := String)
      (fun _ _ _ _ => pure (.ok true)) (fun _ _ _ _ => pure (.ok true)) [] =
      (do IO.eprintln DispatchRunCliRead.usage; pure DispatchRunCliRead.exitRefused) :=
  ioDispatchRunCliDefault_badArgs _ _ [] rfl

end LungSpec.DispatchRunWorld
