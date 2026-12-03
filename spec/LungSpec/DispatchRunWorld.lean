import LungSpec.DispatchRunRead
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

example : (worldStep ⟨false, false, 0⟩ none 1000 (some 900) 150).event = some .deadline := by decide +kernel
example : (worldStep ⟨false, true, 0⟩ none 1000 (some 900) 150).event = some .beat := by decide +kernel
example : (worldStep ⟨false, false, 0⟩ (some (none, none)) 0 none 150).event = some .workerGone := by decide +kernel
example : (worldStep ⟨true, false, 0⟩ (some (none, none)) 0 none 150).event = none := by decide +kernel

end LungSpec.DispatchRunWorld
