import LeanJson.Compat
import VbmDispatcher
/-! # DispatchRunRead: what the run supervisor's ports decide, as proved functions (decision 0042, 0043; roadmap section 3, decision 0047)

`impl/Lung/DispatchRun.lean` makes the ports of `Lung.Dispatch.driveRun` real: it starts the worker, reads its report, signals it, raises the clock's events and maps the queue's answers to events. Every decision it made inline lives here as a pure
function of typed data, and the impl only reads the file, runs the process, sleeps and stores the result (`Lung.DispatchRunCheck` is the differential suite and runs unchanged against the impl).

* **The report is the file, decoded or nothing.** `reportRead` yields the typed report only when the text parses AND decodes; a missing file or bad JSON gives neither report nor JSON (`reportRead_missing`, `reportRead_noJson`), JSON that is no report keeps its JSON for the worker's numbers (`reportRead_noReport`), a report is read with its JSON (`reportRead_ok`) and never without it (`reportRead_report_json`).
* **The worker's exit is a typed event**: its report when it left one, `workerGone` otherwise (`exitEvent_some`, `exitEvent_none`).
* **The clock** (`clockStep`): the deadline fires once, when it has come and has not fired (`clockStep_deadline`, `clockStep_deadline_once`), and takes precedence over a beat due at the same instant (`clockStep_deadline_first`); with no deadline due a beat comes when a period has passed since the last (`clockStep_beat`, `clockStep_quiet`) and a beat never changes the deadline's state (`clockStep_beat_keeps`).
* **The queue's answers** map to events totally: refused is not renewed or finished, an unreachable store is neither (`renewEvent_true`, `renewEvent_false`, `renewEvent_error`, `finishEvent_true`, `finishEvent_false`, `finishEvent_error`, and `renewEvent_ne_finishEvent` that the two never share an event).
* **The worker's command line** (`spawnPlan`) carries the command, the pid file and the report file verbatim (`spawnPlan_cmd`, `spawnPlan_args_command`, `spawnPlan_pidFile`, `spawnPlan_env`); the report file is told to the worker as `LUNG_REPORT_FILE` last (`spawnPlan_env_last`).
* **The stop**: the signals are named and map to distinct flags (`Signal.flag_injective`); a pid (`pidOf`, the file's text without its blanks) that is empty signals nobody and any other signals the pid's whole session, verbatim (`killArgs_blank`, `killArgs_session`); the polite stop is TERM and the hard stop KILL (`termArgs_flag`, `killNowArgs_flag`); the run's wall seconds are the whole seconds between start and now (`wallSeconds_lt`).

Not proved: that `Json.parse` reads the file as the grammar says, that `setsid` and `kill` do what their names say, and the I/O around them (the suite runs them against fake workers). -/
namespace LungSpec.DispatchRunRead
open LeanJson.Compat VbmDispatcher VbmWork

/-! ## The report -/

private def getStr (j : Json) (k : String) : Except String String := do (← j.getObjVal? k).getStr?
private def getList (j : Json) (k : String) : Except String (List Json) := do pure (← (← j.getObjVal? k).getArr?).toList
private def getOptStr (j : Json) (k : String) : Except String (Option String) := do
  match ← j.getObjVal? k with
  | .null => pure none
  | .str s => pure (some s)
  | _ => throw s!"{k} must be a string or null"
private def strs (xs : List Json) : Except String (List String) := xs.mapM fun x => x.getStr?

private def citationOf (j : Json) : Except String Citation := do pure ⟨← getStr j "call", ← getStr j "span"⟩
private def outcomeOf (j : Json) : Except String VbmWork.Outcome := do
  let cs ← (← getList j "citations").mapM citationOf
  match ← getStr j "outcome" with
  | "done" => pure (.done cs)
  | "done_with_assumptions" => pure (.doneWithAssumptions (← strs (← getList j "assumptions")) cs)
  | "blocked" =>
    let kn ← getStr j "kind"
    match Kind.ofName kn with
    | some k => pure (.blocked k (← getStr j "reason") cs)
    | none => throw s!"{kn} names no kind"
  | "needs_clarification" => pure (.needsClarification (← getStr j "question") (← getStr j "default") cs)
  | w => throw s!"{w} names no outcome"

/-- Decode a worker `Report` from `LeanJson.Compat.Json` (matching `VbmDispatcher.Wire.reportOf`). -/
def reportOf (j : Json) : Except String Report := do
  pure ⟨← outcomeOf (← j.getObjVal? "outcome"), ← getOptStr j "landed"⟩

/-- Encode a `Citation` as `LeanJson.Compat.Json` (inverse of `citationOf`). -/
def citationJson (c : Citation) : Json :=
  Json.mkObj [("call", c.call), ("span", c.span)]

/-- Encode a `VbmWork.Outcome` as `LeanJson.Compat.Json` (inverse of `outcomeOf`). -/
def outcomeJson : VbmWork.Outcome → Json
  | .done cs => Json.mkObj [("outcome", "done"), ("citations", Json.arr (cs.map citationJson).toArray)]
  | .doneWithAssumptions as cs => Json.mkObj [("outcome", "done_with_assumptions"), ("assumptions", Json.arr (as.map Json.str).toArray), ("citations", Json.arr (cs.map citationJson).toArray)]
  | .blocked k why cs => Json.mkObj [("outcome", "blocked"), ("kind", k.name), ("reason", why), ("citations", Json.arr (cs.map citationJson).toArray)]
  | .needsClarification q d cs => Json.mkObj [("outcome", "needs_clarification"), ("question", q), ("default", d), ("citations", Json.arr (cs.map citationJson).toArray)]

/-- Encode a worker `Report` as `LeanJson.Compat.Json` (inverse of `reportOf`). -/
def reportJson (r : Report) : Json :=
  Json.mkObj [("outcome", outcomeJson r.outcome), ("landed", match r.landed with | some s => Json.str s | none => Json.null)]

/-- Default finish body: the worker's `Report` compressed as JSON. -/
def defaultFinishBody (r : Report) (_ : Option Json) (_ : Nat) : String :=
  (reportJson r).compress

/-- The report in parsed JSON, and the JSON itself (the worker's own numbers ride in it, report or not). -/
def reportOfJson (j : Json) : Option Report × Option Json :=
  ((reportOf j).toOption, some j)

/-- The typed report in a report file's text and the JSON it was read from: a missing file, or text that does not parse, is neither; JSON that is no report is no report but keeps its JSON (the worker's numbers ride in it). -/
def reportRead (text : Option String) : Option Report × Option Json :=
  match text with
  | none => (none, none)
  | some t =>
    match Json.parse t with
    | .error _ => (none, none)
    | .ok j => reportOfJson j

/-- The worker's exit as the run's event: the report it left, or gone. -/
def exitEvent : Option Report → RunEvent
  | some r => .workerReported r
  | none => .workerGone

/-! ## The clock -/

/-- One look at the clock while the worker lives: the event due, and the new state (has the deadline fired, when was the last beat). The deadline, once, comes first; then a beat when a period has passed since the last. -/
def clockStep (now : Nat) (deadline : Option Nat) (fired : Bool) (lastBeat beatMs : Nat) : Option (RunEvent × Bool × Nat) :=
  match deadline with
  | some d =>
    if now ≥ d && !fired then some (.deadline, true, lastBeat)
    else if now - lastBeat ≥ beatMs then some (.beat, fired, now) else none
  | none => if now - lastBeat ≥ beatMs then some (.beat, fired, now) else none

/-- The run's wall seconds: whole seconds from its start to now. -/
def wallSeconds (now start : Nat) : Nat := (now - start) / 1000

/-! ## The queue's answers -/

/-- A renewal's answer as an event: the store said yes, said no, or could not be asked. -/
def renewEvent {ε : Type} : Except ε Bool → RunEvent
  | .ok true => .renewed
  | .ok false => .renewRefused
  | .error _ => .renewUnreachable

/-- A finish's answer as an event. -/
def finishEvent {ε : Type} : Except ε Bool → RunEvent
  | .ok true => .finished
  | .ok false => .finishRefused
  | .error _ => .finishUnreachable

/-! ## Starting and stopping the worker -/

/-- The process to start: the program, its arguments and the environment it adds. -/
structure Plan where
  cmd : String
  args : Array String
  env : Array (String × Option String)

/-- The worker, started in a session of its own: the session leader writes its pid to the pid file, then becomes the command; the report file is told to it last as `LUNG_REPORT_FILE`. -/
def spawnPlan (command : Array String) (env : Array (String × Option String)) (pidFile reportFile : String) : Plan :=
  { cmd := "setsid", args := #["sh", "-c", "echo $$ > \"$1\"; shift; exec \"$@\"", "sh", pidFile] ++ command, env := env.push ("LUNG_REPORT_FILE", some reportFile) }

/-- The signals the supervisor sends. -/
inductive Signal where
  | term
  | kill
  deriving DecidableEq, Repr

/-- The flag `kill` takes for a signal. -/
def Signal.flag : Signal → String
  | .term => "-TERM"
  | .kill => "-KILL"

/-- The pid the session leader wrote: the file's text without its blanks. -/
def pidOf (text : String) : String := text.trimAscii.toString

/-- The `kill` arguments that signal the worker's whole session (the negated pid, as `pidOf` read it), none when the pid file holds no pid. -/
def killArgs (sig : Signal) (pid : String) : Option (Array String) :=
  if pid.isEmpty then none else some #[sig.flag, "--", s!"-{pid}"]

/-- The arguments of the polite stop, and of the hard stop after the grace. -/
def termArgs (pid : String) : Option (Array String) := killArgs .term pid
def killNowArgs (pid : String) : Option (Array String) := killArgs .kill pid

/-- Build `IO.Process.SpawnArgs` for spawning the worker from `spawnPlan`. -/
def spawnArgs (command : Array String) (env : Array (String × Option String))
    (cwd pidFile reportFile : String) : IO.Process.SpawnArgs :=
  let plan := spawnPlan command env pidFile reportFile
  { cmd := plan.cmd, args := plan.args, cwd := some cwd, env := plan.env,
    stdin := .null, stdout := .inherit, stderr := .inherit }

/-- Build `IO.Process.SpawnArgs` for `kill` with optional argument vector. -/
def killSpawnArgs (args? : Option (Array String)) : Option IO.Process.SpawnArgs :=
  args?.map fun args => { cmd := "kill", args }

/-- Build `IO.Process.SpawnArgs` for polite (`-TERM`) or hard (`-KILL`) session stop. -/
def termSpawnArgs (pid : String) : Option IO.Process.SpawnArgs :=
  killSpawnArgs (termArgs pid)
def killNowSpawnArgs (pid : String) : Option IO.Process.SpawnArgs :=
  killSpawnArgs (killNowArgs pid)

/-! ## What is proved -/

theorem reportRead_missing : reportRead none = (none, none) := rfl

theorem reportRead_noJson (t : String) (e : String) (h : Json.parse t = .error e) : reportRead (some t) = (none, none) := by
  simp [reportRead, h]

/-- Text that parses but is no report: no report, and the JSON is still carried. -/
theorem reportRead_noReport (t : String) (j : Json) (e : String) (h : Json.parse t = .ok j) (hr : reportOf j = .error e) :
    reportRead (some t) = (none, some j) := by
  simp [reportRead, reportOfJson, h, hr]; rfl

/-- A report in a file is read, with its JSON. -/
theorem reportRead_ok (t : String) (j : Json) (r : Report) (h : Json.parse t = .ok j) (hr : reportOf j = .ok r) :
    reportRead (some t) = (some r, some j) := by
  simp [reportRead, reportOfJson, h, hr]; rfl

/-- A report is never without its JSON. -/
theorem reportRead_report_json (t : Option String) (r : Report) (h : (reportRead t).1 = some r) : (reportRead t).2.isSome = true := by
  cases t with
  | none => simp [reportRead] at h
  | some t =>
    unfold reportRead at h ⊢
    cases hp : Json.parse t <;> simp [hp, reportOfJson] at h ⊢

theorem exitEvent_some (r : Report) : exitEvent (some r) = .workerReported r := rfl

theorem exitEvent_none : exitEvent none = .workerGone := rfl

/-- The deadline fires when it has come and not yet fired. -/
theorem clockStep_deadline (now d lastBeat beatMs : Nat) (h : d ≤ now) :
    clockStep now (some d) false lastBeat beatMs = some (.deadline, true, lastBeat) := by
  simp [clockStep, h]

/-- It fires once: a fired deadline gives no deadline again, whatever the clock. -/
theorem clockStep_deadline_once (now d lastBeat beatMs : Nat) (e : RunEvent) (s : Bool × Nat)
    (h : clockStep now (some d) true lastBeat beatMs = some (e, s)) : e = .beat := by
  unfold clockStep at h
  by_cases hb : now - lastBeat ≥ beatMs <;> simp [hb] at h
  exact h.1.symm

/-- The deadline takes precedence over a beat that is due at the same instant. -/
theorem clockStep_deadline_first (now d lastBeat beatMs : Nat) (h : d ≤ now) (_hb : beatMs ≤ now - lastBeat) :
    (clockStep now (some d) false lastBeat beatMs).map (·.1) = some .deadline := by
  simp [clockStep, h]

/-- A beat is due when a period has passed since the last, and the beat is stamped now. -/
theorem clockStep_beat (now lastBeat beatMs : Nat) (fired : Bool) (h : beatMs ≤ now - lastBeat) :
    clockStep now none fired lastBeat beatMs = some (.beat, fired, now) := by
  simp [clockStep, h]

/-- Within a period, and with no deadline due, nothing happens. -/
theorem clockStep_quiet (now lastBeat beatMs : Nat) (fired : Bool) (h : now - lastBeat < beatMs) :
    clockStep now none fired lastBeat beatMs = none := by
  have : ¬ now - lastBeat ≥ beatMs := by omega
  simp [clockStep, this]

/-- A beat leaves the deadline's state as it was. -/
theorem clockStep_beat_keeps (now lastBeat beatMs : Nat) (deadline : Option Nat) (fired : Bool) (s : Bool × Nat)
    (h : clockStep now deadline fired lastBeat beatMs = some (.beat, s)) : s.1 = fired := by
  unfold clockStep at h
  cases deadline with
  | none => by_cases hb : now - lastBeat ≥ beatMs <;> simp [hb] at h; rw [← h]
  | some d =>
    by_cases hd : now ≥ d && !fired <;> by_cases hb : now - lastBeat ≥ beatMs <;> simp_all
    all_goals (try rw [← h])

/-- The wall seconds are whole seconds: a run of under a second took none, and the count never exceeds the span. -/
theorem wallSeconds_lt (now start : Nat) : wallSeconds now start * 1000 ≤ now - start := by
  unfold wallSeconds; omega

/-! ## Non-beat RunEvent JSON line (telemetry N5) -/

/-- Wire name of a `RunEvent` (matching `VbmDispatcher.Wire.runEventJ`). -/
def runEventName : RunEvent → String
  | .beat => "beat"
  | .renewed => "renewed"
  | .renewRefused => "renewRefused"
  | .renewUnreachable => "renewUnreachable"
  | .workerReported _ => "workerReported"
  | .workerGone => "workerGone"
  | .workerStopped => "workerStopped"
  | .finished => "finished"
  | .finishRefused => "finishRefused"
  | .finishUnreachable => "finishUnreachable"
  | .cleaned => "cleaned"
  | .deadline => "deadline"

/-- One JSON line per non-beat `RunEvent` with delivery ids:
`{"ev":"run","t":ms,"queue":q,"msg":msg,"gen":gen,"event":name}` (and `none` for `.beat`). -/
def runEventLine (tMs : Nat) (queue : String) (msg gen : Nat) : RunEvent → Option String
  | .beat => none
  | e => some <| (Json.mkObj
      [("ev", Json.str "run"),
       ("t", (tMs : Json)),
       ("queue", Json.str queue),
       ("msg", (msg : Json)),
       ("gen", (gen : Json)),
       ("event", Json.str (runEventName e))]).compress

/-- Build a `RunEvent` emitter that passes `e` to `emit` and `onEvent` in order. -/
def emitEventWith {m : Type → Type} [Monad m] (emit onEvent : RunEvent → m Unit) (e : RunEvent) : m Unit := do
  emit e
  onEvent e

/-- Emit a `runEventLine` via `say` when `runEventLine` returns `some line`. -/
def emitRunEventLineWith {m : Type → Type} [Monad m] (say : String → m Unit)
    (tMs : Nat) (queue : String) (msg gen : Nat) (e : RunEvent) : m Unit :=
  match runEventLine tMs queue msg gen e with
  | some line => say line
  | none => pure ()

theorem runEventLine_beat (tMs : Nat) (queue : String) (msg gen : Nat) :
    runEventLine tMs queue msg gen .beat = none := rfl

theorem runEventLine_nonBeat (tMs : Nat) (queue : String) (msg gen : Nat) {e : RunEvent} (h : e ≠ .beat) :
    (runEventLine tMs queue msg gen e).isSome = true := by
  cases e <;> simp_all [runEventLine]

theorem emitRunEventLineWith_beat {m : Type → Type} [Monad m] (say : String → m Unit)
    (tMs : Nat) (queue : String) (msg gen : Nat) :
    emitRunEventLineWith say tMs queue msg gen .beat = pure () := rfl

example : (runEventLine 1000 "pool" 7 2 .renewed).isSome = true := by decide +kernel

theorem renewEvent_true {ε : Type} : renewEvent (ε := ε) (.ok true) = .renewed := rfl
theorem renewEvent_false {ε : Type} : renewEvent (ε := ε) (.ok false) = .renewRefused := rfl
theorem renewEvent_error {ε : Type} (e : ε) : renewEvent (.error e) = .renewUnreachable := rfl
theorem finishEvent_true {ε : Type} : finishEvent (ε := ε) (.ok true) = .finished := rfl
theorem finishEvent_false {ε : Type} : finishEvent (ε := ε) (.ok false) = .finishRefused := rfl
theorem finishEvent_error {ε : Type} (e : ε) : finishEvent (.error e) = .finishUnreachable := rfl

/-- A renewal's answer is never a finish's event. -/
theorem renewEvent_ne_finishEvent {ε : Type} (a b : Except ε Bool) : renewEvent a ≠ finishEvent b := by
  cases a with
  | error _ => cases b with
    | error _ => simp [renewEvent, finishEvent]
    | ok v => cases v <;> simp [renewEvent, finishEvent]
  | ok u => cases u <;> cases b with
    | error _ => simp [renewEvent, finishEvent]
    | ok v => cases v <;> simp [renewEvent, finishEvent]

theorem spawnPlan_cmd (c : Array String) (e : Array (String × Option String)) (p r : String) : (spawnPlan c e p r).cmd = "setsid" := rfl

/-- The command is the end of the arguments, verbatim. -/
theorem spawnPlan_args_command (c : Array String) (e : Array (String × Option String)) (p r : String) :
    (spawnPlan c e p r).args = #["sh", "-c", "echo $$ > \"$1\"; shift; exec \"$@\"", "sh", p] ++ c := rfl

/-- The pid file is the script's first argument, verbatim. -/
theorem spawnPlan_pidFile (c : Array String) (e : Array (String × Option String)) (p r : String) : (spawnPlan c e p r).args[4]? = some p := by
  simp [spawnPlan, Array.getElem?_append]

/-- The caller's environment is kept, in order, and the report file added after it. -/
theorem spawnPlan_env (c : Array String) (e : Array (String × Option String)) (p r : String) :
    (spawnPlan c e p r).env = e.push ("LUNG_REPORT_FILE", some r) := rfl

theorem spawnPlan_env_last (c : Array String) (e : Array (String × Option String)) (p r : String) :
    (spawnPlan c e p r).env.back? = some ("LUNG_REPORT_FILE", some r) := by
  simp [spawnPlan]

/-- The two signals have two flags. -/
theorem Signal.flag_injective : Function.Injective Signal.flag := by
  intro a b h; cases a <;> cases b <;> simp_all [Signal.flag]

/-- A pid file holding only blanks signals nobody. -/
theorem killArgs_blank (sig : Signal) (pid : String) (h : pid.isEmpty = true) : killArgs sig pid = none := by
  simp [killArgs, h]

/-- Any other pid file signals the session of the pid it holds, verbatim. -/
theorem killArgs_session (sig : Signal) (pid : String) (h : pid.isEmpty = false) : killArgs sig pid = some #[sig.flag, "--", s!"-{pid}"] := by
  simp [killArgs, h]

/-- The polite stop signals with TERM, to the pid's whole session. -/
theorem termArgs_flag (pid : String) (a : Array String) (h : termArgs pid = some a) : a[0]? = some "-TERM" := by
  unfold termArgs killArgs at h
  split at h <;> simp_all [Signal.flag]
  rw [← h]; rfl

/-- The hard stop signals with KILL. -/
theorem killNowArgs_flag (pid : String) (a : Array String) (h : killNowArgs pid = some a) : a[0]? = some "-KILL" := by
  unfold killNowArgs killArgs at h
  split at h <;> simp_all [Signal.flag]
  rw [← h]; rfl

theorem spawnArgs_cmd (c : Array String) (e : Array (String × Option String)) (cwd p r : String) :
    (spawnArgs c e cwd p r).cmd = "setsid" := rfl

theorem spawnArgs_cwd (c : Array String) (e : Array (String × Option String)) (cwd p r : String) :
    (spawnArgs c e cwd p r).cwd = some cwd := rfl

theorem termSpawnArgs_blank : termSpawnArgs "" = none := by
  simp [termSpawnArgs, killSpawnArgs, termArgs, killArgs]

theorem killNowSpawnArgs_pid (pid : String) (h : pid.isEmpty = false) :
    killNowSpawnArgs pid = some { cmd := "kill", args := #["-KILL", "--", s!"-{pid}"] } := by
  simp [killNowSpawnArgs, killSpawnArgs, killNowArgs, killArgs, Signal.flag, h]

/-- `defaultFinishBody` compresses `reportJson r`. -/
theorem defaultFinishBody_eq (r : Report) (j : Option Json) (w : Nat) :
    defaultFinishBody r j w = (reportJson r).compress := rfl

/-- `reportJson` sets the `"outcome"` field to `outcomeJson r.outcome` and `"landed"` to `r.landed`. -/
theorem reportJson_outcome (r : Report) :
    (reportJson r).getObjVal? "outcome" = .ok (outcomeJson r.outcome) := by
  simp +decide [reportJson, Json.getObjVal?, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, pure, Except.pure]

theorem reportJson_landed_none (o : VbmWork.Outcome) :
    (reportJson ⟨o, none⟩).getObjVal? "landed" = .ok .null := by
  simp +decide [reportJson, Json.getObjVal?, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, pure, Except.pure]

theorem reportJson_landed_some (o : VbmWork.Outcome) (s : String) :
    (reportJson ⟨o, some s⟩).getObjVal? "landed" = .ok (Json.str s) := by
  simp +decide [reportJson, Json.getObjVal?, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, pure, Except.pure]

/-- `citationJson` carries the citation's `call` and `span`. -/
theorem citationJson_fields (c : Citation) :
    (citationJson c).getObjVal? "call" = .ok (Json.str c.call) ∧
    (citationJson c).getObjVal? "span" = .ok (Json.str c.span) := by
  constructor <;> simp +decide [citationJson, Json.getObjVal?, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, pure, Except.pure]

/-- `outcomeJson` preserves the outcome tag for every constructor. -/
theorem outcomeJson_tag (o : VbmWork.Outcome) :
    (outcomeJson o).getObjVal? "outcome" = .ok (Json.str o.tag.name) := by
  cases o <;> simp +decide [outcomeJson, VbmWork.Outcome.tag, VbmWork.Tag.name, Json.getObjVal?, Json.mkObj, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, pure, Except.pure]

/-! ### Non-vacuity: concrete runs -/

example : (reportRead none).1 = none := by decide
example : (reportOfJson (Json.mkObj [("a", 1)])).1 = none := by decide +kernel
example : (reportOfJson (Json.mkObj [("a", 1)])).2.isSome = true := by decide +kernel
example : (reportOfJson (Json.mkObj [("outcome", Json.mkObj [("outcome", "done"), ("citations", Json.arr #[])]), ("landed", "abc1234")])).1.isSome = true := by decide +kernel

example : clockStep 1000 (some 900) false 800 150 = some (.deadline, true, 800) := by decide
example : clockStep 1000 (some 900) true 800 150 = some (.beat, true, 1000) := by decide
example : clockStep 1000 (some 1100) false 800 150 = some (.beat, false, 1000) := by decide
example : clockStep 1000 none false 900 150 = none := by decide
example : clockStep 900 (some 1000) false 800 150 = none := by decide

example : wallSeconds 5999 1000 = 4 := by decide
example : renewEvent (ε := String) (.ok false) = .renewRefused := by decide
example : finishEvent (.error "down") = .finishUnreachable := by decide
example : (spawnPlan #["sh", "-c", "true"] #[("A", some "1")] "/p" "/r").args.size = 8 := by decide
example : (spawnPlan #["x"] #[] "/p" "/r").env = #[("LUNG_REPORT_FILE", some "/r")] := by decide
example : killArgs .term "" = none := by decide +kernel
example : killArgs .kill "123" = some #["-KILL", "--", "-123"] := by decide +kernel
example : termArgs "" = none := by decide +kernel
example : killNowArgs "42" = some #["-KILL", "--", "-42"] := by decide +kernel

/-! ## A pending action survives an event the machine ignores -/

/-- The world raised an event while `acts` were pending and not yet performed. When the machine has a rule for the event, its answer replaces what was pending (a worker's report makes a pending renewal pointless). When the machine IGNORES the event (the phase stays and nothing is asked: a beat while the worker is being stopped), the pending actions STAY. Dropping them lost the stop of a worker: `clockStep` fires the deadline once, a beat followed it before the stop was performed, the machine ignored the beat, and the empty answer replaced `[stopWorker]`, so no signal was ever sent and the worker ran to its end (measured on loaded pool hosts: a 0.5 s deadline, a 6 s worker). -/
def afterWorld (s : RunPhase) (acts : List RunAction) (e : RunEvent) : RunPhase × List RunAction :=
  match Run.step s e with
  | (s', []) => if s' == s then (s, acts) else (s', [])
  | r => r

/-- An event the machine ignores leaves the pending actions where they were. -/
theorem afterWorld_ignored (s : RunPhase) (acts : List RunAction) (e : RunEvent) (h : Run.step s e = (s, [])) : afterWorld s acts e = (s, acts) := by
  unfold afterWorld; rw [h]; simp

/-- An event that makes the machine ask something is the machine's answer, as before. -/
theorem afterWorld_asks (s : RunPhase) (acts : List RunAction) (e : RunEvent) (h : (Run.step s e).2 ≠ []) : afterWorld s acts e = Run.step s e := by
  unfold afterWorld
  cases hr : Run.step s e with
  | mk s' l =>
    cases l with
    | nil => rw [hr] at h; exact absurd rfl h
    | cons a t => rfl

/-- The case that was lost: a beat while the worker is being stopped keeps the stop. -/
theorem afterWorld_beat_keeps_stop : afterWorld .stopping [.stopWorker] .beat = (.stopping, [.stopWorker]) := by decide +kernel

/-- And so does the deadline (it fires once), and a worker's late report. -/
theorem afterWorld_deadline_keeps_stop : afterWorld .stopping [.stopWorker] .deadline = (.stopping, [.stopWorker]) := by decide +kernel

/-- Non-vacuity: where the machine has a rule the answer replaces the pending action (the deadline while running stops the worker; a beat renews). -/
example : afterWorld .running [.renew] .deadline = (.stopping, [.stopWorker]) := by decide +kernel
example : afterWorld .running [.renew] .beat = (.running, [.renew]) := by decide +kernel


/-! ## Monadic orchestration of `Lung.Dispatch` -/

/-- Effect ports for driving `VbmDispatcher.Tick` in any monad `m`. -/
structure TickPortsM (m : Type → Type) where
  readHost : m TickEvent
  readQueue : m TickEvent
  claim : Pool.ItemId → m TickEvent
  /-- The tick's end, with its result: the caller starts a run for `started`. Nothing answers it. -/
  endTick : TickResult → m Unit

/-- Perform one tick action through its port in `m`. `none` for `.endTick`: nothing answers it. -/
def performTickM {m : Type → Type} [Monad m] (p : TickPortsM m) : TickAction → m (Option TickEvent)
  | .readHost => some <$> p.readHost
  | .readQueue => some <$> p.readQueue
  | .claim id => some <$> p.claim id
  | .endTick r => do p.endTick r; pure none

/-- Composable engagements, Step 5: “give eligible peers a documented fair turn”.
    A scope refusal can leave the highest priority item visible on every reread.
    Suppress only pending items already refused this tick, never the held keys or
    landed dependencies of a newer snapshot. This removes one source of blocking,
    not a proof of scheduler fairness. IDs are pgmq message numbers (`itemOf_id_keys`). -/
def remainingQueue (lost : List Pool.ItemId) (q : Pool.Queue) : Pool.Queue :=
  if lost.isEmpty then q else
    ⟨q.entries.filter fun e => !(e.state == .pending && lost.contains e.item.id)⟩

theorem remainingQueue_mem (lost : List Pool.ItemId) (q : Pool.Queue) (e : Pool.Entry) :
    e ∈ (remainingQueue lost q).entries ↔
      e ∈ q.entries ∧ (e.state = .pending → e.item.id ∉ lost) := by
  by_cases hp : e.state = .pending <;> cases lost <;> simp [remainingQueue, hp]

/-- `VbmDispatcher.Pool.Queue.canClaim` reads held keys and landed IDs from
    the whole snapshot. A loss must not drop either kind of constraint. -/
theorem remainingQueue_constraints (lost : List Pool.ItemId) (q : Pool.Queue) :
    (remainingQueue lost q).heldKeys = q.heldKeys ∧
    (remainingQueue lost q).landedIds = q.landedIds := by
  cases lost with
  | nil => exact ⟨rfl, rfl⟩
  | cons id ids =>
    rcases q with ⟨es⟩
    simp only [remainingQueue, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      Pool.Queue.heldKeys, Pool.Queue.landedIds]
    induction es with
    | nil => exact ⟨rfl, rfl⟩
    | cons e es ih =>
      rw [List.filter_cons]
      split
      · simp only [List.filter_cons, List.filterMap_cons]
        split <;> simp_all
      · rename_i h
        have hp : e.state = .pending := by simp at h; exact h.1
        simpa only [List.filter_cons, List.filterMap_cons, hp, Pool.State.holder?,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using ih

example : remainingQueue [1] (Pool.mk [Pool.item 1 5 [], Pool.item 2 1 []]) =
    Pool.mk [Pool.item 2 1 []] := by decide

def afterClaimLoss (lost : List Pool.ItemId) : TickEvent → TickEvent
  | .queue q => .queue (remainingQueue lost q)
  | other => other

/-- Drive one tick to its end in `m`. The machine asks for at most one action at a time; more than one invokes `refuse`. -/
partial def driveTickM {m : Type → Type} [Monad m]
    (refuse : m TickPhase) (cfg : TickConfig) (p : TickPortsM m) (s : TickPhase) (acts : List TickAction)
    (lost : List Pool.ItemId := []) : m TickPhase :=
  match acts with
  | [] => pure s
  | a :: rest =>
    if !rest.isEmpty then refuse
    else do
      match ← performTickM p a with
      | none => pure s
      | some e =>
        let r := Tick.step cfg s (afterClaimLoss lost e)
        let denied := match a, e with | .claim id, .claimLost => id :: lost | _, _ => lost
        driveTickM refuse cfg p r.1 r.2 denied

/-- Run one tick from `Tick.start` in `m`. -/
def runTickM {m : Type → Type} [Monad m]
    (refuse : m TickPhase) (cfg : TickConfig) (p : TickPortsM m) : m TickPhase :=
  driveTickM refuse cfg p Tick.start.1 Tick.start.2

/-- Effect ports for driving `VbmDispatcher.Run` in any monad `m`. -/
structure RunPortsM (m : Type → Type) where
  renew : m RunEvent
  stopWorker : m RunEvent
  finish : Report → m RunEvent
  cleanup : m RunEvent
  /-- Has the world raised an event (a beat, the worker's report or exit, the deadline)? Never blocks. -/
  poll : m (Option RunEvent)
  /-- The next world event, waiting for it; `none` when there will be none (the supervisor was told to stop). -/
  wait : m (Option RunEvent)

/-- Perform one run action through its port in `m`. -/
def performRunM {m : Type → Type} [Monad m] (p : RunPortsM m) : RunAction → m RunEvent
  | .renew => p.renew
  | .stopWorker => p.stopWorker
  | .finish r => p.finish r
  | .cleanup => p.cleanup

/-- Drive one run until it is closed in `m`. -/
partial def driveRunM {m : Type → Type} [Monad m]
    (refuse : m RunPhase) (p : RunPortsM m) (s : RunPhase) : List RunAction → m RunPhase
  | [] => do
    if s == .closed then pure s
    else
      match ← p.wait with
      | none => pure s
      | some e => let r := Run.step s e; driveRunM refuse p r.1 r.2
  | a :: rest =>
    if !rest.isEmpty then refuse
    else do
      match ← p.poll with
      | some e => let r := afterWorld s (a :: rest) e; driveRunM refuse p r.1 r.2
      | none => let e ← performRunM p a; let r := Run.step s e; driveRunM refuse p r.1 r.2

/-- Supervise one run from `Run.start` in `m`. -/
def superviseRunM {m : Type → Type} [Monad m]
    (refuse : m RunPhase) (p : RunPortsM m) : m RunPhase :=
  driveRunM refuse p Run.start.1 Run.start.2

theorem performTickM_readHost {m : Type → Type} [Monad m] (p : TickPortsM m) :
    performTickM p .readHost = some <$> p.readHost := rfl

theorem performTickM_readQueue {m : Type → Type} [Monad m] (p : TickPortsM m) :
    performTickM p .readQueue = some <$> p.readQueue := rfl

theorem performTickM_claim {m : Type → Type} [Monad m] (p : TickPortsM m) (id : Pool.ItemId) :
    performTickM p (.claim id) = some <$> p.claim id := rfl

theorem performTickM_endTick {m : Type → Type} [Monad m] (p : TickPortsM m) (r : TickResult) :
    performTickM p (.endTick r) = (do p.endTick r; pure none) := rfl

theorem runTickM_eq {m : Type → Type} [Monad m]
    (refuse : m TickPhase) (cfg : TickConfig) (p : TickPortsM m) :
    runTickM refuse cfg p = driveTickM refuse cfg p Tick.start.1 Tick.start.2 := rfl

theorem performRunM_renew {m : Type → Type} [Monad m] (p : RunPortsM m) :
    performRunM p .renew = p.renew := rfl

theorem performRunM_stopWorker {m : Type → Type} [Monad m] (p : RunPortsM m) :
    performRunM p .stopWorker = p.stopWorker := rfl

theorem performRunM_finish {m : Type → Type} [Monad m] (p : RunPortsM m) (r : Report) :
    performRunM p (.finish r) = p.finish r := rfl

theorem performRunM_cleanup {m : Type → Type} [Monad m] (p : RunPortsM m) :
    performRunM p .cleanup = p.cleanup := rfl

theorem superviseRunM_eq {m : Type → Type} [Monad m]
    (refuse : m RunPhase) (p : RunPortsM m) :
    superviseRunM refuse p = driveRunM refuse p Run.start.1 Run.start.2 := rfl

/-! ### Concrete `IO` wrappers (`ioDriveTick`, `ioRunTick`, `ioDriveRun`, `ioSuperviseRun`) -/

def ioRefuseTick : IO TickPhase :=
  throw (IO.userError "the tick asked for more than one action at once")

/-- Drive one tick to its end in `IO`. The machine asks for at most one action at a time. -/
def ioDriveTick (cfg : TickConfig) (p : TickPortsM IO) (s : TickPhase) (acts : List TickAction) : IO TickPhase :=
  driveTickM ioRefuseTick cfg p s acts

/-- Run one tick from `Tick.start` in `IO`. -/
def ioRunTick (cfg : TickConfig) (p : TickPortsM IO) : IO TickPhase :=
  runTickM ioRefuseTick cfg p

def ioRefuseRun : IO RunPhase :=
  throw (IO.userError "the run asked for more than one action at once")

/-- Drive one run until it is closed in `IO`. -/
def ioDriveRun (p : RunPortsM IO) (s : RunPhase) (acts : List RunAction) : IO RunPhase :=
  driveRunM ioRefuseRun p s acts

/-- Supervise one run from `Run.start` in `IO`. -/
def ioSuperviseRun (p : RunPortsM IO) : IO RunPhase :=
  superviseRunM ioRefuseRun p

theorem ioDriveTick_eq (cfg : TickConfig) (p : TickPortsM IO) (s : TickPhase) (acts : List TickAction) :
    ioDriveTick cfg p s acts = driveTickM ioRefuseTick cfg p s acts := rfl

theorem ioRunTick_eq (cfg : TickConfig) (p : TickPortsM IO) :
    ioRunTick cfg p = runTickM ioRefuseTick cfg p := rfl

theorem ioDriveRun_eq (p : RunPortsM IO) (s : RunPhase) (acts : List RunAction) :
    ioDriveRun p s acts = driveRunM ioRefuseRun p s acts := rfl

theorem ioSuperviseRun_eq (p : RunPortsM IO) :
    ioSuperviseRun p = superviseRunM ioRefuseRun p := rfl

theorem ioRunTick_starts (cfg : TickConfig) (p : TickPortsM IO) :
    ioRunTick cfg p = ioDriveTick cfg p Tick.start.1 Tick.start.2 := rfl

theorem ioSuperviseRun_starts (p : RunPortsM IO) :
    ioSuperviseRun p = ioDriveRun p Run.start.1 Run.start.2 := rfl

/-! ### Non-vacuity for monadic dispatch combinators -/

example : performTickM (m := Id)
    { readHost := .storeDown, readQueue := .storeDown, claim := fun _ => .claimLost, endTick := fun _ => () }
    .readHost = some .storeDown := rfl

example : performTickM (m := Id)
    { readHost := .storeDown, readQueue := .storeDown, claim := fun _ => .claimLost, endTick := fun _ => () }
    (.endTick .idle) = none := rfl

example : performRunM (m := Id)
    { renew := .renewed, stopWorker := .workerStopped, finish := fun _ => .finished, cleanup := .cleaned, poll := none, wait := none }
    .renew = .renewed := rfl

example : performRunM (m := Id)
    { renew := .renewed, stopWorker := .workerStopped, finish := fun _ => .finished, cleanup := .cleaned, poll := none, wait := none }
    .cleanup = .cleaned := rfl

example :
    let tp : TickPortsM IO :=
      { readHost := pure .storeDown, readQueue := pure .storeDown, claim := fun _ => pure .claimLost, endTick := fun _ => pure () }
    let rp : RunPortsM IO :=
      { renew := pure .renewed, stopWorker := pure .workerStopped, finish := fun _ => pure .finished, cleanup := pure .cleaned, poll := pure none, wait := pure none }
    let cfg : TickConfig :=
      { params := { quantum := 1, patience := 1, pressureCeil := 100, memCeil := 900, diskFloor := 1, memFloor := 1, sysCpuCeil := 100, sysMemCeil := 100 }
      , me := { id := 1, labels := [] } }
    ioRunTick cfg tp = ioDriveTick cfg tp Tick.start.1 Tick.start.2 ∧
    ioSuperviseRun rp = ioDriveRun rp Run.start.1 Run.start.2 :=
  ⟨ioRunTick_starts _ _, ioSuperviseRun_starts _⟩

end LungSpec.DispatchRunRead
