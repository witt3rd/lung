import LungSpec.OrchestrateLanderRead
/-! # The lander port's steps: which file the validate port reads next

`impl/Lung/OrchestrateLander.lean` is a sequence of effects: run the lander, read the log file the summary names (if it names one), answer. What the next effect is, is computed here.
* `logPathOf` is the path of the log to read: only a summary that was read and names a `log` has one (`logPathOf_ok`, `logPathOf_error`, `logPathOf_nolog`); an unreadable summary names nothing, never a guessed path.
What is **not** proved: that the file holds what the lander wrote. -/
namespace LungSpec.LanderSteps
open LungSpec.OrchestrateLanderRead

/-- The log file to read after a run: the one a summary that was read names. -/
def logPathOf (r : Except String Summary) : Option String :=
  match r with
  | .ok s => s.log
  | .error _ => none

theorem logPathOf_ok (s : Summary) (p : String) (h : s.log = some p) : logPathOf (.ok s) = some p := by
  simp [logPathOf, h]

theorem logPathOf_nolog (s : Summary) (h : s.log = none) : logPathOf (.ok s) = none := by
  simp [logPathOf, h]

theorem logPathOf_error (why : String) : logPathOf (.error why) = none := rfl

/-! ## Monadic orchestration over effect ports -/

/-- Run a file-reading effect returning `Except ε String`, mapping failure to `none`. -/
def readLogOptM {m : Type → Type} [Functor m] {ε : Type}
    (readFile : String → m (Except ε String)) (p : String) : m (Option String) :=
  Except.toOption <$> readFile p

/-- Try reading a file with a throwing `readFile` effect, catching any exception as `none`. -/
def tryReadLogOptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : String → m String) (p : String) : m (Option String) :=
  tryCatch (some <$> readFile p) (fun _ => pure none)

/-- Run the lander process in `dir` with `args` and decode its typed summary and stderr. -/
def runLanderM {m : Type → Type} [Monad m]
    (spawn : IO.Process.SpawnArgs → m IO.Process.Output)
    (dir : String) (args : Array String) (command : Array String := defaultCommandArgs) :
    m (Except String Summary × String) := do
  let out ← spawn (landerSpawnArgs dir args command)
  pure (outputSummary out)

/-- Validate `commit` in `dir`: run the lander with `--validate COMMIT`, read the log only when
`logPathOf` names one, and map the summary + optional log to `VbmOrchestrator.Event`. -/
def validatePortM {m : Type → Type} [Monad m]
    (spawn : IO.Process.SpawnArgs → m IO.Process.Output)
    (readLog : String → m (Option String))
    (dir commit : String) (command : Array String := defaultCommandArgs) :
    m VbmOrchestrator.Event := do
  let res ← runLanderM spawn dir (validateArgs commit) command
  let log ← match logPathOf res.1 with
    | some p => readLog p
    | none => pure none
  pure (validateEvent res log)

/-- Push `sha` in `dir`: run the lander with `--push SHA` and map the summary to `VbmOrchestrator.Event`. -/
def pushPortM {m : Type → Type} [Monad m]
    (spawn : IO.Process.SpawnArgs → m IO.Process.Output)
    (dir sha : String) (command : Array String := defaultCommandArgs) :
    m VbmOrchestrator.Event := do
  let res ← runLanderM spawn dir (pushArgs sha) command
  pure (pushEvent res)

theorem readLogOptM_ok {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (s : String) (p : String) :
    readLogOptM (m := m) (ε := ε) (fun _ => pure (.ok s)) p = pure (some s) := by
  simp [readLogOptM, Except.toOption]

theorem readLogOptM_error {m : Type → Type} [Monad m] [LawfulMonad m] {ε : Type}
    (e : ε) (p : String) :
    readLogOptM (m := m) (ε := ε) (fun _ => pure (.error e)) p = pure none := by
  simp [readLogOptM, Except.toOption]

theorem tryReadLogOptM_ok {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : String → m String) (p s : String)
    (htry : ∀ h, tryCatch (some <$> readFile p) h = pure (some s)) :
    tryReadLogOptM readFile p = pure (some s) :=
  htry _

theorem tryReadLogOptM_err {ε : Type} (e : ε) (p : String) :
    tryReadLogOptM (m := Except ε) (fun _ => throw e) p = pure none := rfl

theorem runLanderM_const {m : Type → Type} [Monad m] [LawfulMonad m]
    (out : IO.Process.Output) (dir : String) (args command : Array String) :
    runLanderM (m := m) (fun _ => pure out) dir args command = pure (outputSummary out) := by
  simp [runLanderM]

theorem validatePortM_nolog {m : Type → Type} [Monad m] [LawfulMonad m]
    (out : IO.Process.Output) (readLog : String → m (Option String))
    (dir commit : String) (command : Array String)
    (h : logPathOf (outputSummary out).1 = none) :
    validatePortM (m := m) (fun _ => pure out) readLog dir commit command =
      pure (validateEvent (outputSummary out) none) := by
  simp [validatePortM, runLanderM, h]

theorem validatePortM_log {m : Type → Type} [Monad m] [LawfulMonad m]
    (out : IO.Process.Output) (readLog : String → m (Option String))
    (dir commit p : String) (command : Array String)
    (h : logPathOf (outputSummary out).1 = some p) :
    validatePortM (m := m) (fun _ => pure out) readLog dir commit command =
      (do let log ← readLog p; pure (validateEvent (outputSummary out) log)) := by
  simp [validatePortM, runLanderM, h]

theorem pushPortM_const {m : Type → Type} [Monad m] [LawfulMonad m]
    (out : IO.Process.Output) (dir sha : String) (command : Array String) :
    pushPortM (m := m) (fun _ => pure out) dir sha command =
      pure (pushEvent (outputSummary out)) := by
  simp [pushPortM, runLanderM]

/-- Non-vacuity: a summary that names a log has a path to read, and monadic steps behave as specified. -/
example : logPathOf (.ok { sampleHeld with log := some "/tmp/l" }) = some "/tmp/l" := rfl
example : logPathOf (.ok sampleHeld) = none := rfl
example : logPathOf (.error "x") = none := rfl
example : tryReadLogOptM (m := Except String) (fun _ => pure "log") "/tmp/l" = .ok (some "log") := rfl
example : tryReadLogOptM (m := Except String) (fun _ => throw "io") "/tmp/l" = .ok none := rfl
example : (match (Id.run (runLanderM (m := Id) (fun _ => pure { exitCode := 14, stdout := "", stderr := "err" }) "/w" #[])).1 with
    | .error s => s == "the lander printed no summary (exit 14)"
    | .ok _ => false) = true := by
  decide +kernel
example : (match Id.run (validatePortM (m := Id)
      (fun _ => pure { exitCode := 14, stdout := "", stderr := "err" })
      (fun _ => pure none) "/w" "abc") with
    | .validated (.unavailable _) => true
    | _ => false) = true := by
  decide +kernel
example : (match Id.run (pushPortM (m := Id)
      (fun _ => pure { exitCode := 14, stdout := "", stderr := "err" })
      "/w" "abc") with
    | .pushed (.refused _) => true
    | _ => false) = true := by
  decide +kernel

/-! ## Concrete `IO` wrappers (`ioReadLogOpt`, `ioRunLander`, `ioValidatePort`, `ioPushPort`) -/

/-- Concrete `IO` log-file reader: reads `p` via `IO.FS.readFile`, returning `none` on error. -/
def ioReadLogOpt (p : String) : IO (Option String) :=
  tryReadLogOptM (fun s => IO.FS.readFile s) p

/-- Concrete `IO` lander process runner in `dir` with `args` and `command`. -/
def ioRunLander (dir : String) (args : Array String)
    (command : Array String := defaultCommandArgs) : IO (Except String Summary × String) :=
  runLanderM IO.Process.output dir args command

/-- Concrete `IO` validate port: `land-direct --validate COMMIT` in `dir`. -/
def ioValidatePort (dir : String) (commit : String)
    (command : Array String := defaultCommandArgs) : IO VbmOrchestrator.Event :=
  validatePortM IO.Process.output ioReadLogOpt dir commit command

/-- Concrete `IO` push port: `land-direct --push SHA` in `dir`. -/
def ioPushPort (dir : String) (sha : String)
    (command : Array String := defaultCommandArgs) : IO VbmOrchestrator.Event :=
  pushPortM IO.Process.output dir sha command

theorem ioReadLogOpt_eq (p : String) :
    ioReadLogOpt p = tryReadLogOptM (fun s => IO.FS.readFile s) p := rfl

theorem ioRunLander_eq (dir : String) (args : Array String) (command : Array String) :
    ioRunLander dir args command = runLanderM IO.Process.output dir args command := rfl

theorem ioValidatePort_eq (dir commit : String) (command : Array String) :
    ioValidatePort dir commit command =
      validatePortM IO.Process.output ioReadLogOpt dir commit command := rfl

theorem ioPushPort_eq (dir sha : String) (command : Array String) :
    ioPushPort dir sha command = pushPortM IO.Process.output dir sha command := rfl

/-- Non-vacuity witness: concrete `IO` wrappers equal their monadic specs at `defaultCommandArgs`. -/
example :
    ioReadLogOpt "/tmp/l" = tryReadLogOptM (fun s => IO.FS.readFile s) "/tmp/l" ∧
    ioRunLander "/w" #[] = runLanderM IO.Process.output "/w" #[] defaultCommandArgs ∧
    ioValidatePort "/w" "abc" = validatePortM IO.Process.output ioReadLogOpt "/w" "abc" defaultCommandArgs ∧
    ioPushPort "/w" "abc" = pushPortM IO.Process.output "/w" "abc" defaultCommandArgs :=
  ⟨rfl, rfl, rfl, rfl⟩

end LungSpec.LanderSteps
