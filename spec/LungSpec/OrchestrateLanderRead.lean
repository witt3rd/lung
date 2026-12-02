import LeanJson.Compat
import VbmOrchestrator
/-! # The orchestrator's lander port, read: what the lander's summary and exit code MEAN, as proved functions

The lander (`land-direct --validate COMMIT`, `--push SHA`) prints a typed JSON summary as its last stdout line: a `result` from a closed set, the `exit` code and typed fields. `impl/Lung/OrchestrateLander.lean`
used to decide everything about it; every decision lives here and the impl only runs the process, reads the log file the summary names, and re-exports this module (`Lung.OrchestrateLanderCheck` is the differential
suite: the real lander's summaries, fake landers that misbehave, mutants of the mapping).
* The words of the closed set map to `LandResult` and back, one to one (`ofName?_name`, `name_of_ofName?`); a word outside it is refused (`ofName?_none`), never a default.
* The command line is composed here: `--validate COMMIT` and `--push SHA` carry the commit verbatim (`validateArgs_carries`, `pushArgs_carries`); the command is split into program and leading arguments (`commandOf_cons`),
  and an empty command is the lander at its default place (`commandOf_nil`).
* The last non-empty stdout line is the summary; no line, a line that is not a summary, or a summary whose `exit` disagrees with the process's exit code is the lander UNAVAILABLE, never guessed at
  (`readOutput_exit`, `readOutput_empty`, `checkExit_mismatch`, `checkExit_ok`).
* A summary becomes the machine's result: `validated` with a commit passes THAT commit, and without one it is unavailable (`toValidate_validated`, `toValidate_validated_nosha`); a red Tier 1 fails with the log when it
  could be read, else the reason (`toValidate_tier1`, `reportOf_log`); a conflict carries its reason and its files (`toValidate_conflict`); `refused` carries the lander's reason and stderr whole (`toValidate_refused`: vbm-orchestrator 0.9.0, it used to be a bare word) and `moved` is its own result (
  `toValidate_moved`); every other result is unavailable with the reason and the stderr carried whole (`toValidate_other`, `carried_stderr`). A push landed names the commit or is refused (`toPush_landed`,
  `toPush_landed_nosha`), a moved base is `baseMoved` (`toPush_moved`), anything else is a refusal carrying the words (`toPush_other`).
What is **not** proved: that the lander's summary is true; that the process exits when it says it does; that the log file holds what the lander wrote. -/
namespace LungSpec.OrchestrateLanderRead
open LeanJson.Compat VbmOrchestrator

/-! ## The closed set of results -/

/-- The closed set of results the lander's summary names. -/
inductive LandResult where
  | landed | validated | tier1 | conflict | refused | moved | held | unvalidated | error | checked
  deriving DecidableEq, Repr

/-- The word the lander writes for a result. -/
def LandResult.name : LandResult → String
  | .landed => "landed" | .validated => "validated" | .tier1 => "tier1" | .conflict => "conflict" | .refused => "refused"
  | .moved => "moved" | .held => "held" | .unvalidated => "unvalidated" | .error => "error" | .checked => "checked"

/-- The result a word names; a word outside the set names none. -/
def LandResult.ofName? : String → Option LandResult
  | "landed" => some .landed | "validated" => some .validated | "tier1" => some .tier1 | "conflict" => some .conflict
  | "refused" => some .refused | "moved" => some .moved | "held" => some .held | "unvalidated" => some .unvalidated
  | "error" => some .error | "checked" => some .checked | _ => none

/-- Every result is read back from its own word. -/
theorem LandResult.ofName?_name (r : LandResult) : LandResult.ofName? r.name = some r := by
  cases r <;> rfl

/-- A word that reads is the word of the result it reads to: the mapping is one to one. -/
theorem LandResult.name_of_ofName? {w : String} {r : LandResult} (h : LandResult.ofName? w = some r) : r.name = w := by
  unfold LandResult.ofName? at h
  split at h <;> first | (cases h; rfl) | (cases h)

/-- A word outside the set names no result: never a default. -/
theorem LandResult.ofName?_none : LandResult.ofName? "banana" = none := rfl

/-! ## The typed summary -/

/-- The typed summary: what a caller decides on. -/
structure Summary where
  result : LandResult
  exit : Nat
  sha : Option String
  reason : Option String
  log : Option String
  files : List String
  deriving Repr

/-- A string field, or none when it is absent, null or not a string. -/
def optStr (j : Json) (k : String) : Option String :=
  match j.getObjVal? k with
  | .ok (.str s) => some s
  | _ => none

/-- Read the summary object; an unknown `result`, a missing `result` or `exit`, or a `files` that is not an array of strings is refused. -/
def Summary.ofJson (j : Json) : Except String Summary := do
  let rn ← (← j.getObjVal? "result").getStr?
  let some result := LandResult.ofName? rn | throw s!"the lander's result {rn} is not one it documents"
  let files ← match j.getObjVal? "files" with
    | .ok a => (← a.getArr?).toList.mapM fun x => x.getStr?
    | .error _ => pure []
  pure { result, exit := ← (← j.getObjVal? "exit").getNat?, sha := optStr j "sha", reason := optStr j "reason", log := optStr j "log", files }

/-- A result the lander does not document is refused, naming it. -/
theorem Summary.ofJson_unknown (j : Json) (rn : String) (h : j.getObjVal? "result" = .ok (.str rn)) (hn : LandResult.ofName? rn = none) :
    Summary.ofJson j = .error s!"the lander's result {rn} is not one it documents" := by
  simp [Summary.ofJson, h, hn, Json.getStr?, bind, Except.bind, throw, throwThe, MonadExceptOf.throw, Except.pure, pure]

/-! ## The text a report carries -/

/-- Nothing but whitespace. -/
def blank (s : String) : Bool := s.toList.all Char.isWhitespace

/-- Words, then what the process printed on stderr when that is not blank, on a line of its own. -/
def withErr (words err : String) : String := words ++ (if blank err then "" else "\n" ++ err)

theorem withErr_blank (w e : String) (h : blank e = true) : withErr w e = w := by
  simp [withErr, h]

/-- A stderr that says something is carried whole, after the words. -/
theorem withErr_carries (w e : String) (h : blank e = false) : withErr w e = w ++ "\n" ++ e := by
  simp [withErr, h, String.append_assoc]

/-- The report a failed validation carries: the stage's whole log when it can be read, else the reason. -/
def reportOf (s : Summary) (log : Option String) : String := log.getD (s.reason.getD "the lander gave no report")

theorem reportOf_log (s : Summary) (l : String) : reportOf s (some l) = l := rfl

theorem reportOf_reason (s : Summary) (r : String) (h : s.reason = some r) : reportOf s none = r := by
  simp [reportOf, h]

/-- What the lander said, as text for a person: the reason, then what it printed on stderr. -/
def carried (s : Summary) (stderr : String) : String := withErr (s.reason.getD "the lander gave no reason") stderr

theorem carried_stderr (s : Summary) (r e : String) (hr : s.reason = some r) (he : blank e = false) : carried s e = r ++ "\n" ++ e := by
  simp [carried, hr, withErr_carries _ _ he]

/-! ## A summary as the machine's result -/

/-- The conflict's report: its reason, then the conflicted files when it names any. -/
def conflictText (s : Summary) : String :=
  s.reason.getD "the change conflicts with the base" ++ (if s.files.isEmpty then "" else "\nconflicted files: " ++ " ".intercalate s.files)

/-- What `land-direct --validate` meant. -/
def toValidate (s : Summary) (log : Option String) (stderr : String) : ValidateResult :=
  match s.result with
  | .validated => match s.sha with
    | some c => .passed c
    | none => .unavailable "the lander said validated but named no commit"
  | .tier1 => .failed (reportOf s log)
  | .conflict => .conflict (conflictText s)
  | .refused => .refused (carried s stderr)
  | .moved => .moved
  | _ => .unavailable (carried s stderr)

/-- What `land-direct --push SHA` meant. -/
def toPush (s : Summary) (stderr : String) : PushResult :=
  match s.result with
  | .landed => match s.sha with
    | some c => .landed c
    | none => .refused "the lander said landed but named no commit"
  | .moved => .baseMoved
  | _ => .refused (carried s stderr)

theorem toValidate_validated (s : Summary) (log : Option String) (e c : String) (h : s.result = .validated) (hs : s.sha = some c) :
    toValidate s log e = .passed c := by simp [toValidate, h, hs]

theorem toValidate_validated_nosha (s : Summary) (log : Option String) (e : String) (h : s.result = .validated) (hs : s.sha = none) :
    toValidate s log e = .unavailable "the lander said validated but named no commit" := by simp [toValidate, h, hs]

theorem toValidate_tier1 (s : Summary) (log : Option String) (e : String) (h : s.result = .tier1) : toValidate s log e = .failed (reportOf s log) := by
  simp [toValidate, h]

theorem toValidate_conflict (s : Summary) (log : Option String) (e : String) (h : s.result = .conflict) : toValidate s log e = .conflict (conflictText s) := by
  simp [toValidate, h]

theorem toValidate_refused (s : Summary) (log : Option String) (e : String) (h : s.result = .refused) : toValidate s log e = .refused (carried s e) := by
  simp [toValidate, h]

theorem toValidate_moved (s : Summary) (log : Option String) (e : String) (h : s.result = .moved) : toValidate s log e = .moved := by
  simp [toValidate, h]

/-- Held, unvalidated, an error, a checked run, a landed one: the lander could not validate, and says why. -/
theorem toValidate_other (s : Summary) (log : Option String) (e : String)
    (h : s.result = .held ∨ s.result = .unvalidated ∨ s.result = .error ∨ s.result = .checked ∨ s.result = .landed) :
    toValidate s log e = .unavailable (carried s e) := by
  rcases h with h | h | h | h | h <;> simp [toValidate, h]

theorem toPush_landed (s : Summary) (e c : String) (h : s.result = .landed) (hs : s.sha = some c) : toPush s e = .landed c := by simp [toPush, h, hs]

theorem toPush_landed_nosha (s : Summary) (e : String) (h : s.result = .landed) (hs : s.sha = none) :
    toPush s e = .refused "the lander said landed but named no commit" := by simp [toPush, h, hs]

theorem toPush_moved (s : Summary) (e : String) (h : s.result = .moved) : toPush s e = .baseMoved := by simp [toPush, h]

/-- Held, unvalidated, an error, a validated run, red Tier 1, a conflict, a refusal: nothing landed, and the words say why. -/
theorem toPush_other (s : Summary) (e : String)
    (h : s.result = .held ∨ s.result = .unvalidated ∨ s.result = .error ∨ s.result = .checked ∨ s.result = .validated ∨ s.result = .tier1 ∨ s.result = .conflict ∨ s.result = .refused) :
    toPush s e = .refused (carried s e) := by
  rcases h with h | h | h | h | h | h | h | h <;> simp [toPush, h]

/-! ## The process: the command line and the reading of its output -/

/-- The lander's place when no command is given. -/
def defaultCommand : String := ".land/land-direct"

/-- The default lander command vector. -/
def defaultCommandArgs : Array String := #[defaultCommand]

theorem defaultCommandArgs_eq : defaultCommandArgs = #[defaultCommand] := rfl

/-- A command as the program to run and its leading arguments; an empty command is the lander at its default place. -/
def commandOf (command : Array String) : String × Array String :=
  match command.toList with
  | c :: rest => (c, rest.toArray)
  | [] => (defaultCommand, #[])

theorem commandOf_nil : commandOf #[] = (defaultCommand, #[]) := rfl

theorem commandOf_cons (c : String) (rest : List String) : commandOf (c :: rest).toArray = (c, rest.toArray) := by
  simp [commandOf]

/-- The arguments of `--validate COMMIT`. -/
def validateArgs (commit : String) : Array String := #["--validate", commit]

/-- The arguments of `--push SHA`. -/
def pushArgs (sha : String) : Array String := #["--push", sha]

theorem validateArgs_carries (c : String) : validateArgs c = #["--validate", c] := rfl

theorem pushArgs_carries (c : String) : pushArgs c = #["--push", c] := rfl

/-- The whole argument vector: the command's leading arguments, then the lander's own. -/
def argvOf (command args : Array String) : Array String := (commandOf command).2 ++ args

/-- Process spawn arguments for running the lander in `dir` with `args`. -/
def landerSpawnArgs (dir : String) (args : Array String) (command : Array String := defaultCommandArgs) : IO.Process.SpawnArgs :=
  { cmd := (commandOf command).1, args := argvOf command args, cwd := some dir }

theorem landerSpawnArgs_cmd (dir : String) (args command : Array String) :
    (landerSpawnArgs dir args command).cmd = (commandOf command).1 := rfl

theorem landerSpawnArgs_args (dir : String) (args command : Array String) :
    (landerSpawnArgs dir args command).args = argvOf command args := rfl

theorem landerSpawnArgs_cwd (dir : String) (args command : Array String) :
    (landerSpawnArgs dir args command).cwd = some dir := rfl

theorem landerSpawnArgs_nil (dir : String) (args : Array String) :
    (landerSpawnArgs dir args #[]).cmd = defaultCommand ∧ (landerSpawnArgs dir args #[]).args = args :=
  ⟨rfl, by simp [landerSpawnArgs, argvOf, commandOf_nil]⟩

/-- The last non-empty line of the lander's stdout: where its summary is. -/
def lastLine (stdout : String) : Option String := ((stdout.toList.splitOn '\n').filter (· ≠ [])).getLast?.map String.ofList

/-- A summary is accepted only when its `exit` is the process's own exit code. -/
def checkExit (s : Summary) (code : Nat) : Except String Summary :=
  if s.exit != code then .error s!"the lander's summary says exit {s.exit} but the process exited {code}" else .ok s

/-- The summary a run printed, if it printed one that agrees with its exit code; else why the lander is unavailable. -/
def readOutput (stdout : String) (code : Nat) : Except String Summary :=
  match lastLine stdout with
  | none => .error s!"the lander printed no summary (exit {code})"
  | some l =>
    match Json.parse l >>= Summary.ofJson with
    | .error e => .error s!"the lander's last line is not its summary: {e}"
    | .ok s => checkExit s code

/-- A summary that is accepted agrees with the process's exit code. -/
theorem checkExit_exit {s t : Summary} {code : Nat} (h : checkExit s code = .ok t) : t.exit = code := by
  unfold checkExit at h
  split at h
  · cases h
  · rename_i hne
    cases h
    simpa using hne

/-- A summary that is read from output agrees with the process's exit code. -/
theorem readOutput_exit {stdout : String} {code : Nat} {s : Summary} (h : readOutput stdout code = .ok s) : s.exit = code := by
  unfold readOutput at h
  split at h
  · cases h
  · split at h
    · cases h
    · exact checkExit_exit h

/-- No output is the lander unavailable. -/
theorem readOutput_empty (code : Nat) : readOutput "" code = .error s!"the lander printed no summary (exit {code})" := by
  have : lastLine "" = none := by decide +kernel
  simp [readOutput, this]

/-- An exit code that disagrees with the summary is refused, naming both. -/
theorem checkExit_mismatch (s : Summary) (code : Nat) (hne : s.exit ≠ code) :
    checkExit s code = .error s!"the lander's summary says exit {s.exit} but the process exited {code}" := by
  have : (s.exit != code) = true := by simpa using hne
  simp [checkExit, this]

theorem checkExit_ok (s : Summary) : checkExit s s.exit = .ok s := by simp [checkExit]

/-- Decode the lander's process output into its summary (or unavailability reason) paired with stderr. -/
def outputSummary (out : IO.Process.Output) : Except String Summary × String :=
  (readOutput out.stdout out.exitCode.toNat, out.stderr)

theorem outputSummary_fst (out : IO.Process.Output) :
    (outputSummary out).1 = readOutput out.stdout out.exitCode.toNat := rfl

theorem outputSummary_snd (out : IO.Process.Output) :
    (outputSummary out).2 = out.stderr := rfl

theorem outputSummary_empty (err : String) (code : UInt32) :
    outputSummary { exitCode := code, stdout := "", stderr := err } =
      (.error s!"the lander printed no summary (exit {code.toNat})", err) := by
  simp [outputSummary, readOutput_empty]

/-- The text of the lander being unavailable: the reason it gives, then its stderr. -/
def unavailableText (why err : String) : String := withErr why err

/-! ## What the port answers when it could not read a summary -/

/-- The validate answer: the summary's meaning when it was read, else unavailable with the reason and stderr. -/
def validateOf (r : Except String Summary) (log : Option String) (err : String) : ValidateResult :=
  match r with
  | .error why => .unavailable (unavailableText why err)
  | .ok s => toValidate s log err

/-- The push answer: the summary's meaning when it was read, else a refusal with the reason and stderr. -/
def pushOf (r : Except String Summary) (err : String) : PushResult :=
  match r with
  | .error why => .refused (unavailableText why err)
  | .ok s => toPush s err

/-- Build the `Event.validated` from a lander run's `(summary, stderr)` pair and optional log text. -/
def validateEvent (res : Except String Summary × String) (log : Option String) : Event :=
  .validated (validateOf res.1 log res.2)

/-- Build the `Event.pushed` from a lander run's `(summary, stderr)` pair. -/
def pushEvent (res : Except String Summary × String) : Event :=
  .pushed (pushOf res.1 res.2)

theorem validateOf_error (why log err) : validateOf (.error why) log err = .unavailable (withErr why err) := rfl

theorem pushOf_error (why err) : pushOf (.error why) err = .refused (withErr why err) := rfl

theorem validateOf_ok (s log err) : validateOf (.ok s) log err = toValidate s log err := rfl

theorem pushOf_ok (s err) : pushOf (.ok s) err = toPush s err := rfl

theorem validateEvent_ok (s : Summary) (err : String) (log : Option String) :
    validateEvent (.ok s, err) log = .validated (toValidate s log err) := rfl

theorem validateEvent_error (why err : String) (log : Option String) :
    validateEvent (.error why, err) log = .validated (.unavailable (withErr why err)) := rfl

theorem pushEvent_ok (s : Summary) (err : String) :
    pushEvent (.ok s, err) = .pushed (toPush s err) := rfl

theorem pushEvent_error (why err : String) :
    pushEvent (.error why, err) = .pushed (.refused (withErr why err)) := rfl

/-! ### Non-vacuity: concrete summaries -/

def sampleValidated : Summary := { result := .validated, exit := 0, sha := some "abc", reason := none, log := none, files := [] }
def sampleHeld : Summary := { result := .held, exit := 14, sha := none, reason := some "HOLD", log := none, files := [] }
def sampleConflict : Summary := { result := .conflict, exit := 11, sha := none, reason := some "clash", log := none, files := ["a.txt", "b.txt"] }

example : toValidate sampleValidated none "" = .passed "abc" := rfl
example : toValidate sampleHeld none "boom" = .unavailable "HOLD\nboom" := by decide +kernel
example : toValidate sampleHeld none "  " = .unavailable "HOLD" := by decide +kernel
example : toValidate sampleConflict none "" = .conflict "clash\nconflicted files: a.txt b.txt" := by decide +kernel
example : toPush { sampleValidated with result := .landed } "" = .landed "abc" := rfl
example : toPush sampleHeld "x" = .refused "HOLD\nx" := by decide +kernel
example : lastLine "a\nb\n\n" = some "b" := by decide +kernel
example : lastLine "\n\n" = none := by decide +kernel
example : (Summary.ofJson (Json.mkObj [("result", "banana"), ("exit", 1)])).toOption.isNone = true := by decide +kernel
example : ((Summary.ofJson (Json.mkObj [("result", "held"), ("exit", 14)])).toOption.map (·.result)) = some .held := by decide +kernel
example : commandOf #["sh", "-c", "x"] = ("sh", #["-c", "x"]) := by decide +kernel
example : argvOf #["sh", "-c"] (validateArgs "c1") = #["-c", "--validate", "c1"] := by decide +kernel
example : (landerSpawnArgs "/w" (validateArgs "c1") #["sh", "-c"]).cmd = "sh" ∧
    (landerSpawnArgs "/w" (validateArgs "c1") #["sh", "-c"]).args = #["-c", "--validate", "c1"] ∧
    (landerSpawnArgs "/w" (validateArgs "c1") #["sh", "-c"]).cwd = some "/w" := by decide +kernel
example : (checkExit sampleHeld 14).toOption.isSome = true := by decide +kernel
example : (checkExit sampleHeld 0).toOption.isNone = true := by decide +kernel

end LungSpec.OrchestrateLanderRead
