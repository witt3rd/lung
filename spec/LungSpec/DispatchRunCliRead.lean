import LeanJson.Compat
import LungSpec.RunSpecRead
/-! # DispatchRunCliRead: what `lung-dispatch run SPEC.json` decides before and after it supervises (decision 0042; roadmap section 3, decision 0047)

`Lung.DispatchRunCli.main` used to parse the spec text itself, pick the summary file a second time out of the same text, and hold the words and exit codes of its refusals. Those are decisions, so they live here as pure functions
and the CLI is a sequence of effects: read the file, `readText`, remove the summary, supervise, test the summary, print what this module says and exit with the code it says.

* **One decode of the text.** `readText` is the JSON grammar then `ofJson` (`RunSpecRead.read` with the refusal as words); a text that is not JSON is refused with the parser's own words (`readText_notJson`), a spec that does not decode with the refusal's (`readText_refused`), and one that
  decodes is returned exactly as `read` decodes it (`readText_decoded`). The summary file is the decoded spec's own `summaryFile`, never a second reading of the text.
* **The exit codes** are `exitClosed` (0) when the run closed and `exitRefused` (2) for a path that cannot be read, a spec that does not decode or a call with the wrong arguments; they differ (`exit_distinct`).
* **The words** the CLI prints (`unreadable`, `refused`, `usage`, `endedWithout`) are fixed here, once.

Not proved: that the CLI performs the effects in this order (the suite `Lung.DispatchRunCliCheck` runs it against fake workers), nor that `LeanJson.Compat.Json.parse` reads JSON as the grammar says (the library's own contract). -/
namespace LungSpec.DispatchRunCliRead
open LeanJson.Compat

/-- Exit code: the run closed. -/
def exitClosed : UInt32 := 0

/-- Exit code: a path that cannot be read, a spec that does not decode, or the wrong arguments. -/
def exitRefused : UInt32 := 2

/-- A parsed spec, decoded: the refusal's words when it does not decode. -/
def ofJson (j : Json) : Except String RunSpecRead.RunSpec :=
  match RunSpecRead.read j with
  | .error r => .error r.text
  | .ok d => .ok d

/-- **The decode of the spec's text.** The parser's own words for a text that is not JSON; the refusal's words for a spec that does not decode. -/
def readText (text : String) : Except String RunSpecRead.RunSpec :=
  match Json.parse text with
  | .error why => .error why
  | .ok j => ofJson j

/-- What the CLI prints when the spec file cannot be read. -/
def unreadable (path : String) : String := s!"dispatch: cannot read {path}"

/-- What the CLI prints when the spec is refused. -/
def refused (why : String) : String := s!"dispatch: {why}"

/-- What the CLI prints for the wrong arguments. -/
def usage : String := "usage: lung-dispatch run SPEC.json"

/-- What the CLI prints when the run ended without a finish (no summary was written): the item, its delivery and where the typed report should have been. -/
def endedWithout (msg gen : Nat) (reportFile : String) : String :=
  s!"dispatch: the run ended without finishing item {msg} (delivery {gen}): its worker left no typed report at {reportFile}, or was stopped or past the deadline; nothing was finished and the lease will lapse"

/-- The CLI arguments, read: a single spec path, or the usage message. -/
def specPathOf : List String → Except String String
  | [path] => .ok path
  | _ => .error usage

/-- The spec file's text, read: an unreadable file is refused with `unreadable`, a non-JSON or ill-typed spec with `refused`, and a valid spec is returned. -/
def readFileResult (path : String) (text? : Option String) : Except String RunSpecRead.RunSpec :=
  match text? with
  | none => .error (unreadable path)
  | some text =>
    match readText text with
    | .error why => .error (refused why)
    | .ok d => .ok d

/-- What the CLI prints and exits with after `supervise` returns, from whether the summary file exists. -/
def afterSupervise (d : RunSpecRead.RunSpec) (summaryExists : Bool) : Option String × UInt32 :=
  (if summaryExists then none else some (endedWithout d.msg d.gen d.worker.reportFile), exitClosed)

/-- The JSON line body passed to `finish` and written to `summaryFile`. -/
def finishBody (d : RunSpecRead.RunSpec) (r : VbmDispatcher.Report) (tj : Option Json) (wall : Nat) : String :=
  (RunSpecRead.eventOf d.base r tj wall).compress

/-- The line written to `summaryFile` on finish. -/
def summaryLine (body : String) : String :=
  body ++ "\n"

/-- Write the summary line for a finished run to `d.summaryFile`. -/
def writeSummaryM {m : Type → Type} (writeFile : String → String → m Unit) (d : RunSpecRead.RunSpec) (body : String) : m Unit :=
  writeFile d.summaryFile (summaryLine body)

/-- Port-level binding of a decoded `RunSpec` to `Lung.DispatchRun.Spec` fields: builds the target spec via `mk` from `d`'s fields and `finishBody d` / `writeSummaryM writeFile d`, keeping all field wiring in spec. -/
def bindSpec {m : Type → Type} {α : Type} (d : RunSpecRead.RunSpec) (writeFile : String → String → m Unit)
    (mk : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → m Unit) → α) : α :=
  mk d.queue d.msg d.gen d.lease d.beatMs d.pollMs d.killAfterMs d.deadlineMs
    d.worker.command d.worker.cwd d.worker.env d.worker.pidFile d.worker.reportFile
    (finishBody d) (writeSummaryM writeFile d)

/-- **Monadic file reader**: reads `path` via `readFile`, returning `some text` on success and `none` if an exception is thrown. -/
def tryReadFile {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String)
    (path : String) : m (Option String) :=
  try pure (some (← readFile path)) catch _ => pure none

/-- **Monadic file remover**: removes `path` via `removeFile`, ignoring any exception (such as an absent file). -/
def tryRemoveFile {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (removeFile : System.FilePath → m Unit)
    (path : String) : m Unit :=
  try removeFile path catch _ => pure ()

/-- The CLI's decision flow over effect ports: parse args, read the spec file, decode it, clear any stale summary, supervise, and report whether a summary was written. -/
def runM {m : Type → Type} [Monad m]
    (args : List String)
    (readFile : String → m (Option String))
    (removeFile : String → m Unit)
    (supervise : RunSpecRead.RunSpec → m Unit)
    (fileExists : String → m Bool)
    (eprintln : String → m Unit) : m UInt32 := do
  let path ← match specPathOf args with
    | .error msg => eprintln msg; return exitRefused
    | .ok p => pure p
  let text? ← readFile path
  let d ← match readFileResult path text? with
    | .error msg => eprintln msg; return exitRefused
    | .ok d => pure d
  removeFile d.summaryFile
  supervise d
  let (msg?, rc) := afterSupervise d (← fileExists d.summaryFile)
  if let some msg := msg? then eprintln msg
  pure rc

/-- Effect-hook bundle for `mainM`: reads/removes/writes/checks files, prints errors, and supervises a constructed spec. -/
def runWithHooksM {m : Type → Type} {ε : Type} {α β : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String)
    (removeFile : System.FilePath → m Unit)
    (writeFile : String → String → m Unit)
    (fileExists : String → m Bool)
    (eprintln : String → m Unit)
    (mkSpec : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → m Unit) → α)
    (superviseSpec : α → m β)
    (args : List String) : m UInt32 :=
  runM args
    (tryReadFile readFile)
    (tryRemoveFile removeFile)
    (fun d => do let _ ← superviseSpec (bindSpec d writeFile mkSpec))
    fileExists
    eprintln

/-- `IO` effect-hook wrapper for `Lung.DispatchRunCli.main`: binds `IO.FS.readFile`, `IO.FS.removeFile`, `IO.FS.writeFile`, `System.FilePath.pathExists`, and `IO.eprintln` into `runWithHooksM`. -/
def ioRunWithHooks {α β : Type}
    (mkSpec : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → IO Unit) → α)
    (superviseSpec : α → IO β)
    (args : List String) : IO UInt32 :=
  runWithHooksM
    IO.FS.readFile
    IO.FS.removeFile
    (fun p s => IO.FS.writeFile p s)
    (fun path => System.FilePath.pathExists path)
    IO.eprintln
    mkSpec
    superviseSpec
    args

/-! ## What is proved -/

/-- A text that is not JSON is refused with the parser's words. -/
theorem readText_notJson (text e : String) (h : Json.parse text = .error e) : readText text = .error e := by
  simp [readText, h]

/-- A spec that does not decode is refused with the refusal's words. -/
theorem readText_refused (text : String) (j : Json) (r : RunSpecRead.Refusal) (hp : Json.parse text = .ok j) (hr : RunSpecRead.read j = .error r) :
    readText text = .error r.text := by
  simp [readText, ofJson, hp, hr]

/-- A spec that decodes is returned exactly as `read` decodes it. -/
theorem readText_decoded (text : String) (j : Json) (d : RunSpecRead.RunSpec) (hp : Json.parse text = .ok j) (hr : RunSpecRead.read j = .ok d) :
    readText text = .ok d := by
  simp [readText, ofJson, hp, hr]

/-- Closing and refusing are different exits. -/
theorem exit_distinct : exitClosed ≠ exitRefused := by decide

/-- The refusal of a missing field reaches the CLI as the words of `Refusal.text`, behind `dispatch: `. -/
theorem refused_missing (k : String) : refused (RunSpecRead.Refusal.missing k).text = s!"dispatch: the run spec has no {k}" := rfl

/-- A single CLI argument selects that path. -/
theorem specPathOf_one (path : String) : specPathOf [path] = .ok path := rfl

/-- Zero or two+ CLI arguments are refused with `usage`. -/
theorem specPathOf_empty : specPathOf [] = .error usage := rfl

theorem specPathOf_two (a b : String) (rest : List String) : specPathOf (a :: b :: rest) = .error usage := rfl

/-- An unreadable spec file is refused with `unreadable path`. -/
theorem readFileResult_none (path : String) : readFileResult path none = .error (unreadable path) := rfl

/-- A spec file whose text fails `readText` is refused with `refused why`. -/
theorem readFileResult_err (path text why : String) (h : readText text = .error why) :
    readFileResult path (some text) = .error (refused why) := by
  simp [readFileResult, h]

/-- A spec file whose text decodes returns the decoded `RunSpec`. -/
theorem readFileResult_ok (path text : String) (d : RunSpecRead.RunSpec) (h : readText text = .ok d) :
    readFileResult path (some text) = .ok d := by
  simp [readFileResult, h]

/-- When the summary file exists after `supervise`, nothing is printed and the exit is `exitClosed`. -/
theorem afterSupervise_exists (d : RunSpecRead.RunSpec) :
    afterSupervise d true = (none, exitClosed) := rfl

/-- When the summary file is absent after `supervise`, `endedWithout` is printed and the exit is `exitClosed`. -/
theorem afterSupervise_missing (d : RunSpecRead.RunSpec) :
    afterSupervise d false = (some (endedWithout d.msg d.gen d.worker.reportFile), exitClosed) := rfl

/-- `finishBody` compresses `RunSpecRead.eventOf d.base r tj wall`. -/
theorem finishBody_eq (d : RunSpecRead.RunSpec) (r : VbmDispatcher.Report) (tj : Option Json) (wall : Nat) :
    finishBody d r tj wall = (RunSpecRead.eventOf d.base r tj wall).compress := rfl

/-- `summaryLine` appends one newline to the finish body. -/
theorem summaryLine_eq (body : String) : summaryLine body = body ++ "\n" := rfl

/-- `writeSummaryM` writes `summaryLine body` to `d.summaryFile`. -/
theorem writeSummaryM_eq {m : Type → Type} (writeFile : String → String → m Unit) (d : RunSpecRead.RunSpec) (body : String) :
    writeSummaryM writeFile d body = writeFile d.summaryFile (summaryLine body) := rfl

/-- `bindSpec` passes every field of `d`, `finishBody d`, and `writeSummaryM writeFile d` verbatim to `mk`. -/
theorem bindSpec_eq {m : Type → Type} {α : Type} (d : RunSpecRead.RunSpec) (writeFile : String → String → m Unit)
    (mk : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → m Unit) → α) :
    bindSpec d writeFile mk =
      mk d.queue d.msg d.gen d.lease d.beatMs d.pollMs d.killAfterMs d.deadlineMs
        d.worker.command d.worker.cwd d.worker.env d.worker.pidFile d.worker.reportFile
        (finishBody d) (writeSummaryM writeFile d) := rfl

/-- In `bindSpec`, the finish-body callback equals `finishBody d`. -/
theorem bindSpec_finishBody {m : Type → Type} (d : RunSpecRead.RunSpec) (writeFile : String → String → m Unit) :
    bindSpec d writeFile (fun _ _ _ _ _ _ _ _ _ _ _ _ _ fb _ => fb) = finishBody d := rfl

/-- In `bindSpec`, the `onFinish` callback equals `writeSummaryM writeFile d`. -/
theorem bindSpec_onFinish {m : Type → Type} (d : RunSpecRead.RunSpec) (writeFile : String → String → m Unit) :
    bindSpec d writeFile (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ onF => onF) = writeSummaryM writeFile d := rfl

/-- Wrong CLI arguments print `usage` and return `exitRefused` without touching files or supervising. -/
theorem runM_badArgs {m : Type → Type} [Monad m] [LawfulMonad m]
    (args : List String) (h : specPathOf args = .error usage)
    (readFile : String → m (Option String)) (removeFile : String → m Unit)
    (supervise : RunSpecRead.RunSpec → m Unit) (fileExists : String → m Bool)
    (eprintln : String → m Unit) :
    runM args readFile removeFile supervise fileExists eprintln = (do eprintln usage; pure exitRefused) := by
  simp [runM, h]

/-- An unreadable spec file prints `unreadable path` and returns `exitRefused`. -/
theorem runM_unreadable {m : Type → Type} [Monad m] [LawfulMonad m]
    (path : String) (removeFile : String → m Unit)
    (supervise : RunSpecRead.RunSpec → m Unit) (fileExists : String → m Bool)
    (eprintln : String → m Unit) :
    runM [path] (fun _ => pure none) removeFile supervise fileExists eprintln =
      (do eprintln (unreadable path); pure exitRefused) := by
  simp [runM, specPathOf, readFileResult]

/-- A spec file whose text fails `readText` prints `refused why` and returns `exitRefused`. -/
theorem runM_refused {m : Type → Type} [Monad m] [LawfulMonad m]
    (path text why : String) (h : readText text = .error why)
    (removeFile : String → m Unit) (supervise : RunSpecRead.RunSpec → m Unit)
    (fileExists : String → m Bool) (eprintln : String → m Unit) :
    runM [path] (fun _ => pure (some text)) removeFile supervise fileExists eprintln =
      (do eprintln (refused why); pure exitRefused) := by
  simp [runM, specPathOf, readFileResult, h]

/-- A valid spec removes any prior summary, supervises, and when the summary exists afterwards prints nothing and exits `exitClosed`. -/
theorem runM_ok_exists {m : Type → Type} [Monad m] [LawfulMonad m]
    (path text : String) (d : RunSpecRead.RunSpec) (h : readText text = .ok d)
    (removeFile : String → m Unit) (supervise : RunSpecRead.RunSpec → m Unit)
    (eprintln : String → m Unit) :
    runM [path] (fun _ => pure (some text)) removeFile supervise (fun _ => pure true) eprintln =
      (do removeFile d.summaryFile; supervise d; pure exitClosed) := by
  simp [runM, specPathOf, readFileResult, h, afterSupervise]

/-- A valid spec removes any prior summary, supervises, and when the summary is absent afterwards prints `endedWithout` and exits `exitClosed`. -/
theorem runM_ok_missing {m : Type → Type} [Monad m] [LawfulMonad m]
    (path text : String) (d : RunSpecRead.RunSpec) (h : readText text = .ok d)
    (removeFile : String → m Unit) (supervise : RunSpecRead.RunSpec → m Unit)
    (eprintln : String → m Unit) :
    runM [path] (fun _ => pure (some text)) removeFile supervise (fun _ => pure false) eprintln =
      (do removeFile d.summaryFile; supervise d; eprintln (endedWithout d.msg d.gen d.worker.reportFile); pure exitClosed) := by
  simp [runM, specPathOf, readFileResult, h, afterSupervise]

/-- `tryReadFile` returns `some s` when `readFile` succeeds under `Except`. -/
theorem tryReadFile_ok {ε : Type} (readFile : System.FilePath → Except ε String)
    (path s : String) (h : readFile path = .ok s) :
    tryReadFile readFile path = .ok (some s) := by
  simp [tryReadFile, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `tryReadFile` returns `none` when `readFile` throws under `Except`. -/
theorem tryReadFile_err {ε : Type} (readFile : System.FilePath → Except ε String)
    (path : String) (e : ε) (h : readFile path = .error e) :
    tryReadFile readFile path = .ok none := by
  simp [tryReadFile, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-- `tryRemoveFile` returns `()` when `removeFile` succeeds under `Except`. -/
theorem tryRemoveFile_ok {ε : Type} (removeFile : System.FilePath → Except ε Unit)
    (path : String) (h : removeFile path = .ok ()) :
    tryRemoveFile removeFile path = .ok () := by
  simp [tryRemoveFile, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]

/-- `tryRemoveFile` returns `()` when `removeFile` throws under `Except`. -/
theorem tryRemoveFile_err {ε : Type} (removeFile : System.FilePath → Except ε Unit)
    (path : String) (e : ε) (h : removeFile path = .error e) :
    tryRemoveFile removeFile path = .ok () := by
  simp [tryRemoveFile, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch, Except.tryCatch, h]; rfl

/-! ### Non-vacuity -/

/-- A complete spec decodes, and its summary file is its own. -/
example : ((ofJson RunSpecRead.sample).toOption.map (·.summaryFile) == some "/tmp/s") = true := by decide +kernel

/-- A spec without the worker is refused with the refusal's words. -/
example : (match ofJson (Json.mkObj []) with | .error w => w == "the run spec has no worker" | .ok _ => false) = true := by decide +kernel

example : endedWithout 7 2 "/r" = "dispatch: the run ended without finishing item 7 (delivery 2): its worker left no typed report at /r, or was stopped or past the deadline; nothing was finished and the lease will lapse" := by decide +kernel

example : unreadable "p" = "dispatch: cannot read p" := by decide +kernel

example :
    (Id.run (StateT.run
      (runM [] (fun _ => pure none) (fun _ => pure ()) (fun _ => pure ()) (fun _ => pure false)
        (fun msg => modify (· ++ [msg]))) []) == (exitRefused, [usage])) = true := by decide +kernel

example :
    (Id.run (StateT.run
      (runM ["spec.json"] (fun _ => pure none)
        (fun p => modify (· ++ [s!"rm:{p}"]))
        (fun d => modify (· ++ [s!"sup:{d.msg}"]))
        (fun _ => pure false)
        (fun msg => modify (· ++ [s!"err:{msg}"]))) []) ==
      (exitRefused, [s!"err:{unreadable "spec.json"}"])) = true := by decide +kernel

example (text : String) (d : RunSpecRead.RunSpec) (h : readText text = .ok d) :
    Id.run (StateT.run
      (runM ["spec.json"] (fun _ => pure (some text))
        (fun p => modify (· ++ [s!"rm:{p}"]))
        (fun d => modify (· ++ [s!"sup:{d.msg}"]))
        (fun _ => pure false)
        (fun msg => modify (· ++ [s!"err:{msg}"]))) []) =
      (exitClosed, [s!"rm:{d.summaryFile}", s!"sup:{d.msg}", s!"err:{endedWithout d.msg d.gen d.worker.reportFile}"]) := by
  rw [runM_ok_missing "spec.json" text d h]; rfl

example :
    (match ofJson RunSpecRead.sample with
      | .ok d => (StateT.run (m := Id) (writeSummaryM (fun p s => modify (· ++ [(p, s)])) d "ok") []).2
      | .error _ => []) = [("/tmp/s", "ok\n")] := by decide +kernel

example :
    ((ofJson RunSpecRead.sample).toOption.map (fun d =>
      bindSpec (m := Id) d (fun _ _ => pure ()) (fun _ m g l b p k _ _ _ _ _ _ _ _ =>
        (m, g, l, b, p, k))) ==
      some (7, 2, 120, 150, 20, 2000)) = true := by decide +kernel

example : tryReadFile (fun _ => (Except.ok "abc" : Except String String)) "spec.json" = .ok (some "abc") :=
  tryReadFile_ok _ "spec.json" "abc" rfl

example : tryReadFile (fun _ => (Except.error "enoent" : Except String String)) "spec.json" = .ok none :=
  tryReadFile_err _ "spec.json" "enoent" rfl

example : tryRemoveFile (fun _ => (Except.ok () : Except String Unit)) "sum.json" = .ok () :=
  tryRemoveFile_ok _ "sum.json" rfl

example : tryRemoveFile (fun _ => (Except.error "enoent" : Except String Unit)) "sum.json" = .ok () :=
  tryRemoveFile_err _ "sum.json" "enoent" rfl

/-- `runWithHooksM` unfolds directly to `runM` with `tryReadFile`, `tryRemoveFile`, and `bindSpec` wired to `superviseSpec`. -/
theorem runWithHooksM_eq {m : Type → Type} {ε : Type} {α β : Type} [Monad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String)
    (removeFile : System.FilePath → m Unit)
    (writeFile : String → String → m Unit)
    (fileExists : String → m Bool)
    (eprintln : String → m Unit)
    (mkSpec : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → m Unit) → α)
    (superviseSpec : α → m β)
    (args : List String) :
    runWithHooksM readFile removeFile writeFile fileExists eprintln mkSpec superviseSpec args =
      runM args
        (tryReadFile readFile)
        (tryRemoveFile removeFile)
        (fun d => do let _ ← superviseSpec (bindSpec d writeFile mkSpec))
        fileExists
        eprintln := rfl

/-- Under `runWithHooksM`, wrong CLI arguments print `usage` and return `exitRefused`. -/
theorem runWithHooksM_badArgs {m : Type → Type} {ε : Type} {α β : Type} [Monad m] [LawfulMonad m] [MonadExcept ε m]
    (readFile : System.FilePath → m String)
    (removeFile : System.FilePath → m Unit)
    (writeFile : String → String → m Unit)
    (fileExists : String → m Bool)
    (eprintln : String → m Unit)
    (mkSpec : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → m Unit) → α)
    (superviseSpec : α → m β)
    (args : List String) (h : specPathOf args = .error usage) :
    runWithHooksM readFile removeFile writeFile fileExists eprintln mkSpec superviseSpec args =
      (do eprintln usage; pure exitRefused) :=
  runM_badArgs args h _ _ _ _ _

/-- Under `runWithHooksM`, an unreadable spec file under `Except` prints `unreadable path` and returns `exitRefused`. -/
theorem runWithHooksM_unreadable {ε : Type} {α β : Type}
    (readFile : System.FilePath → Except ε String)
    (removeFile : System.FilePath → Except ε Unit)
    (writeFile : String → String → Except ε Unit)
    (fileExists : String → Except ε Bool)
    (eprintln : String → Except ε Unit)
    (mkSpec : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → Except ε Unit) → α)
    (superviseSpec : α → Except ε β)
    (path : String) (e : ε) (hread : readFile path = .error e) :
    runWithHooksM readFile removeFile writeFile fileExists eprintln mkSpec superviseSpec [path] =
      (do eprintln (unreadable path); pure exitRefused) := by
  rw [runWithHooksM_eq]
  have hrf : tryReadFile readFile path = Except.ok none := tryReadFile_err readFile path e hread
  simp only [runM, specPathOf, pure, Except.pure, bind, Except.bind, hrf, readFileResult]

/-- Under `runWithHooksM`, a valid spec removes the prior summary, supervises `bindSpec`, and when the summary exists exits `exitClosed`. -/
theorem runWithHooksM_ok_exists {ε : Type} {α β : Type}
    (readFile : System.FilePath → Except ε String)
    (removeFile : System.FilePath → Except ε Unit)
    (writeFile : String → String → Except ε Unit)
    (eprintln : String → Except ε Unit)
    (mkSpec : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → Except ε Unit) → α)
    (superviseSpec : α → Except ε β)
    (path text : String) (d : RunSpecRead.RunSpec)
    (hread : readFile path = .ok text)
    (htext : readText text = .ok d)
    (hrem : removeFile d.summaryFile = .ok ()) :
    runWithHooksM readFile removeFile writeFile (fun _ => pure true) eprintln mkSpec superviseSpec [path] =
      (do let _ ← superviseSpec (bindSpec d writeFile mkSpec); pure exitClosed) := by
  rw [runWithHooksM_eq]
  have hrf : tryReadFile readFile path = Except.ok (some text) := tryReadFile_ok readFile path text hread
  have hrm : tryRemoveFile removeFile d.summaryFile = Except.ok () := tryRemoveFile_ok removeFile d.summaryFile hrem
  simp only [runM, specPathOf, hrf, pure, Except.pure, bind, Except.bind, readFileResult, htext, hrm, afterSupervise]
  cases superviseSpec (bindSpec d writeFile mkSpec) <;> simp

-- Non-vacuity witnesses for `runWithHooksM`.
example :
    runWithHooksM (ε := String)
      (fun _ => Except.error "enoent")
      (fun _ => Except.ok ())
      (fun _ _ => Except.ok ())
      (fun _ => Except.ok false)
      (fun _ => Except.ok ())
      (fun _ m g _ _ _ _ _ _ _ _ _ _ _ _ => (m, g))
      (fun _ => Except.ok ())
      [] = Except.ok exitRefused := by
  rw [runWithHooksM_badArgs _ _ _ _ _ _ _ [] rfl]; rfl

example (text : String) (d : RunSpecRead.RunSpec) (htext : readText text = .ok d) :
    runWithHooksM (ε := String)
      (fun _ => Except.ok text)
      (fun _ => Except.ok ())
      (fun _ _ => Except.ok ())
      (fun _ => pure true)
      (fun _ => Except.ok ())
      (fun _ m g _ _ _ _ _ _ _ _ _ _ _ _ => (m, g))
      (fun p => if p.1 == d.msg then Except.ok () else Except.error "mismatch")
      ["spec.json"] = Except.ok exitClosed := by
  rw [runWithHooksM_ok_exists _ _ _ _ _ _ "spec.json" text d rfl htext rfl]
  simp [bindSpec]; rfl

/-- `ioRunWithHooks` unfolds directly to `runWithHooksM` with the standard `IO` filesystem and stderr hooks. -/
theorem ioRunWithHooks_eq {α β : Type}
    (mkSpec : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → IO Unit) → α)
    (superviseSpec : α → IO β)
    (args : List String) :
    ioRunWithHooks mkSpec superviseSpec args =
      runWithHooksM
        IO.FS.readFile
        IO.FS.removeFile
        (fun p s => IO.FS.writeFile p s)
        (fun path => System.FilePath.pathExists path)
        IO.eprintln
        mkSpec
        superviseSpec
        args := rfl

/-- Under `ioRunWithHooks`, wrong CLI arguments print `usage` to stderr and return `exitRefused`. -/
theorem ioRunWithHooks_badArgs {α β : Type}
    (mkSpec : String → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat →
      Array String → String → Array (String × Option String) → String → String →
      (VbmDispatcher.Report → Option Json → Nat → String) → (String → IO Unit) → α)
    (superviseSpec : α → IO β)
    (args : List String) (h : specPathOf args = .error usage) :
    ioRunWithHooks mkSpec superviseSpec args = (do IO.eprintln usage; pure exitRefused) := by
  simp [ioRunWithHooks, runWithHooksM, runM, h]

example :
    ioRunWithHooks (fun _ m g _ _ _ _ _ _ _ _ _ _ _ _ => (m, g)) (fun _ => pure ()) [] =
      (do IO.eprintln usage; pure exitRefused) :=
  ioRunWithHooks_badArgs _ _ [] rfl

end LungSpec.DispatchRunCliRead
