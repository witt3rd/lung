import LungSpec.SessionRound
import LungSpec.RecoverPlan
import LungSpec.RoleSetup
import LungSpec.AgentCore
import LungSpec.ChatTrace
import LungSpec.CacheMark
import LungSpec.RunLimits
import LungSpec.SpendRead
import LungSpec.Instances
import LungSpec.MemoryPlan
import LungSpec.MeshPlan
import LungSpec.CallTotals
import LungSpec.ReviewLaunch
import LungSpec.HostDrive
/-! # LungSpec.CoreMainRead: what `lung-agent`'s command line decides, as pure functions (decision 0043, decision 0047)

`Lung.CoreMain` (the `lung-agent` interpreter) reads the environment and journals, runs the machine and prints. What it DECIDED beside the plans of `CliPlan`, `RecoverPlan` and `SessionRound` is here, as total functions of typed data, so that
the interpreter only moves bytes:

* **Settings read from the environment**: the model endpoint (`baseOf`), the key (`keyOf`: `LUNG_API_KEY`, else `OPENROUTER_API_KEY`, else empty), the journal's path (`journalPathOf`), the session switch (`sessionOn`, shared across solo profiles), the principal's `stop-all` directory (`stopAllBelow`), the context of the plan (`ctxOf`).
* **What a fresh run starts with**: the header entry (`headerEntry`), the first turn (`startTurn`), the first queue (`startQueue`, ONE delivery from the owner), and the host the machine is driven from (`hostOf`).
* **What a run says when the machine returns** (`reportOut`): its report on stdout and, under the session switch, the round-end note on stderr (exit 0); no report is one stderr line and exit 1.
* **The round-end reading** (`roundEndOut`): the spec's own reader, `SessionRound.roundOutcomeOf`, worded by `CliPlan.roundSay`.
* **The refusals** (`refusalOut`, `closeUnreadable`, `contUnreadable`) and the two lines the run prints (`modelSay`, `interruptedNote`).

Proved, each beside a non-vacuity witness: `baseOf_none`, `baseOf_some`, `keyOf_primary`, `keyOf_fallback`, `keyOf_none`, `journalPathOf_none`, `sessionOn_reviewer`, `sessionOn_solo`, `stopAllBelow_some`, `stopAllBelow_none`,
`startQueue_event`, `startQueue_unrecorded`, `startTurn_agent`, `hostOf_turn`, `hostOf_queue`, `reportOut_some`, `reportOut_session`, `reportOut_quiet`, `reportOut_none`, `roundEndOut_none`, `roundEndOut_some`,
`refusalOut_exit`, `closeUnreadable_exit`, `contUnreadable_exit`.

Not proved: that the interpreter performs what these say (`scripts/test_cli.sh`, `scripts/test_core_recover.sh`, `scripts/test_session.sh` run the real binary). -/
namespace LungSpec.CoreMainRead
open LungSpec LungSpec.System

/-! ## Settings -/

/-- The model endpoint: `LUNG_BASE_URL`, else the provider's default. -/
def baseOf (var : Option String) : String := var.getD CliPlan.defaultBase

theorem baseOf_none : baseOf none = CliPlan.defaultBase := rfl
theorem baseOf_some (u : String) : baseOf (some u) = u := rfl
example : baseOf (some "http://x") = "http://x" ∧ baseOf none = "https://openrouter.ai/api/v1" := ⟨rfl, rfl⟩

/-- The key: `LUNG_API_KEY` when set, else `OPENROUTER_API_KEY`, else the empty text. -/
def keyOf (primary fallback : Option String) : String := primary.getD (fallback.getD "")

theorem keyOf_primary (k : String) (f : Option String) : keyOf (some k) f = k := rfl
theorem keyOf_fallback (f : String) : keyOf none (some f) = f := rfl
theorem keyOf_none : keyOf none none = "" := rfl
example : keyOf (some "a") (some "b") = "a" ∧ keyOf none (some "b") = "b" := ⟨rfl, rfl⟩

/-- Fallback to `LUNG_CREDENTIAL_FILE` contents when environment key is empty (decision 0070: broker-minted key file). -/
def keyOrFile (envKey : String) (fileText : Option String) : String :=
  if envKey.isEmpty then (fileText.map (fun s => s.trimAscii.toString)).getD "" else envKey

theorem keyOrFile_env (envKey : String) (ft : Option String) (h : envKey.isEmpty = false) :
    keyOrFile envKey ft = envKey := by simp [keyOrFile, h]

theorem keyOrFile_file (s : String) :
    keyOrFile "" (some s) = s.trimAscii.toString := rfl

theorem keyOrFile_none : keyOrFile "" none = "" := rfl

example : keyOrFile "sk-1" (some "sk-2") = "sk-1" ∧ keyOrFile "" none = "" := ⟨rfl, rfl⟩

/-- The journal of a fresh run: `LUNG_JOURNAL`, else the default name. -/
def journalPathOf (var : Option String) : String := var.getD RoleSetup.defaultJournal

theorem journalPathOf_none : journalPathOf none = RoleSetup.defaultJournal := rfl
example : journalPathOf (some "j") = "j" := rfl

/-- Solo sessions share continuation; the profile determines the terminal tool. -/
def sessionOn (sessionFlag _reviewer : Bool) : Bool := SessionRound.enabled sessionFlag true

theorem sessionOn_reviewer (flag : Bool) : sessionOn flag true = flag := by simp [sessionOn, SessionRound.enabled]

theorem sessionOn_solo : sessionOn true false = true := by decide
theorem sessionOn_default : sessionOn false false = false := by decide

/-- The directory `stop-all` looks below: the one asked for, else the instance home. -/
def stopAllBelow (asked : Option String) (home : String) : String := asked.getD home

theorem stopAllBelow_some (d home : String) : stopAllBelow (some d) home = d := rfl
theorem stopAllBelow_none (home : String) : stopAllBelow none home = home := rfl
example : stopAllBelow (some "d") "h" = "d" ∧ stopAllBelow none "h" = "h" := ⟨rfl, rfl⟩

/-- What the plan is given of the world: the profile variable and `HOME`. -/
def ctxOf (profile home : Option String) (piAuthOverride : Option String := none) : CliPlan.Ctx :=
  { profile := profile, home := home, piAuthOverride := piAuthOverride }

example : (ctxOf (some "p") none).profile = some "p" := rfl

/-! ## What a fresh run starts with -/

/-- The journal's first entry: the limits, so that a replay runs under the profile the run had. -/
def headerEntry (limits : String) : Entry := .header limits

/-- The first turn: the agent the profile starts. -/
def startTurn (p : Profile) : Turn := { agent := agentInit p }

theorem startTurn_agent (p : Profile) : (startTurn p).agent = agentInit p := rfl

/-- The first queue: ONE delivery from the owner, the stored prompt, no inbox id. -/
def startQueue (first : Payload) : List (SEvent × Option String) := [(.deliver .owner ⟨1, first⟩, none)]

theorem startQueue_event (first : Payload) : (startQueue first).map Prod.fst = [.deliver .owner ⟨1, first⟩] := rfl
theorem startQueue_unrecorded (first : Payload) : (startQueue first).map Prod.snd = [none] := rfl
example : (startQueue (.ref 3 10)).length = 1 := rfl

/-- The host the machine is driven from: a turn and its queue. -/
def hostOf (t : Turn) (q : List (SEvent × Option String)) : Host := { turn := t, queue := q }

theorem hostOf_turn (t : Turn) (q : List (SEvent × Option String)) : (hostOf t q).turn = t := rfl
theorem hostOf_queue (t : Turn) (q : List (SEvent × Option String)) : (hostOf t q).queue = q := rfl
example (t : Turn) : (hostOf t []).queue = [] := rfl

/-! ## What a run says -/

/-- The line that names the route a run goes through. -/
def modelSay (described : String) : String := s!"[model] {described}"

/-- The note a recovery stores in place of a call that was in flight. -/
def interruptedNote : String := "[interrupted: the process died while this call was in flight; it was not run again. External effects are unknown; check the recipient before retrying.]"

/-- **What the run prints when the machine returns**: a report goes to stdout (exit 0), and under the session switch the round-end note goes to stderr (`SessionRound.roundEndSay`: this process ended its
ROUND, not the run); no report is one stderr line and exit 1. `path` is the journal named in the note. -/
def reportOut (session : Bool) (path : String) (report : Option String) : CliPlan.Output :=
  match report with
  | some r => { out := [s!"report from agent: {r}"], err := if session then [SessionRound.roundEndSay path r] else [] }
  | none => { err := ["no report"], exit := 1 }

/-- Format-aware `reportOut`: `.text` emits `reportOut`; `.ndjson` suppresses the plain-text stdout report
line (events already streamed as NDJSON) while keeping stderr and exit status. -/
def reportOutFor (fmt : Cli.OutputFormat) (session : Bool) (path : String) (report : Option String) : CliPlan.Output :=
  match fmt with
  | .text => reportOut session path report
  | .ndjson => { reportOut session path report with out := [] }

/-- Format-aware `RecoverPlan.endSay`: `.text` emits `RecoverPlan.endSay`; `.ndjson` suppresses the plain-text
stdout report line while keeping stderr and exit status. -/
def endSayFor (fmt : Cli.OutputFormat) (report : Option String) : CliPlan.Output :=
  match fmt with
  | .text => RecoverPlan.endSay report
  | .ndjson => { RecoverPlan.endSay report with out := [] }

theorem reportOut_some (s : Bool) (p r : String) : (reportOut s p (some r)).out = [s!"report from agent: {r}"] ∧ (reportOut s p (some r)).exit = 0 := ⟨rfl, rfl⟩

theorem reportOut_session (p r : String) : (reportOut true p (some r)).err = [SessionRound.roundEndSay p r] := rfl

theorem reportOut_quiet (p r : String) : (reportOut false p (some r)).err = [] := rfl

theorem reportOut_none (s : Bool) (p : String) : reportOut s p none = { err := ["no report"], exit := 1 } := rfl

example : (reportOut true "j" (some "done")).err.length = 1 := rfl

/-- `round-end`: the outcome of the journal's LAST round end, worded by the plan; the reader is `SessionRound.roundOutcomeOf`. -/
def roundEndOut (entries : List Entry) : CliPlan.Output := CliPlan.roundSay (SessionRound.roundOutcomeOf entries)

theorem roundEndOut_none : roundEndOut [] = CliPlan.roundSay none := by
  simp [roundEndOut, SessionRound.roundOutcomeOf_nil]

theorem roundEndOut_some (es : List Entry) (j : String) (o : VbmWork.Outcome)
    (h : (LeanJson.Compat.Json.parse j).toOption.bind LungSpec.Outcome.decode = some o) :
    roundEndOut (es ++ [Entry.record Session.roundKind j]) = CliPlan.roundSay (some o) := by
  simp [roundEndOut, SessionRound.roundOutcomeOf_snoc_round es j o h]

example : roundEndOut [] = { out := [CliPlan.noOutcomeLine] } := rfl

/-! ## The chat events -/

/-- `chat-events`: the events of the journal after the `n`th (`ChatTrace.after`; `0` is the whole list), one compact JSON line each (`ChatEvent.toJson`), exit 0. -/
def chatEventsOut (n : Nat) (entries : List Entry) : CliPlan.Output :=
  { out := (ChatTrace.after n (ChatTrace.events entries)).map ChatTrace.ChatEvent.toJson }

theorem chatEventsOut_exit (n : Nat) (es : List Entry) : (chatEventsOut n es).exit = 0 ∧ (chatEventsOut n es).err = [] := ⟨rfl, rfl⟩

/-- Nothing is said of a journal with no records. -/
example : chatEventsOut 0 [] = {} := rfl

/-! ## Refusals -/

/-- A usage refusal before any effect: one stderr line and exit 2. -/
def refusalOut (line : String) : CliPlan.Output := { err := [line], exit := 2 }

theorem refusalOut_exit (l : String) : (refusalOut l).exit = 2 ∧ (refusalOut l).err = [l] := ⟨rfl, rfl⟩

/-- `close --outcome-file`: the file cannot be read; nothing was written. -/
def closeUnreadable (file : String) : CliPlan.Output :=
  { err := [s!"[close] the outcome file {file} cannot be read (nothing was written)"], exit := 2 }

theorem closeUnreadable_exit (f : String) : (closeUnreadable f).exit = 2 := rfl

/-- `--continue --message-file`: the file cannot be read; no model was called. -/
def contUnreadable (file : String) : CliPlan.Output :=
  { err := [s!"[continue] the message file {file} cannot be read; no model call was made."], exit := 2 }

theorem contUnreadable_exit (f : String) : (contUnreadable f).exit = 2 := rfl

example : (closeUnreadable "f").err = ["[close] the outcome file f cannot be read (nothing was written)"] := rfl

/-! ## `chat-events`: reasoning-dir hydration and orchestration -/

/-- Sidecar directory path for out-of-line reasoning bodies (`<journal>.reasoning`, decision 0021). -/
def reasoningDirPath (path : String) : String := path ++ ".reasoning"

/-- Trim a single trailing newline from a sidecar reasoning file's contents. -/
def trimTrailingNewline (txt : String) : String :=
  if txt.endsWith "\n" then (txt.dropEnd 1).toString else txt

/-- Error message when `chat-events` is given an absent journal path. -/
def chatEventsMissingMsg (path : String) : String := s!"chat-events: no journal at {path}"

/-- Pure hydration of `(fileName, rawText?)` pairs from `<journal>.reasoning` into `(fileName, trimmedText)` pairs,
skipping unreadable entries (`none`). -/
def hydrateReasoningEntries (entries : List (String × Option String)) : List (String × String) :=
  entries.foldl (fun out (name, txt?) =>
    match txt? with
    | some txt => (name, trimTrailingNewline txt) :: out
    | none => out) []

/-- Monadic hydration of `<journal>.reasoning`: if `dirExists` is false, returns `[]`; otherwise lists directory entries
(`readDir`, returning `[]` on failure) and reads each entry's contents (`readFile`), trimming a trailing newline. -/
def hydrateReasoningM {m : Type → Type} [Monad m]
    (dirExists : String → m Bool)
    (readDir : String → m (List (String × String)))
    (readFile : String → m (Option String))
    (path : String) : m (List (String × String)) := do
  let rdir := reasoningDirPath path
  if !(← dirExists rdir) then
    pure []
  else
    let entries ← readDir rdir
    entries.foldlM (fun out (fileName, fullPath) => do
      match ← readFile fullPath with
      | some txt => pure ((fileName, trimTrailingNewline txt) :: out)
      | none => pure out) []

/-- Monadic orchestration of `chat-events JOURNAL [--after N]`:
checks that `path` exists (failing via `failMissing` with `chatEventsMissingMsg path` if not), reads `ChatTrace.priceVars`
from `getEnv`, hydrates `<journal>.reasoning` via `hydrateReasoningM`, and passes the resulting `rtexts` to `runJournal`. -/
def chatEventsM {m : Type → Type} [Monad m] {α : Type}
    (pathExists : String → m Bool)
    (failMissing : String → m α)
    (getEnv : String → m (Option String))
    (readDir : String → m (List (String × String)))
    (readFile : String → m (Option String))
    (runJournal : (List Entry → CliPlan.Output) → m α)
    (path : String) (after : Nat) : m α := do
  if !(← pathExists path) then
    failMissing (chatEventsMissingMsg path)
  else
    let env ← ChatTrace.priceVars.mapM fun k => do pure (k, ← getEnv k)
    let rtexts ← hydrateReasoningM pathExists readDir readFile path
    runJournal (fun rs => ChatTrace.output env after rs rtexts)

theorem reasoningDirPath_eq (path : String) :
    reasoningDirPath path = path ++ ".reasoning" := rfl

theorem trimTrailingNewline_none (s : String) (h : s.endsWith "\n" = false) :
    trimTrailingNewline s = s := by
  simp [trimTrailingNewline, h]

theorem hydrateReasoningEntries_nil : hydrateReasoningEntries [] = [] := rfl

theorem hydrateReasoningEntries_none (name : String) (rest : List (String × Option String)) :
    hydrateReasoningEntries ((name, none) :: rest) = hydrateReasoningEntries rest := rfl

theorem hydrateReasoningM_no_dir {m : Type → Type} [Monad m] [LawfulMonad m]
    (readDir : String → m (List (String × String)))
    (readFile : String → m (Option String))
    (path : String) :
    hydrateReasoningM (fun _ => pure false) readDir readFile path = pure [] := by
  simp [hydrateReasoningM]

theorem hydrateReasoningM_empty_dir {m : Type → Type} [Monad m] [LawfulMonad m]
    (readFile : String → m (Option String))
    (path : String) :
    hydrateReasoningM (fun _ => pure true) (fun _ => pure []) readFile path = pure [] := by
  simp [hydrateReasoningM]

theorem hydrateReasoningM_read_all {m : Type → Type} [Monad m] [LawfulMonad m]
    (entries : List (String × String))
    (readFile : String → m (Option String))
    (path : String) :
    hydrateReasoningM (fun _ => pure true) (fun _ => pure entries) readFile path =
      entries.foldlM (fun out (fileName, fullPath) => do
        match ← readFile fullPath with
        | some txt => pure ((fileName, trimTrailingNewline txt) :: out)
        | none => pure out) [] := by
  simp [hydrateReasoningM]

theorem chatEventsM_missing {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (failMissing : String → m α)
    (getEnv : String → m (Option String))
    (readDir : String → m (List (String × String)))
    (readFile : String → m (Option String))
    (runJournal : (List Entry → CliPlan.Output) → m α)
    (path : String) (after : Nat) :
    chatEventsM (fun _ => pure false) failMissing getEnv readDir readFile runJournal path after =
      failMissing (chatEventsMissingMsg path) := by
  simp [chatEventsM]

theorem chatEventsM_present {m : Type → Type} [Monad m] [LawfulMonad m] {α : Type}
    (failMissing : String → m α)
    (getEnv : String → m (Option String))
    (readDir : String → m (List (String × String)))
    (readFile : String → m (Option String))
    (runJournal : (List Entry → CliPlan.Output) → m α)
    (path : String) (after : Nat) :
    chatEventsM (fun _ => pure true) failMissing getEnv readDir readFile runJournal path after =
      (do
        let env ← ChatTrace.priceVars.mapM fun k => do pure (k, ← getEnv k)
        let rtexts ← hydrateReasoningM (fun _ => pure true) readDir readFile path
        runJournal (fun rs => ChatTrace.output env after rs rtexts)) := by
  simp [chatEventsM]

example : reasoningDirPath "j" = "j.reasoning" := rfl
example : chatEventsMissingMsg "j" = "chat-events: no journal at j" := rfl
example : trimTrailingNewline "hello" = "hello" := by native_decide
example : hydrateReasoningEntries [("a", some "hi\n"), ("b", none)] = [("a", "hi")] := by native_decide


/-! ## Hook-bundle orchestration for `Lung.CoreMain` (`recoverH`, `runPromptH`, `continueSessionH`, `runH`) -/

/-- Print `CliPlan.Output` (`err` on stderr, `out` on stdout) and return its exit code as `UInt32`. -/
def emitM {m : Type → Type} [Monad m]
    (println eprintln : String → m Unit) (o : CliPlan.Output) : m UInt32 := do
  o.err.forM eprintln
  o.out.forM println
  pure o.exit.toUInt32

theorem emitM_eq {m : Type → Type} [Monad m]
    (println eprintln : String → m Unit) (o : CliPlan.Output) :
    emitM println eprintln o = (do o.err.forM eprintln; o.out.forM println; pure o.exit.toUInt32) := rfl

theorem emitM_exit_id (println eprintln : String → Id Unit) (o : CliPlan.Output) :
    emitM println eprintln o = o.exit.toUInt32 := by
  simp [emitM, bind, pure]

/-- Effect callbacks for `Lung.CoreMain`'s `recover`, `runPrompt`, `continueSession`, and `run`. -/
structure CoreMainHooks (m : Type → Type) (Wiring Jr Vars Setup Env ReportRef : Type) where
  println          : String → m Unit
  eprintln         : String → m Unit
  getEnv           : String → m (Option String)
  readWhole        : String → m (Option String)
  memoryWiring     : m (Except String (Option Wiring))
  apiKey           : m String
  moneyRefusal     : m (Option String)
  openReadOnly     : String → Bool → m (Array Entry)
  openFenced       : String → Bool → m (Jr × Array Entry)
  openFreshFenced  : String → Bool → m Jr
  appendJournal    : Jr → Entry → m Unit
  jrCount          : Jr → m Nat
  startBeat        : Jr → String → m (m Unit)
  rebuild          : Array Entry → Except String (RunLimits.Limits × Array String × List SEvent × List String)
  loadVars         : m Vars
  getVar           : Vars → String → m (Option String)
  resolveThisRoute : Option Vars → Option String → m Policy.Route
  resolveKindRoute : Policy.Kind → m Policy.Route
  resolveLimits    : String → String → Policy.Route → Option Vars → m (Except String RunLimits.Limits)
  setupFor         : RunLimits.Limits → Vars → Bool → Bool → Bool → Bool → m Setup
  cleanNamespace   : Setup → m Unit
  setupSysText     : Setup → String
  buildEnv         : RunLimits.Limits → Policy.Route → String → String → Setup → Array String → Jr → String →
                     List String → Option Nat → String → Vars → Option Wiring → Nat → Bool → Bool → m (Env × Profile)
  envSession       : Env → Bool
  setReminders     : Env → Outcome.Reminders → m Unit
  putEnv           : Env → String → m Payload
  newReportRef     : m ReportRef
  getReport        : ReportRef → m (Option String)
  drive            : Profile → Env → Host → ReportRef → m Turn
  printMetrics     : Env → m Unit
  recallCommission : Env → Option Wiring → String → Nat → m (Option (SEvent × Option String))
  recallRound      : Env → Option Wiring → String → Nat → m (Option (SEvent × Option String))
  startQueueOf     : Option (SEvent × Option String) → Payload → List (SEvent × Option String)
  contQueueOf      : Option (SEvent × Option String) → List (SEvent × Option String) → List (SEvent × Option String)
  noteCount        : List Entry → Nat
  retainFront      : Env → Option Wiring → String → Option (String × String) → Bool → m Unit
  resendEnded      : String → Option Wiring → List Entry → Bool → m Unit
  registerInstance : Option String → String → Option String → m Unit
  runVerify        : String → m UInt32
  bindArchive      : String → String → m Bool
  reflect          : String → Cli.Reflection → m UInt32
  runUsage         : String → Bool → m UInt32
  runOutcome       : String → Bool → m UInt32
  runRoundEnd      : String → Bool → m UInt32
  runChatEvents    : String → Nat → Bool → m UInt32
  runReview        : String → Bool → m UInt32
  runClose         : String → String → Bool → m UInt32
  runJudge         : String → String → m UInt32
  runRoute         : String → m UInt32
  runLs            : m UInt32
  runRetire        : String → m Bool
  runStop          : String → String → m (Except String Unit)
  runStopAll       : Option String → m (List String)
  runWatch         : String → Nat → Bool → m UInt32
  runLogin         : String → m Unit
  runImportPi      : String → String → m Unit
  runAuthStatus    : String → m (Option String)
  runAcp           : m UInt32
  docHydrationActive : Option Wiring → Vars → m Bool
  hydrateStatic      : Env → Option Wiring → Vars → Nat → m (Option (SEvent × Option String))
  hydrateDynamic     : Env → Option Wiring → Vars → Bool → Nat → m (Option (SEvent × Option String))
  resendDocWrites    : Jr → Option Wiring → List Entry → m Unit
  /-- Bind before the first delivery or validate on resume. The returned action
      reconciles completed rounds while the journal is still fenced. -/
  archive : Jr → String → Option Wiring → Bool → Bool → Option (List Entry) → m (Except String (m Unit))

/-- Effective `noOrient` flag: skips on-disk orientation (`AGENTS.md`, `LUNG_ORIENT_FILES`) when `--no-orient`
is set OR zero-disk doc hydration is active (`docHydrationActive = true`). -/
def effectiveNoOrient (noOrient docActive : Bool) : Bool :=
  noOrient || docActive

/-- Delivery triggers the first model request. Enqueue refreshed documents before
    the entire recall/delivery queue, without editing any earlier journal records. -/
def contextQueue (fixed current : Option (SEvent × Option String))
    (base : List (SEvent × Option String)) := fixed.toList ++ current.toList ++ base

theorem contextQueue_before_delivery (fixed : Option (SEvent × Option String))
    (doc : SEvent × Option String) (base : List (SEvent × Option String)) :
    contextQueue fixed (some doc) base = fixed.toList ++ (doc :: base) := by
  simp [contextQueue]

theorem contextQueue_off (base : List (SEvent × Option String)) :
    contextQueue none none base = base := rfl

/-- Wrap a queue with optional `static_docs` head (for KV prefix-cache coherence) and refreshed documents before delivery.
When both are `none`, returns `base` unchanged (off is today). -/
def withDocBlocks (staticHead : Option (SEvent × Option String))
    (base : List (SEvent × Option String))
    (dynamicTail : Option (SEvent × Option String)) : List (SEvent × Option String) :=
  contextQueue staticHead dynamicTail base

/-- Hook-bundled `lung-agent --recover JOURNAL`. -/
def recoverH {m : Type → Type} [Monad m] {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (path : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false)
    (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false)
    (fmt : Cli.OutputFormat := .text) : m UInt32 := do
  let mem ← match ← h.memoryWiring with
    | .ok w => pure w
    | .error line => return ← emitM h.println h.eprintln (refusalOut line)
  let ended ← h.openReadOnly path requireSig
  if let some o := Outcome.outcomeOf ended.toList then
    if fmt == .text then h.println (Outcome.recoverEnded path o)
    h.resendEnded path mem ended.toList requireSig
    return (Outcome.exitOf o).toUInt32
  let (jr, entries) ← h.openFenced path requireSig
  let finish ← h.startBeat jr path
  let (lim, texts, evs, srcs) ← match h.rebuild entries with
    | .ok r => pure r
    | .error err => return ← emitM h.println h.eprintln (RecoverPlan.failedSay err)
  if !ReviewRound.compatible reviewerFlag entries.toList then
    finish
    return ← emitM h.println h.eprintln (refusalOut "journal round profile mismatch")
  let flush ← match ← h.archive jr path mem chatFlag requireSig (some entries.toList) with
    | .ok action => pure action
    | .error line => finish; return ← emitM h.println h.eprintln (refusalOut line)
  let vars ← h.loadVars
  h.resendDocWrites jr mem entries.toList
  let docActive ← h.docHydrationActive mem vars
  let route ← h.resolveThisRoute (some vars) none
  let setup ← h.setupFor lim vars (effectiveNoOrient noOrient docActive) noSkills reviewerFlag chatFlag
  let base := baseOf (← h.getEnv "LUNG_BASE_URL")
  let (env, p) ← h.buildEnv lim route base (← h.apiKey) setup texts jr path srcs none
    (SpendRead.intentOf texts evs) vars mem (h.noteCount entries.toList) sessionFlag chatFlag
  h.setReminders env (Outcome.remindersOf entries.toList)
  let t : Turn := (SessionRound.replayEntries p entries.toList).turn
  h.eprintln (RecoverPlan.replayedSay evs.length path)
  let note ← h.putEnv env interruptedNote
  let (hd, n) := RecoverPlan.handleOf note
  let plan := RecoverPlan.plan t hd n
  plan.said.err.forM h.eprintln
  match plan.drive with
  | none =>
    flush
    finish
    pure 0
  | some settle =>
    let report ← h.newReportRef
    let _ ← h.drive p env (hostOf t settle) report
    flush
    let rep ← h.getReport report
    h.retainFront env mem path (some (texts.getD 1 "", rep.getD "")) requireSig
    finish
    h.printMetrics env
    emitM h.println h.eprintln (endSayFor fmt (← h.getReport report))

/-- Hook-bundled `lung-agent PROMPT` (default command). -/
def runPromptH {m : Type → Type} [Monad m] {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (prompt : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false)
    (noOrient : Bool := false) (noSkills : Bool := false) (crashAfter : Option Nat := none)
    (reviewerFlag : Bool := false) (cacheArg : Option String := none)
    (fmt : Cli.OutputFormat := .text) : m UInt32 := do
  let mem ← match ← h.memoryWiring with
    | .ok w => pure w
    | .error line => return ← emitM h.println h.eprintln (refusalOut line)
  let base := baseOf (← h.getEnv "LUNG_BASE_URL")
  let vars ← h.loadVars
  let route ← h.resolveThisRoute (some vars) cacheArg
  let key ← h.apiKey
  h.eprintln (modelSay route.describe)
  let lim ← match ← h.resolveLimits base key route (some vars) with
    | .ok l => pure l
    | .error line => return ← emitM h.println h.eprintln (refusalOut line)
  let jpath := journalPathOf (← h.getVar vars "LUNG_JOURNAL")
  let jr ← h.openFreshFenced jpath requireSig
  let finish ← h.startBeat jr jpath
  h.registerInstance (← h.getEnv "LUNG_INSTANCE") jpath (← h.getVar vars "LUNG_INBOX")
  h.appendJournal jr (headerEntry lim.toJson.compress)
  let flush ← match ← h.archive jr jpath mem chatFlag requireSig none with
    | .ok action => pure action
    | .error line => finish; return ← emitM h.println h.eprintln (refusalOut line)
  let docActive ← h.docHydrationActive mem vars
  let setup ← h.setupFor lim vars (effectiveNoOrient noOrient docActive) noSkills reviewerFlag chatFlag
  h.cleanNamespace setup
  let (env, p) ← h.buildEnv lim route base key setup #[] jr jpath [] crashAfter prompt vars mem 0 sessionFlag chatFlag
  let _ ← h.putEnv env (h.setupSysText setup)
  let t0 : Turn := startTurn p
  let staticHead ← h.hydrateStatic env mem vars 0
  let first ← h.putEnv env prompt
  let blk ← h.recallCommission env mem prompt 0
  let dynamicTail ← h.hydrateDynamic env mem vars true 0
  let report ← h.newReportRef
  let _ ← h.drive p env (hostOf t0 (withDocBlocks staticHead (h.startQueueOf blk first) dynamicTail)) report
  flush
  let rep ← h.getReport report
  h.retainFront env mem jpath (some (prompt, rep.getD "")) requireSig
  finish
  h.printMetrics env
  emitM h.println h.eprintln (reportOutFor fmt (h.envSession env) jpath (← h.getReport report))

/-- Hook-bundled `lung-agent --continue JOURNAL --message TEXT`. -/
def continueSessionH {m : Type → Type} [Monad m] {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (path message : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false)
    (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false)
    (fmt : Cli.OutputFormat := .text) : m UInt32 := do
  let session := sessionOn (sessionFlag || chatFlag) reviewerFlag
  let ended ← h.openReadOnly path requireSig
  if let some refusal := SessionRound.contRefusal path session ended.toList then
    return ← emitM h.println h.eprintln refusal
  let mem ← match ← h.memoryWiring with
    | .ok w => pure w
    | .error line => return ← emitM h.println h.eprintln (refusalOut line)
  let (jr, entries) ← h.openFenced path requireSig
  let finish ← h.startBeat jr path
  if !ReviewRound.compatible reviewerFlag entries.toList then
    finish
    return ← emitM h.println h.eprintln (refusalOut "journal round profile mismatch")
  let (lim, texts, evs, srcs) ← match h.rebuild entries with
    | .ok r => pure r
    | .error err => return ← emitM h.println h.eprintln (RecoverPlan.failedSay err)
  let some lim := ReviewLaunch.resumeLimits reviewerFlag lim entries.toList | do
    finish
    return ← emitM h.println h.eprintln (refusalOut "reviewer spend exhausted or unknown")
  let flush ← match ← h.archive jr path mem chatFlag requireSig (some entries.toList) with
    | .ok action => pure action
    | .error line => finish; return ← emitM h.println h.eprintln (refusalOut line)
  let vars ← h.loadVars
  let docActive ← h.docHydrationActive mem vars
  let route ← h.resolveThisRoute (some vars) none
  let setup ← h.setupFor lim vars (effectiveNoOrient noOrient docActive) noSkills reviewerFlag chatFlag
  let base := baseOf (← h.getEnv "LUNG_BASE_URL")
  let (env, p) ← h.buildEnv lim route base (← h.apiKey) setup texts jr path srcs none
    (SpendRead.intentOf texts evs) vars mem (h.noteCount entries.toList) sessionFlag chatFlag
  h.setReminders env (Outcome.remindersOf entries.toList)
  let (t, wake) := SessionRound.continueWithBudget p entries.toList chatFlag lim.spend.isSome
  for record in wake do h.appendJournal jr record
  h.eprintln (RecoverPlan.replayedSay evs.length path)
  let payload ← h.putEnv env message
  let (hd, n) := RecoverPlan.handleOf payload
  let cnt ← h.jrCount jr
  let q := SessionRound.continueQueue srcs lim.admitCap (SessionRound.continueId cnt (hash message)) hd n
  let blk ← h.recallRound env mem message cnt
  let dynamicTail ← h.hydrateDynamic env mem vars false cnt
  let report ← h.newReportRef
  let _ ← h.drive p env (hostOf t (withDocBlocks none (h.contQueueOf blk q) dynamicTail)) report
  flush
  finish
  h.printMetrics env
  emitM h.println h.eprintln (reportOutFor fmt (h.envSession env) path (← h.getReport report))

/-- Hook-bundled `lung-agent ARGS` dispatcher. -/
def runH {m : Type → Type} [Monad m] {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef) (args : List String) (imgPrefix : String := "") : m UInt32 := do
  let (cacheArg, args) := Cli.stripCache args
  if let some line := CacheMark.verdict cacheArg then
    return ← emitM h.println h.eprintln (refusalOut line)
  if let some line := ← h.moneyRefusal then
    return ← emitM h.println h.eprintln (refusalOut line)
  let (fmtRes, args) := Cli.stripOutputFormat args
  let fmt ← match fmtRes with
    | .ok f => pure f
    | .error line => return ← emitM h.println h.eprintln (refusalOut line)
  let (noSig, args) := Cli.stripNoSig args
  let (chatFlag, args) := Cli.stripChat args
  let (sessionFlag, args) := Cli.stripSession args
  let (noOrient, args) := Cli.stripNoOrient args
  let (noSkills, args) := Cli.stripNoSkills args
  let (reviewerFlag, args) := Cli.stripReviewer args
  if reviewerFlag && chatFlag then
    return ← emitM h.println h.eprintln (refusalOut "a reviewer requires typed findings, not chat replies")
  let (crashAfter, args) := Cli.stripTestCrashAfter args
  let requireSig := !noSig
  let p := CliPlan.plan (ctxOf (← h.getEnv Policy.profileVar) (← h.getEnv "HOME") (← h.getEnv "LUNG_PI_AUTH")) (Cli.parse args)
  if let some path := p.recover then
    return ← recoverH h path requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag fmt
  if let some prompt := p.prompt then
    let prompt' := if imgPrefix.isEmpty then prompt else imgPrefix ++ prompt
    return ← runPromptH h prompt' requireSig sessionFlag chatFlag noOrient noSkills crashAfter reviewerFlag cacheArg fmt
  if let some file := p.promptFile then
    match ← h.readWhole file with
    | some prompt =>
      let prompt' := if imgPrefix.isEmpty then prompt else imgPrefix ++ prompt
      return ← runPromptH h prompt' requireSig sessionFlag chatFlag noOrient noSkills crashAfter reviewerFlag cacheArg fmt
    | none =>
      return ← emitM h.println h.eprintln (contUnreadable file)
  let mut out := p.said
  if let some kinds := p.models then
    for k in kinds do
      h.println (CliPlan.modelLine k (← h.resolveKindRoute k).describe)
  if let some () := p.limits then
    let route ← h.resolveThisRoute none cacheArg
    let base := baseOf (← h.getEnv "LUNG_BASE_URL")
    let key ← h.apiKey
    match ← h.resolveLimits base key route none with
    | .ok l => out := CliPlan.limitsSay route.model route.copilot.isSome base l.describe
    | .error line => out := refusalOut line
  if let some (path, revisit) := p.reflect then
    unless requireSig && !reviewerFlag && !chatFlag && !sessionFlag && fmt == .text do
      return ← emitM h.println h.eprintln (refusalOut "reflection requires a signed source and private text output")
    return ← h.reflect path revisit
  if let some (path, head) := p.archiveBind then
    if requireSig then
      if ← h.bindArchive path head then
        h.println "archive bound for future rounds only"
        return 0
    return ← emitM h.println h.eprintln (refusalOut "archive handoff refused")
  if let some path := p.verify then return ← h.runVerify path
  if let some path := p.numbers then return ← h.runUsage path requireSig
  if let some path := p.outcome then return ← h.runOutcome path requireSig
  if let some path := p.roundEnd then return ← h.runRoundEnd path requireSig
  if let some (path, n) := p.chatEvents then return ← h.runChatEvents path n requireSig
  if let some path := p.review then return ← h.runReview path requireSig
  if let some (path, json) := p.close then return ← h.runClose path json requireSig
  if let some (path, file) := p.closeOf then
    match ← h.readWhole file with
    | some json => return ← h.runClose path json requireSig
    | none => return ← emitM h.println h.eprintln (closeUnreadable file)
  if let some (path, msg) := p.cont then
    let msg' := if imgPrefix.isEmpty then msg else imgPrefix ++ msg
    return ← continueSessionH h path msg' requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag fmt
  if let some (path, file) := p.contFile then
    match ← h.readWhole file with
    | some msg => return ← continueSessionH h path msg requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag fmt
    | none => return ← emitM h.println h.eprintln (contUnreadable file)
  if let some (setName, stateFile) := p.judge then return ← h.runJudge setName stateFile
  if let some itemFile := p.route then return ← h.runRoute itemFile
  if let some () := p.ls then return ← h.runLs
  if let some id := p.retire then out := CliPlan.retireSay id (← h.runRetire id)
  if let some (id, why) := p.stop then
    let res := match ← h.runStop id why with | .ok _ => none | .error m => some m
    out := CliPlan.stopSay id res
  if let some d := p.stopAll then
    out := CliPlan.stopAllSay (← h.runStopAll d)
  if let some (arg, from_) := p.watch then return ← h.runWatch arg from_ requireSig
  if let some prof := p.login then h.runLogin prof
  if let some (prof, path) := p.importPi then h.runImportPi prof path
  if let some prof := p.authStatus then out := CliPlan.authStatusSay prof (← h.runAuthStatus prof)
  if let some () := p.acp then return ← h.runAcp
  emitM h.println h.eprintln out

/-! ### Hook-bundle theorems and non-vacuity witnesses (`CoreMainHooks`) -/

theorem recoverH_memory_error {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (line : String) (hmem : h.memoryWiring = pure (.error line))
    (path : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool) :
    recoverH h path requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag =
      emitM h.println h.eprintln (refusalOut line) := by
  simp [recoverH, hmem]

theorem recoverH_already_ended {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (w : Option Wiring) (hmem : h.memoryWiring = pure (.ok w))
    (path : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool)
    (ended : Array Entry) (hopen : h.openReadOnly path requireSig = pure ended)
    (o : VbmWork.Outcome) (ho : Outcome.outcomeOf ended.toList = some o) :
    recoverH h path requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag =
      (do h.println (Outcome.recoverEnded path o)
          h.resendEnded path w ended.toList requireSig
          pure (Outcome.exitOf o).toUInt32) := by
  simp [recoverH, hmem, hopen, ho]

theorem recoverH_rebuild_error {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (w : Option Wiring) (hmem : h.memoryWiring = pure (.ok w))
    (path : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool)
    (ended : Array Entry) (hopen : h.openReadOnly path requireSig = pure ended)
    (ho : Outcome.outcomeOf ended.toList = none)
    (jr : Jr) (entries : Array Entry) (hfenced : h.openFenced path requireSig = pure (jr, entries))
    (fin : m Unit) (hbeat : h.startBeat jr path = pure fin)
    (err : String) (hreb : h.rebuild entries = .error err) :
    recoverH h path requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag =
      emitM h.println h.eprintln (RecoverPlan.failedSay err) := by
  simp [recoverH, hmem, hopen, ho, hfenced, hbeat, hreb]

theorem runPromptH_memory_error {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (line : String) (hmem : h.memoryWiring = pure (.error line))
    (prompt : String) (requireSig sessionFlag chatFlag noOrient noSkills : Bool)
    (crashAfter : Option Nat) (reviewerFlag : Bool) (cacheArg : Option String) :
    runPromptH h prompt requireSig sessionFlag chatFlag noOrient noSkills crashAfter reviewerFlag cacheArg =
      emitM h.println h.eprintln (refusalOut line) := by
  simp [runPromptH, hmem]

theorem runPromptH_limits_error {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (w : Option Wiring) (hmem : h.memoryWiring = pure (.ok w))
    (baseOpt : Option String) (hbase : h.getEnv "LUNG_BASE_URL" = pure baseOpt)
    (vars : Vars) (hvars : h.loadVars = pure vars)
    (route : Policy.Route) (cacheArg : Option String) (hroute : h.resolveThisRoute (some vars) cacheArg = pure route)
    (key : String) (hkey : h.apiKey = pure key)
    (line : String) (hlim : h.resolveLimits (baseOf baseOpt) key route (some vars) = pure (.error line))
    (prompt : String) (requireSig sessionFlag chatFlag noOrient noSkills : Bool)
    (crashAfter : Option Nat) (reviewerFlag : Bool) :
    runPromptH h prompt requireSig sessionFlag chatFlag noOrient noSkills crashAfter reviewerFlag cacheArg =
      (do h.eprintln (modelSay route.describe)
          emitM h.println h.eprintln (refusalOut line)) := by
  simp [runPromptH, hmem, hbase, hvars, hroute, hkey, hlim]

theorem continueSessionH_refused {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (path message : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool)
    (ended : Array Entry) (hopen : h.openReadOnly path requireSig = pure ended)
    (refusal : CliPlan.Output)
    (href : SessionRound.contRefusal path (sessionOn (sessionFlag || chatFlag) reviewerFlag) ended.toList = some refusal) :
    continueSessionH h path message requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag =
      emitM h.println h.eprintln refusal := by
  simp [continueSessionH, hopen, href]

theorem continueSessionH_memory_error {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (path message : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool)
    (ended : Array Entry) (hopen : h.openReadOnly path requireSig = pure ended)
    (href : SessionRound.contRefusal path (sessionOn (sessionFlag || chatFlag) reviewerFlag) ended.toList = none)
    (line : String) (hmem : h.memoryWiring = pure (.error line)) :
    continueSessionH h path message requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag =
      emitM h.println h.eprintln (refusalOut line) := by
  simp [continueSessionH, hopen, href, hmem]

theorem runH_cache_error {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (args : List String) (line : String)
    (hver : CacheMark.verdict (Cli.stripCache args).1 = some line) :
    runH h args = emitM h.println h.eprintln (refusalOut line) := by
  simp [runH, hver]

theorem runH_money_error {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (args : List String)
    (hver : CacheMark.verdict (Cli.stripCache args).1 = none)
    (line : String) (hmoney : h.moneyRefusal = pure (some line)) :
    runH h args = emitM h.println h.eprintln (refusalOut line) := by
  simp [runH, hver, hmoney]

private def sampleCoreMainHooks
    (mem : Except String (Option Unit) := .ok none)
    (money : Option String := none)
    (lim : Except String RunLimits.Limits := .ok {}) :
    CoreMainHooks Id Unit Unit Unit Unit Bool (Option String) :=
  { println := fun _ => ()
    eprintln := fun _ => ()
    getEnv := fun _ => none
    readWhole := fun _ => none
    memoryWiring := mem
    apiKey := "k"
    moneyRefusal := money
    openReadOnly := fun _ _ => #[]
    openFenced := fun _ _ => ((), #[])
    openFreshFenced := fun _ _ => ()
    appendJournal := fun _ _ => ()
    jrCount := fun _ => 0
    startBeat := fun _ _ => pure ()
    rebuild := fun _ => .error "empty"
    loadVars := ()
    getVar := fun _ _ => none
    resolveThisRoute := fun _ _ => { model := "m", source := "test", copilot := none }
    resolveKindRoute := fun _ => { model := "m", source := "test", copilot := none }
    resolveLimits := fun _ _ _ _ => lim
    setupFor := fun _ _ _ _ _ _ => ()
    cleanNamespace := fun _ => ()
    setupSysText := fun _ => ""
    buildEnv := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ s c =>
      let lim0 : Limits :=
        { window := 1000, reserve := 100, admitCap := 100, followCap := 100,
          budget := 100, spendCap := 100, turnsPerMin := 10, quotaPerHour := 100 }
      (s || c, { id := 0, reg := { known := fun _ => false, valid := fun _ _ => true }, limits := lim0, rules := [],
                  route := 0, memoryScope := 0, kids := [], gateRounds := 0 })
    envSession := fun s => s
    setReminders := fun _ _ => ()
    putEnv := fun _ _ => .ref 1 1
    newReportRef := none
    getReport := fun r => r
    drive := fun _ _ h _ => h.turn
    printMetrics := fun _ => ()
    recallCommission := fun _ _ _ _ => none
    recallRound := fun _ _ _ _ => none
    startQueueOf := fun _ first => startQueue first
    contQueueOf := fun _ q => q
    noteCount := fun _ => 0
    retainFront := fun _ _ _ _ _ => ()
    resendEnded := fun _ _ _ _ => ()
    registerInstance := fun _ _ _ => ()
    runVerify := fun _ => 0
    bindArchive := fun _ _ => false
    reflect := fun _ _ => 2
    runUsage := fun _ _ => 0
    runOutcome := fun _ _ => 0
    runRoundEnd := fun _ _ => 0
    runChatEvents := fun _ _ _ => 0
    runReview := fun _ _ => 0
    runClose := fun _ _ _ => 0
    runJudge := fun _ _ => 0
    runRoute := fun _ => 0
    runLs := 0
    runRetire := fun _ => false
    runStop := fun _ _ => .ok ()
    runStopAll := fun _ => []
    runWatch := fun _ _ _ => 0
    runLogin := fun _ => ()
    runImportPi := fun _ _ => ()
    runAuthStatus := fun _ => none
    runAcp := 0
    docHydrationActive := fun _ _ => false
    hydrateStatic := fun _ _ _ _ => none
    hydrateDynamic := fun _ _ _ _ _ => none
    resendDocWrites := fun _ _ _ => ()
    archive := fun _ _ _ _ _ _ => .ok () }

#guard Id.run (recoverH (sampleCoreMainHooks (mem := .error "bad mem")) "j") == 2
#guard Id.run (runPromptH (sampleCoreMainHooks (lim := .error "bad lim")) "hi") == 2
#guard Id.run (continueSessionH (sampleCoreMainHooks) "j" "msg") == 1
#guard Id.run (runH (sampleCoreMainHooks (money := some "bad money")) ["hi"]) == 2
#guard Id.run (runH (sampleCoreMainHooks) ["--cache", "bogus", "hi"]) == 2

theorem effectiveNoOrient_false_false : effectiveNoOrient false false = false := rfl
theorem effectiveNoOrient_true (noOrient : Bool) : effectiveNoOrient noOrient true = true := by
  cases noOrient <;> rfl
theorem effectiveNoOrient_flag (docActive : Bool) : effectiveNoOrient true docActive = true := rfl

theorem withDocBlocks_none (base : List (SEvent × Option String)) :
    withDocBlocks none base none = base := by
  exact contextQueue_off base

theorem withDocBlocks_order (sh : SEvent × Option String) (base : List (SEvent × Option String))
    (dt : SEvent × Option String) :
    withDocBlocks (some sh) base (some dt) = sh :: dt :: base := rfl

theorem recoverH_zero_disk_orient {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (w : Option Wiring) (hmem : h.memoryWiring = pure (.ok w))
    (path : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool)
    (ended : Array Entry) (hopen : h.openReadOnly path requireSig = pure ended)
    (ho : Outcome.outcomeOf ended.toList = none)
    (jr : Jr) (entries : Array Entry) (hfenced : h.openFenced path requireSig = pure (jr, entries))
    (fin : m Unit) (hbeat : h.startBeat jr path = pure fin)
    (lim : RunLimits.Limits) (texts : Array String) (evs : List SEvent) (srcs : List String)
    (hreb : h.rebuild entries = .ok (lim, texts, evs, srcs))
    (vars : Vars) (hvars : h.loadVars = pure vars)
    (flush : m Unit) (ha : h.archive jr path w chatFlag requireSig (some entries.toList) = pure (.ok flush))
    (hres : h.resendDocWrites jr w entries.toList = pure ())
    (hdoc : h.docHydrationActive w vars = pure true)
    (route : Policy.Route) (hroute : h.resolveThisRoute (some vars) none = pure route)
    (setup : Setup) (hsetup : h.setupFor lim vars true noSkills reviewerFlag chatFlag = pure setup)
    (baseOpt : Option String) (hbase : h.getEnv "LUNG_BASE_URL" = pure baseOpt)
    (key : String) (hkey : h.apiKey = pure key)
    (env : Env) (p : Profile)
    (henv : h.buildEnv lim route (baseOf baseOpt) key setup texts jr path srcs none
      (SpendRead.intentOf texts evs) vars w (h.noteCount entries.toList) sessionFlag chatFlag = pure (env, p))
    (hrem : h.setReminders env (Outcome.remindersOf entries.toList) = pure ())
    (hrep : h.eprintln (RecoverPlan.replayedSay evs.length path) = pure ())
    (note : Payload) (hnote : h.putEnv env interruptedNote = pure note)
    (hplan : (RecoverPlan.plan (SessionRound.replayEntries p entries.toList).turn (RecoverPlan.handleOf note).1 (RecoverPlan.handleOf note).2).drive = none) :
    recoverH h path requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag =
      if !ReviewRound.compatible reviewerFlag entries.toList then
        (do fin; emitM h.println h.eprintln (refusalOut "journal round profile mismatch"))
      else (do
          (RecoverPlan.plan (SessionRound.replayEntries p entries.toList).turn (RecoverPlan.handleOf note).1 (RecoverPlan.handleOf note).2).said.err.forM h.eprintln
          flush
          fin
          pure 0) := by
  simp [recoverH, hmem, hopen, ho, hfenced, hbeat, hreb, ha, hvars, hres, hdoc, hroute, effectiveNoOrient_true,
    hsetup, hbase, hkey, henv, hrem, hrep, hnote, hplan]

theorem runPromptH_doc_hydration_off_is_today {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef : Type}
    (h : CoreMainHooks m Wiring Jr Vars Setup Env ReportRef)
    (w : Option Wiring) (hmem : h.memoryWiring = pure (.ok w))
    (baseOpt : Option String) (hbase : h.getEnv "LUNG_BASE_URL" = pure baseOpt)
    (vars : Vars) (hvars : h.loadVars = pure vars)
    (route : Policy.Route) (cacheArg : Option String) (hroute : h.resolveThisRoute (some vars) cacheArg = pure route)
    (key : String) (hkey : h.apiKey = pure key)
    (hsay : h.eprintln (modelSay route.describe) = pure ())
    (lim : RunLimits.Limits) (hlim : h.resolveLimits (baseOf baseOpt) key route (some vars) = pure (.ok lim))
    (jopt : Option String) (hjvar : h.getVar vars "LUNG_JOURNAL" = pure jopt)
    (jr : Jr) (requireSig : Bool) (hfresh : h.openFreshFenced (journalPathOf jopt) requireSig = pure jr)
    (fin : m Unit) (hbeat : h.startBeat jr (journalPathOf jopt) = pure fin)
    (instOpt : Option String) (hinst : h.getEnv "LUNG_INSTANCE" = pure instOpt)
    (inboxOpt : Option String) (hinbox : h.getVar vars "LUNG_INBOX" = pure inboxOpt)
    (hreg : h.registerInstance instOpt (journalPathOf jopt) inboxOpt = pure ())
    (happ : h.appendJournal jr (headerEntry lim.toJson.compress) = pure ())
    (hdoc : h.docHydrationActive w vars = pure false)
    (noOrient noSkills reviewerFlag sessionFlag chatFlag : Bool) (crashAfter : Option Nat)
    (flush : m Unit) (ha : h.archive jr (journalPathOf jopt) w chatFlag requireSig none = pure (.ok flush))
    (setup : Setup) (hsetup : h.setupFor lim vars noOrient noSkills reviewerFlag chatFlag = pure setup)
    (hclean : h.cleanNamespace setup = pure ())
    (prompt : String) (env : Env) (p : Profile)
    (henv : h.buildEnv lim route (baseOf baseOpt) key setup #[] jr (journalPathOf jopt) [] crashAfter
      prompt vars w 0 sessionFlag chatFlag = pure (env, p))
    (sysP : Payload) (hsys : h.putEnv env (h.setupSysText setup) = pure sysP)
    (hsh : h.hydrateStatic env w vars 0 = pure none)
    (first : Payload) (hfirst : h.putEnv env prompt = pure first)
    (blk : Option (SEvent × Option String)) (hblk : h.recallCommission env w prompt 0 = pure blk)
    (hdt : h.hydrateDynamic env w vars true 0 = pure none)
    (repRef : ReportRef) (hnew : h.newReportRef = pure repRef)
    (tEnd : Turn) (hdrive : h.drive p env (hostOf (startTurn p) (h.startQueueOf blk first)) repRef = pure tEnd) :
    runPromptH h prompt requireSig sessionFlag chatFlag noOrient noSkills crashAfter reviewerFlag cacheArg =
      (do flush
          let rep ← h.getReport repRef
          h.retainFront env w (journalPathOf jopt) (some (prompt, rep.getD "")) requireSig
          fin
          h.printMetrics env
          emitM h.println h.eprintln (reportOutFor .text (h.envSession env) (journalPathOf jopt) (← h.getReport repRef))) := by
  simp [runPromptH, hmem, hbase, hvars, hroute, hkey, hsay, hlim, hjvar, hfresh, hbeat, hinst, hinbox,
    hreg, happ, ha, hdoc, effectiveNoOrient, hsetup, hclean, henv, hsys, hsh, hfirst,
    hblk, hdt, hnew, withDocBlocks_none, hdrive]

example :
    effectiveNoOrient false false = false ∧
    effectiveNoOrient false true = true ∧
    withDocBlocks none [(.deliver .owner ⟨1, .ref 1 1⟩, none)] none = [(.deliver .owner ⟨1, .ref 1 1⟩, none)] ∧
    withDocBlocks (some (.memoryReply 0 2 3, none)) [(.deliver .owner ⟨1, .ref 1 1⟩, none)] (some (.memoryReply 1 4 5, none)) =
      [(.memoryReply 0 2 3, none), (.memoryReply 1 4 5, none), (.deliver .owner ⟨1, .ref 1 1⟩, none)] := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Command & hook-bundle wrappers (`closeFileM`, `reviewJournalM`, `watchM`, `mkCoreMainHooks`) -/

/-- Monadic `close JOURNAL --outcome-file PATH` wrapper: reads `file` whole via `readWhole`, calling `closeJournal`
when readable (`some json`) or emitting `closeUnreadable file` when unreadable (`none`). -/
def closeFileM {m : Type → Type} [Monad m]
    (readWhole : String → m (Option String))
    (closeJournal : String → String → Bool → m UInt32)
    (emit : CliPlan.Output → m UInt32)
    (path file : String) (requireSig : Bool := true) : m UInt32 := do
  match ← readWhole file with
  | some json => closeJournal path json requireSig
  | none => emit (closeUnreadable file)

/-- Monadic `review JOURNAL` wrapper: delegates to `readJournal path CliPlan.reviewSay requireSig`. -/
def reviewJournalM {m : Type → Type}
    (readJournal : String → (List Entry → CliPlan.Output) → Bool → m UInt32)
    (path : String) (requireSig : Bool := true) : m UInt32 :=
  readJournal path CliPlan.reviewSay requireSig

/-- Monadic `watch` wrapper: resolves `arg` against `listInstances` via `Instances.journalOf`,
then delegates to `readJournal path (CliPlan.watchSay from_) requireSig`. -/
def watchM {m : Type → Type} [Monad m]
    (listInstances : m (Array (Instances.Instance × Bool)))
    (readJournal : String → (List Entry → CliPlan.Output) → Bool → m UInt32)
    (arg : String) (from_ : Nat) (requireSig : Bool := true) : m UInt32 := do
  let rows ← listInstances
  let path := Instances.journalOf rows.toList arg
  readJournal path (CliPlan.watchSay from_) requireSig

/-- Assemble `CoreMainHooks` from raw I/O port callbacks, keeping `varsOpt` branching,
`cleanNamespace` sandbox-store check, `recallCommission`/`recallRound` moment tagging,
`registerInstance` index-name/inbox wiring, `runStopAll` `stopAllBelow` resolution, and
`runAuthStatus` string formatting inside the specification. -/
def mkCoreMainHooks {m : Type → Type} [Monad m]
    {Wiring Jr Vars Setup Env ReportRef FilePath Login : Type}
    (println eprintln : String → m Unit)
    (getEnv : String → m (Option String))
    (readWhole : String → m (Option String))
    (memoryWiring : m (Except String (Option Wiring)))
    (apiKey : m String)
    (moneyRefusal : (String → m (Option String)) → m (Option String))
    (openReadOnly : String → Bool → m (Array Entry))
    (openFenced : String → Bool → m (Jr × Array Entry))
    (openFreshFenced : String → Bool → m Jr)
    (appendJournal : Jr → Entry → m Unit)
    (jrCount : Jr → m Nat)
    (startBeat : Jr → String → m (m Unit))
    (rebuild : Array Entry → Except String (RunLimits.Limits × Array String × List SEvent × List String))
    (loadVars : m Vars)
    (getVar : Vars → String → m (Option String))
    (thisKind : m Policy.Kind)
    (resolveRoute : Policy.Kind → (String → m (Option String)) → Option String → m Policy.Route)
    (resolveLimitsWith : String → String → String → Option String → (String → m (Option String)) → Option String → m (Except String RunLimits.Limits))
    (setupFor : RunLimits.Limits → Vars → Bool → Bool → Bool → Bool → m Setup)
    (setupStore : Setup → Option String)
    (removeFile : String → m Unit)
    (setupSysText : Setup → String)
    (buildEnvWith : RunLimits.Limits → Policy.Route → String → String → Setup → Array String → Jr → String →
                    List String → Option Nat → String → (String → m (Option String)) → Option Wiring → Nat → Bool → Bool → m (Env × Profile))
    (envSession : Env → Bool)
    (setReminders : Env → Outcome.Reminders → m Unit)
    (putEnv : Env → String → m Payload)
    (newReportRef : m ReportRef)
    (getReport : ReportRef → m (Option String))
    (drive : Profile → Env → Host → ReportRef → m Turn)
    (printMetrics : Env → m Unit)
    (recallFront : Env → Option Wiring → MemoryPlan.Moment → String → Nat → m (Option (SEvent × Option String)))
    (startQueueOf : Option (SEvent × Option String) → Payload → List (SEvent × Option String))
    (contQueueOf : Option (SEvent × Option String) → List (SEvent × Option String) → List (SEvent × Option String))
    (noteCount : List Entry → Nat)
    (retainFront : Env → Option Wiring → String → Option (String × String) → Bool → m Unit)
    (resendEnded : String → Option Wiring → List Entry → Bool → m Unit)
    (instancesHome : m FilePath)
    (filePathStr : FilePath → String)
    (registerInst : FilePath → String → String → String → m Unit)
    (runVerify : String → m UInt32)
    (runUsage : String → Bool → m UInt32)
    (runOutcome : String → Bool → m UInt32)
    (runRoundEnd : String → Bool → m UInt32)
    (runChatEvents : String → Nat → Bool → m UInt32)
    (runReview : String → Bool → m UInt32)
    (runClose : String → String → Bool → m UInt32)
    (runJudge : String → String → m UInt32)
    (runRoute : String → m UInt32)
    (lsRows : FilePath → m UInt32)
    (retireInst : FilePath → String → m Bool)
    (stopInst : FilePath → String → String → m (Except String Unit))
    (stopAllInst : FilePath → String → m (List String))
    (runWatch : String → Nat → Bool → m UInt32)
    (runLogin : String → m Unit)
    (runImportPi : String → String → m Unit)
    (loadCopilot : String → m (Option Login))
    (loginToString : Login → String)
    (runAcp : m UInt32 := pure 0)
    (docHydrationActive : Option Wiring → (String → m (Option String)) → m Bool := fun _ _ => pure false)
    (hydrateStatic : Env → Option Wiring → (String → m (Option String)) → Nat → m (Option (SEvent × Option String)) := fun _ _ _ _ => pure none)
    (hydrateDynamic : Env → Option Wiring → (String → m (Option String)) → Bool → Nat → m (Option (SEvent × Option String)) := fun _ _ _ _ _ => pure none)
    (resendDocWrites : Jr → Option Wiring → List Entry → m Unit := fun _ _ _ => pure ())
    (archive : Jr → String → Option Wiring → Bool → Bool → Option (List Entry) → m (Except String (m Unit)) :=
      fun _ _ _ _ _ _ => pure (.ok (pure ())))
    (bindArchive : String → String → m Bool := fun _ _ => pure false) :
    CoreMainHooks m Wiring Jr Vars Setup Env ReportRef where
  println := println
  eprintln := eprintln
  getEnv := getEnv
  readWhole := readWhole
  memoryWiring := memoryWiring
  apiKey := apiKey
  moneyRefusal := moneyRefusal getEnv
  openReadOnly := openReadOnly
  openFenced := openFenced
  openFreshFenced := openFreshFenced
  appendJournal := appendJournal
  jrCount := jrCount
  startBeat := startBeat
  rebuild := rebuild
  loadVars := loadVars
  getVar := getVar
  resolveThisRoute := fun varsOpt cacheArg => do
    let k ← thisKind
    match varsOpt with
    | some v => resolveRoute k (getVar v) cacheArg
    | none => resolveRoute k getEnv cacheArg
  resolveKindRoute := fun k => resolveRoute k getEnv none
  resolveLimits := fun base key route varsOpt =>
    match varsOpt with
    | some v => resolveLimitsWith base key route.model route.copilot (getVar v) route.cache
    | none => resolveLimitsWith base key route.model route.copilot getEnv route.cache
  setupFor := setupFor
  cleanNamespace := fun setup => do
    if let some store := setupStore setup then
      removeFile (RoleSetup.staleNamespace store)
  setupSysText := setupSysText
  buildEnv := fun lim route base key setup texts jr jpath seen crashAfter intent vars mem priorNotes sessionFlag chatFlag =>
    buildEnvWith lim route base key setup texts jr jpath seen crashAfter intent (getVar vars) mem priorNotes sessionFlag chatFlag
  envSession := envSession
  setReminders := setReminders
  putEnv := putEnv
  newReportRef := newReportRef
  getReport := getReport
  drive := drive
  printMetrics := printMetrics
  recallCommission := fun env w msg key => recallFront env w .commission msg key
  recallRound := fun env w msg key => recallFront env w .round msg key
  startQueueOf := startQueueOf
  contQueueOf := contQueueOf
  noteCount := noteCount
  retainFront := retainFront
  resendEnded := resendEnded
  registerInstance := fun instOpt jpath inboxOpt => do
    let home ← instancesHome
    let k ← thisKind
    registerInst home (Mesh.indexName instOpt k.name) jpath (Instances.inboxOf inboxOpt jpath)
  runVerify := runVerify
  bindArchive := bindArchive
  reflect := fun _ _ => pure 2
  runUsage := runUsage
  runOutcome := runOutcome
  runRoundEnd := runRoundEnd
  runChatEvents := runChatEvents
  runReview := runReview
  runClose := runClose
  runJudge := runJudge
  runRoute := runRoute
  runLs := do lsRows (← instancesHome)
  runRetire := fun id => do retireInst (← instancesHome) id
  runStop := fun id why => do stopInst (← instancesHome) id why
  runStopAll := fun d => do
    let home ← instancesHome
    stopAllInst home (stopAllBelow d (filePathStr home))
  runWatch := runWatch
  runLogin := runLogin
  runImportPi := runImportPi
  runAuthStatus := fun prof => do pure ((← loadCopilot prof).map loginToString)
  runAcp := runAcp
  docHydrationActive := fun w vars => docHydrationActive w (getVar vars)
  hydrateStatic := fun env w vars key => hydrateStatic env w (getVar vars) key
  hydrateDynamic := fun env w vars isCommission key => hydrateDynamic env w (getVar vars) isCommission key
  resendDocWrites := resendDocWrites
  archive := archive

/-! ### Theorems and non-vacuity witnesses for `closeFileM`, `reviewJournalM`, `watchM`, and `mkCoreMainHooks` -/

theorem closeFileM_some {m : Type → Type} [Monad m] [LawfulMonad m]
    (readWhole : String → m (Option String))
    (closeJournal : String → String → Bool → m UInt32)
    (emit : CliPlan.Output → m UInt32)
    (path file json : String) (requireSig : Bool)
    (hread : readWhole file = pure (some json)) :
    closeFileM readWhole closeJournal emit path file requireSig = closeJournal path json requireSig := by
  simp [closeFileM, hread]

theorem closeFileM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (readWhole : String → m (Option String))
    (closeJournal : String → String → Bool → m UInt32)
    (emit : CliPlan.Output → m UInt32)
    (path file : String) (requireSig : Bool)
    (hread : readWhole file = pure none) :
    closeFileM readWhole closeJournal emit path file requireSig = emit (closeUnreadable file) := by
  simp [closeFileM, hread]

theorem reviewJournalM_eq {m : Type → Type}
    (readJournal : String → (List Entry → CliPlan.Output) → Bool → m UInt32)
    (path : String) (requireSig : Bool) :
    reviewJournalM readJournal path requireSig = readJournal path CliPlan.reviewSay requireSig := rfl

theorem watchM_eq {m : Type → Type} [Monad m] [LawfulMonad m]
    (rows : Array (Instances.Instance × Bool))
    (readJournal : String → (List Entry → CliPlan.Output) → Bool → m UInt32)
    (arg : String) (from_ : Nat) (requireSig : Bool) :
    watchM (pure rows) readJournal arg from_ requireSig =
      readJournal (Instances.journalOf rows.toList arg) (CliPlan.watchSay from_) requireSig := by
  simp [watchM]

theorem mkCoreMainHooks_cleanNamespace_none {m : Type → Type} [Monad m] [LawfulMonad m]
    {Wiring Jr Vars Setup Env ReportRef FilePath Login : Type}
    (println eprintln : String → m Unit)
    (getEnv : String → m (Option String))
    (readWhole : String → m (Option String))
    (memoryWiring : m (Except String (Option Wiring)))
    (apiKey : m String)
    (moneyRefusal : (String → m (Option String)) → m (Option String))
    (openReadOnly : String → Bool → m (Array Entry))
    (openFenced : String → Bool → m (Jr × Array Entry))
    (openFreshFenced : String → Bool → m Jr)
    (appendJournal : Jr → Entry → m Unit)
    (jrCount : Jr → m Nat)
    (startBeat : Jr → String → m (m Unit))
    (rebuild : Array Entry → Except String (RunLimits.Limits × Array String × List SEvent × List String))
    (loadVars : m Vars)
    (getVar : Vars → String → m (Option String))
    (thisKind : m Policy.Kind)
    (resolveRoute : Policy.Kind → (String → m (Option String)) → Option String → m Policy.Route)
    (resolveLimitsWith : String → String → String → Option String → (String → m (Option String)) → Option String → m (Except String RunLimits.Limits))
    (setupFor : RunLimits.Limits → Vars → Bool → Bool → Bool → Bool → m Setup)
    (setupStore : Setup → Option String)
    (removeFile : String → m Unit)
    (setupSysText : Setup → String)
    (buildEnvWith : RunLimits.Limits → Policy.Route → String → String → Setup → Array String → Jr → String →
                    List String → Option Nat → String → (String → m (Option String)) → Option Wiring → Nat → Bool → Bool → m (Env × Profile))
    (envSession : Env → Bool)
    (setReminders : Env → Outcome.Reminders → m Unit)
    (putEnv : Env → String → m Payload)
    (newReportRef : m ReportRef)
    (getReport : ReportRef → m (Option String))
    (drive : Profile → Env → Host → ReportRef → m Turn)
    (printMetrics : Env → m Unit)
    (recallFront : Env → Option Wiring → MemoryPlan.Moment → String → Nat → m (Option (SEvent × Option String)))
    (startQueueOf : Option (SEvent × Option String) → Payload → List (SEvent × Option String))
    (contQueueOf : Option (SEvent × Option String) → List (SEvent × Option String) → List (SEvent × Option String))
    (noteCount : List Entry → Nat)
    (retainFront : Env → Option Wiring → String → Option (String × String) → Bool → m Unit)
    (resendEnded : String → Option Wiring → List Entry → Bool → m Unit)
    (instancesHome : m FilePath)
    (filePathStr : FilePath → String)
    (registerInst : FilePath → String → String → String → m Unit)
    (runVerify : String → m UInt32)
    (runUsage : String → Bool → m UInt32)
    (runOutcome : String → Bool → m UInt32)
    (runRoundEnd : String → Bool → m UInt32)
    (runChatEvents : String → Nat → Bool → m UInt32)
    (runReview : String → Bool → m UInt32)
    (runClose : String → String → Bool → m UInt32)
    (runJudge : String → String → m UInt32)
    (runRoute : String → m UInt32)
    (lsRows : FilePath → m UInt32)
    (retireInst : FilePath → String → m Bool)
    (stopInst : FilePath → String → String → m (Except String Unit))
    (stopAllInst : FilePath → String → m (List String))
    (runWatch : String → Nat → Bool → m UInt32)
    (runLogin : String → m Unit)
    (runImportPi : String → String → m Unit)
    (loadCopilot : String → m (Option Login))
    (loginToString : Login → String)
    (setup : Setup) (hs : setupStore setup = none) :
    (mkCoreMainHooks println eprintln getEnv readWhole memoryWiring apiKey moneyRefusal
      openReadOnly openFenced openFreshFenced appendJournal jrCount startBeat rebuild loadVars getVar
      thisKind resolveRoute resolveLimitsWith setupFor setupStore removeFile setupSysText
      buildEnvWith envSession setReminders putEnv newReportRef getReport drive printMetrics recallFront
      startQueueOf contQueueOf noteCount retainFront resendEnded instancesHome filePathStr registerInst
      runVerify runUsage runOutcome runRoundEnd runChatEvents runReview runClose runJudge runRoute
      lsRows retireInst stopInst stopAllInst runWatch runLogin runImportPi loadCopilot loginToString).cleanNamespace setup = pure () := by
  simp [mkCoreMainHooks, hs]

theorem mkCoreMainHooks_cleanNamespace_some {m : Type → Type} [Monad m]
    {Wiring Jr Vars Setup Env ReportRef FilePath Login : Type}
    (println eprintln : String → m Unit)
    (getEnv : String → m (Option String))
    (readWhole : String → m (Option String))
    (memoryWiring : m (Except String (Option Wiring)))
    (apiKey : m String)
    (moneyRefusal : (String → m (Option String)) → m (Option String))
    (openReadOnly : String → Bool → m (Array Entry))
    (openFenced : String → Bool → m (Jr × Array Entry))
    (openFreshFenced : String → Bool → m Jr)
    (appendJournal : Jr → Entry → m Unit)
    (jrCount : Jr → m Nat)
    (startBeat : Jr → String → m (m Unit))
    (rebuild : Array Entry → Except String (RunLimits.Limits × Array String × List SEvent × List String))
    (loadVars : m Vars)
    (getVar : Vars → String → m (Option String))
    (thisKind : m Policy.Kind)
    (resolveRoute : Policy.Kind → (String → m (Option String)) → Option String → m Policy.Route)
    (resolveLimitsWith : String → String → String → Option String → (String → m (Option String)) → Option String → m (Except String RunLimits.Limits))
    (setupFor : RunLimits.Limits → Vars → Bool → Bool → Bool → Bool → m Setup)
    (setupStore : Setup → Option String)
    (removeFile : String → m Unit)
    (setupSysText : Setup → String)
    (buildEnvWith : RunLimits.Limits → Policy.Route → String → String → Setup → Array String → Jr → String →
                    List String → Option Nat → String → (String → m (Option String)) → Option Wiring → Nat → Bool → Bool → m (Env × Profile))
    (envSession : Env → Bool)
    (setReminders : Env → Outcome.Reminders → m Unit)
    (putEnv : Env → String → m Payload)
    (newReportRef : m ReportRef)
    (getReport : ReportRef → m (Option String))
    (drive : Profile → Env → Host → ReportRef → m Turn)
    (printMetrics : Env → m Unit)
    (recallFront : Env → Option Wiring → MemoryPlan.Moment → String → Nat → m (Option (SEvent × Option String)))
    (startQueueOf : Option (SEvent × Option String) → Payload → List (SEvent × Option String))
    (contQueueOf : Option (SEvent × Option String) → List (SEvent × Option String) → List (SEvent × Option String))
    (noteCount : List Entry → Nat)
    (retainFront : Env → Option Wiring → String → Option (String × String) → Bool → m Unit)
    (resendEnded : String → Option Wiring → List Entry → Bool → m Unit)
    (instancesHome : m FilePath)
    (filePathStr : FilePath → String)
    (registerInst : FilePath → String → String → String → m Unit)
    (runVerify : String → m UInt32)
    (runUsage : String → Bool → m UInt32)
    (runOutcome : String → Bool → m UInt32)
    (runRoundEnd : String → Bool → m UInt32)
    (runChatEvents : String → Nat → Bool → m UInt32)
    (runReview : String → Bool → m UInt32)
    (runClose : String → String → Bool → m UInt32)
    (runJudge : String → String → m UInt32)
    (runRoute : String → m UInt32)
    (lsRows : FilePath → m UInt32)
    (retireInst : FilePath → String → m Bool)
    (stopInst : FilePath → String → String → m (Except String Unit))
    (stopAllInst : FilePath → String → m (List String))
    (runWatch : String → Nat → Bool → m UInt32)
    (runLogin : String → m Unit)
    (runImportPi : String → String → m Unit)
    (loadCopilot : String → m (Option Login))
    (loginToString : Login → String)
    (setup : Setup) (store : String) (hs : setupStore setup = some store) :
    (mkCoreMainHooks println eprintln getEnv readWhole memoryWiring apiKey moneyRefusal
      openReadOnly openFenced openFreshFenced appendJournal jrCount startBeat rebuild loadVars getVar
      thisKind resolveRoute resolveLimitsWith setupFor setupStore removeFile setupSysText
      buildEnvWith envSession setReminders putEnv newReportRef getReport drive printMetrics recallFront
      startQueueOf contQueueOf noteCount retainFront resendEnded instancesHome filePathStr registerInst
      runVerify runUsage runOutcome runRoundEnd runChatEvents runReview runClose runJudge runRoute
      lsRows retireInst stopInst stopAllInst runWatch runLogin runImportPi loadCopilot loginToString).cleanNamespace setup =
      removeFile (RoleSetup.staleNamespace store) := by
  simp [mkCoreMainHooks, hs]

theorem mkCoreMainHooks_recallCommission {m : Type → Type} [Monad m]
    {Wiring Jr Vars Setup Env ReportRef FilePath Login : Type}
    (println eprintln : String → m Unit)
    (getEnv : String → m (Option String))
    (readWhole : String → m (Option String))
    (memoryWiring : m (Except String (Option Wiring)))
    (apiKey : m String)
    (moneyRefusal : (String → m (Option String)) → m (Option String))
    (openReadOnly : String → Bool → m (Array Entry))
    (openFenced : String → Bool → m (Jr × Array Entry))
    (openFreshFenced : String → Bool → m Jr)
    (appendJournal : Jr → Entry → m Unit)
    (jrCount : Jr → m Nat)
    (startBeat : Jr → String → m (m Unit))
    (rebuild : Array Entry → Except String (RunLimits.Limits × Array String × List SEvent × List String))
    (loadVars : m Vars)
    (getVar : Vars → String → m (Option String))
    (thisKind : m Policy.Kind)
    (resolveRoute : Policy.Kind → (String → m (Option String)) → Option String → m Policy.Route)
    (resolveLimitsWith : String → String → String → Option String → (String → m (Option String)) → Option String → m (Except String RunLimits.Limits))
    (setupFor : RunLimits.Limits → Vars → Bool → Bool → Bool → Bool → m Setup)
    (setupStore : Setup → Option String)
    (removeFile : String → m Unit)
    (setupSysText : Setup → String)
    (buildEnvWith : RunLimits.Limits → Policy.Route → String → String → Setup → Array String → Jr → String →
                    List String → Option Nat → String → (String → m (Option String)) → Option Wiring → Nat → Bool → Bool → m (Env × Profile))
    (envSession : Env → Bool)
    (setReminders : Env → Outcome.Reminders → m Unit)
    (putEnv : Env → String → m Payload)
    (newReportRef : m ReportRef)
    (getReport : ReportRef → m (Option String))
    (drive : Profile → Env → Host → ReportRef → m Turn)
    (printMetrics : Env → m Unit)
    (recallFront : Env → Option Wiring → MemoryPlan.Moment → String → Nat → m (Option (SEvent × Option String)))
    (startQueueOf : Option (SEvent × Option String) → Payload → List (SEvent × Option String))
    (contQueueOf : Option (SEvent × Option String) → List (SEvent × Option String) → List (SEvent × Option String))
    (noteCount : List Entry → Nat)
    (retainFront : Env → Option Wiring → String → Option (String × String) → Bool → m Unit)
    (resendEnded : String → Option Wiring → List Entry → Bool → m Unit)
    (instancesHome : m FilePath)
    (filePathStr : FilePath → String)
    (registerInst : FilePath → String → String → String → m Unit)
    (runVerify : String → m UInt32)
    (runUsage : String → Bool → m UInt32)
    (runOutcome : String → Bool → m UInt32)
    (runRoundEnd : String → Bool → m UInt32)
    (runChatEvents : String → Nat → Bool → m UInt32)
    (runReview : String → Bool → m UInt32)
    (runClose : String → String → Bool → m UInt32)
    (runJudge : String → String → m UInt32)
    (runRoute : String → m UInt32)
    (lsRows : FilePath → m UInt32)
    (retireInst : FilePath → String → m Bool)
    (stopInst : FilePath → String → String → m (Except String Unit))
    (stopAllInst : FilePath → String → m (List String))
    (runWatch : String → Nat → Bool → m UInt32)
    (runLogin : String → m Unit)
    (runImportPi : String → String → m Unit)
    (loadCopilot : String → m (Option Login))
    (loginToString : Login → String)
    (env : Env) (w : Option Wiring) (msg : String) (key : Nat) :
    (mkCoreMainHooks println eprintln getEnv readWhole memoryWiring apiKey moneyRefusal
      openReadOnly openFenced openFreshFenced appendJournal jrCount startBeat rebuild loadVars getVar
      thisKind resolveRoute resolveLimitsWith setupFor setupStore removeFile setupSysText
      buildEnvWith envSession setReminders putEnv newReportRef getReport drive printMetrics recallFront
      startQueueOf contQueueOf noteCount retainFront resendEnded instancesHome filePathStr registerInst
      runVerify runUsage runOutcome runRoundEnd runChatEvents runReview runClose runJudge runRoute
      lsRows retireInst stopInst stopAllInst runWatch runLogin runImportPi loadCopilot loginToString).recallCommission env w msg key =
      recallFront env w .commission msg key := rfl

#guard Id.run (closeFileM (fun _ => pure (some "{}")) (fun _ j _ => pure (if j == "{}" then 0 else 1)) (fun _ => pure 2) "p" "f") == 0
#guard Id.run (closeFileM (fun _ => pure none) (fun _ _ _ => pure 0) (fun o => pure o.exit.toUInt32) "p" "f") == 2
#guard Id.run (reviewJournalM (fun _ _ _ => pure 0) "j") == 0
#guard Id.run (watchM (pure #[]) (fun p _ _ => pure (if p == "x" then 0 else 1)) "x" 0) == 0

/-! ## Monadic wrappers for `emit`, `apiKey`, `memoryWiring`, memory retain/recall, and journal commands -/

/-- Monadic `apiKey` wrapper: reads `LUNG_API_KEY`, `OPENROUTER_API_KEY`, and optionally `LUNG_CREDENTIAL_FILE` via `readWhole`,
combining them with `keyOf` and `keyOrFile`. -/
def apiKeyM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String))
    (readWhole : String → m (Option String)) : m String := do
  let k := keyOf (← getEnv "LUNG_API_KEY") (← getEnv "OPENROUTER_API_KEY")
  let fileText ← match ← getEnv "LUNG_CREDENTIAL_FILE" with
    | some p => readWhole p
    | none => pure none
  pure (keyOrFile k fileText)

/-- Monadic `memoryWiring` wrapper: reads `switchVar` and `profileVar` from `getEnv` and parses via `ofEnv`. -/
def memoryWiringM {m : Type → Type} [Monad m] {Wiring : Type}
    (getEnv : String → m (Option String))
    (switchVar profileVar : String)
    (ofEnv : Option String → Option String → Except String (Option Wiring)) :
    m (Except String (Option Wiring)) := do
  pure (ofEnv (← getEnv switchVar) (← getEnv profileVar))

/-- Monadic `journalNote` wrapper: appends `e` to `j` when `j` is `some jr`, otherwise does nothing. -/
def journalNoteM {m : Type → Type} [Monad m] {Jr : Type}
    (appendJr : Jr → Entry → m Unit)
    (j : Option Jr) (e : Entry) : m Unit := do
  for jr in j do appendJr jr e

/-- Monadic `unfailing` wrapper: catches any exception in `act` and prints the fixed `[memory] retain failed: ...` line via `eprintln`. -/
def unfailingM {m : Type → Type} [Monad m] {ε : Type} [MonadExceptOf ε m] [ToString ε]
    (eprintln : String → m Unit) (act : m Unit) : m Unit :=
  try act catch e => eprintln s!"[memory] retain failed: {toString e} (the run is unaffected)"

/-- Monadic `retainWith` wrapper: resolves the run id from `runIdVar` or `freshId` over `randomBytes 8`, then invokes `retainEnd`. -/
def retainWithM {m : Type → Type} [Monad m] {Wiring : Type}
    (getEnv : String → m (Option String))
    (randomBytes : Nat → m (List Nat))
    (runIdVar : String)
    (runIdOf : Option String → String → String)
    (freshId : List Nat → String)
    (retainEnd : Option Wiring → String → Option (String × String) → List Entry → m Unit)
    (w : Option Wiring) (ctx : Option (String × String)) (es : List Entry) : m Unit := do
  let id := runIdOf (← getEnv runIdVar) (freshId (← randomBytes 8))
  retainEnd w id ctx es

/-- Monadic `retainFront` wrapper: guards with `owesRetain`, reads the journal read-only, runs `retainWith`, and fires `die` if `HostDrive.crashesAt` holds. -/
def retainFrontM {m : Type → Type} [Monad m]
    (onlyIf : Bool → m Unit → Unit → m Unit)
    (unfailing : m Unit → m Unit)
    (owesRetain : Bool)
    (openReadOnly : m (Array Entry))
    (retainWith : List Entry → m Unit → m Unit)
    (incPersisted : m Nat)
    (crashAfter : Option Nat)
    (die : Nat → m Unit) : m Unit :=
  onlyIf owesRetain (unfailing do
    let es ← openReadOnly
    retainWith es.toList do
      let n ← incPersisted
      onlyIf (HostDrive.crashesAt crashAfter n) (die n) ()) ()

/-- Monadic `resendEnded` wrapper: guards with `resendOwed`, opens the fenced journal, runs `retainWith`, and releases the journal. -/
def resendEndedM {m : Type → Type} [Monad m] {Jr : Type}
    (onlyIf : Bool → m Unit → Unit → m Unit)
    (unfailing : m Unit → m Unit)
    (resendOwed : Bool)
    (openFenced : m Jr)
    (retainWith : Jr → m Unit)
    (release : Jr → m Unit) : m Unit :=
  onlyIf resendOwed (unfailing do
    let jr ← openFenced
    retainWith jr
    release jr) ()

/-- Monadic `verifyJournal` wrapper: inspects `path` and emits `CliPlan.verifySay path count verdict`. -/
def verifyJournalM {m : Type → Type} [Monad m]
    (inspect : String → m (Nat × Option (Nat × Nat)))
    (emit : CliPlan.Output → m UInt32)
    (path : String) : m UInt32 := do
  let (count, verdict) ← inspect path
  emit (CliPlan.verifySay path count verdict)

/-- Monadic `readJournal` wrapper: opens `path` read-only and emits `f entries.toList`. -/
def readJournalM {m : Type → Type} [Monad m]
    (openReadOnly : String → Bool → m (Array Entry))
    (emit : CliPlan.Output → m UInt32)
    (path : String) (f : List Entry → CliPlan.Output) (requireSig : Bool := true) : m UInt32 := do
  let entries ← openReadOnly path requireSig
  emit (f entries.toList)

/-- Pure `CliPlan.Output` for `usage JOURNAL` (`LungSpec.CallNumbers.render`). -/
def usageOut (es : List Entry) : CliPlan.Output :=
  { out := LungSpec.CallNumbers.render (LungSpec.CallNumbers.rows (LungSpec.CallNumbers.recsOf es)) }

/-- Monadic `usage JOURNAL` wrapper. -/
def usageJournalM {m : Type → Type} [Monad m]
    (readJournal : String → (List Entry → CliPlan.Output) → Bool → m UInt32)
    (path : String) (requireSig : Bool := true) : m UInt32 :=
  readJournal path usageOut requireSig

/-- Pure `CliPlan.Output` for `outcome JOURNAL` (`LungSpec.CliPlan.outcomeSay`). -/
def outcomeOut (es : List Entry) : CliPlan.Output :=
  CliPlan.outcomeSay (Outcome.outcomeOf es)

/-- Monadic `outcome JOURNAL` wrapper. -/
def outcomeJournalM {m : Type → Type} [Monad m]
    (readJournal : String → (List Entry → CliPlan.Output) → Bool → m UInt32)
    (path : String) (requireSig : Bool := true) : m UInt32 :=
  readJournal path outcomeOut requireSig

/-- Monadic `round-end JOURNAL` wrapper. -/
def roundEndJournalM {m : Type → Type} [Monad m]
    (readJournal : String → (List Entry → CliPlan.Output) → Bool → m UInt32)
    (path : String) (requireSig : Bool := true) : m UInt32 :=
  readJournal path roundEndOut requireSig

/-- Monadic `close JOURNAL OUTCOME-JSON` wrapper: reads `path` read-only, appends `SessionRound.closeRecord` via fenced writer when `some en`, and emits `SessionRound.closeOut`. -/
def closeJournalM {m : Type → Type} [Monad m] {Jr : Type}
    (openReadOnly : String → Bool → m (Array Entry))
    (openFenced : String → Bool → m Jr)
    (appendJr : Jr → Entry → m Unit)
    (releaseJr : Jr → m Unit)
    (emit : CliPlan.Output → m UInt32)
    (path json : String) (requireSig : Bool := true) : m UInt32 := do
  let entries ← openReadOnly path requireSig
  let log := entries.toList
  if let some en := SessionRound.closeRecord log (some json) then
    let jr ← openFenced path requireSig
    appendJr jr en
    releaseJr jr
  emit (SessionRound.closeOut path log (some json))

/-- Monadic `continueFile` wrapper: reads `file` whole via `readWhole`, calling `continueSession` on `some msg` or emitting `contUnreadable file` on `none`. -/
def continueFileM {m : Type → Type} [Monad m]
    (readWhole : String → m (Option String))
    (continueSession : String → String → Bool → Bool → Bool → Bool → Bool → Bool → m UInt32)
    (emit : CliPlan.Output → m UInt32)
    (path file : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool) : m UInt32 := do
  match ← readWhole file with
  | some msg => continueSession path msg requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag
  | none => emit (contUnreadable file)

/-! ### Theorems and non-vacuity witnesses for `apiKeyM`, `memoryWiringM`, `journalNoteM`, `retainFrontM`, `resendEndedM`, and journal commands -/

theorem apiKeyM_env {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv readWhole : String → m (Option String))
    (k : String) (hk : getEnv "LUNG_API_KEY" = pure (some k))
    (hopen : getEnv "OPENROUTER_API_KEY" = pure none)
    (hcred : getEnv "LUNG_CREDENTIAL_FILE" = pure none)
    (hne : k.isEmpty = false) :
    apiKeyM getEnv readWhole = pure k := by
  simp [apiKeyM, hk, hopen, hcred, keyOf_primary, keyOrFile_env k none hne]

theorem apiKeyM_cred_file {m : Type → Type} [Monad m] [LawfulMonad m]
    (getEnv readWhole : String → m (Option String))
    (p txt : String)
    (hk : getEnv "LUNG_API_KEY" = pure none)
    (hopen : getEnv "OPENROUTER_API_KEY" = pure none)
    (hcred : getEnv "LUNG_CREDENTIAL_FILE" = pure (some p))
    (hread : readWhole p = pure (some txt)) :
    apiKeyM getEnv readWhole = pure txt.trimAscii.toString := by
  simp [apiKeyM, hk, hopen, hcred, hread, keyOf_none, keyOrFile_file]

theorem memoryWiringM_eq {m : Type → Type} [Monad m] [LawfulMonad m] {Wiring : Type}
    (sv pv : Option String)
    (switchVar profileVar : String)
    (ofEnv : Option String → Option String → Except String (Option Wiring)) :
    memoryWiringM (m := m) (fun k => if k == switchVar then pure sv else pure pv) switchVar profileVar ofEnv =
      pure (ofEnv sv (if profileVar == switchVar then sv else pv)) := by
  by_cases h : profileVar == switchVar
  · simp [memoryWiringM, h]
  · simp [memoryWiringM, h]

theorem journalNoteM_none {m : Type → Type} [Monad m] [LawfulMonad m] {Jr : Type}
    (appendJr : Jr → Entry → m Unit) (e : Entry) :
    journalNoteM appendJr none e = pure () := by
  simp [journalNoteM]

theorem journalNoteM_some {m : Type → Type} [Monad m] [LawfulMonad m] {Jr : Type}
    (appendJr : Jr → Entry → m Unit) (jr : Jr) (e : Entry) :
    journalNoteM appendJr (some jr) e = appendJr jr e := by
  simp [journalNoteM]

theorem retainFrontM_off {m : Type → Type} [Monad m]
    (onlyIf : Bool → m Unit → Unit → m Unit)
    (honly : ∀ act dflt, onlyIf false act dflt = pure dflt)
    (unfailing : m Unit → m Unit)
    (openReadOnly : m (Array Entry))
    (retainWith : List Entry → m Unit → m Unit)
    (incPersisted : m Nat) (crashAfter : Option Nat) (die : Nat → m Unit) :
    retainFrontM onlyIf unfailing false openReadOnly retainWith incPersisted crashAfter die = pure () :=
  honly _ ()

theorem resendEndedM_off {m : Type → Type} [Monad m] {Jr : Type}
    (onlyIf : Bool → m Unit → Unit → m Unit)
    (honly : ∀ act dflt, onlyIf false act dflt = pure dflt)
    (unfailing : m Unit → m Unit)
    (openFenced : m Jr) (retainWith release : Jr → m Unit) :
    resendEndedM onlyIf unfailing false openFenced retainWith release = pure () :=
  honly _ ()

theorem usageOut_eq (es : List Entry) :
    usageOut es = { out := LungSpec.CallNumbers.render (LungSpec.CallNumbers.rows (LungSpec.CallNumbers.recsOf es)) } := rfl

theorem outcomeOut_none : outcomeOut [] = CliPlan.outcomeSay none := rfl

theorem roundEndJournalM_eq {m : Type → Type} [Monad m]
    (readJournal : String → (List Entry → CliPlan.Output) → Bool → m UInt32)
    (path : String) (requireSig : Bool) :
    roundEndJournalM readJournal path requireSig = readJournal path roundEndOut requireSig := rfl

theorem closeJournalM_none {m : Type → Type} [Monad m] [LawfulMonad m] {Jr : Type}
    (openReadOnly : String → Bool → m (Array Entry))
    (openFenced : String → Bool → m Jr)
    (appendJr : Jr → Entry → m Unit)
    (releaseJr : Jr → m Unit)
    (emit : CliPlan.Output → m UInt32)
    (path json : String) (requireSig : Bool)
    (entries : Array Entry) (hopen : openReadOnly path requireSig = pure entries)
    (hnone : SessionRound.closeRecord entries.toList (some json) = none) :
    closeJournalM openReadOnly openFenced appendJr releaseJr emit path json requireSig =
      emit (SessionRound.closeOut path entries.toList (some json)) := by
  simp [closeJournalM, hopen, hnone]

theorem continueFileM_some {m : Type → Type} [Monad m] [LawfulMonad m]
    (readWhole : String → m (Option String))
    (continueSession : String → String → Bool → Bool → Bool → Bool → Bool → Bool → m UInt32)
    (emit : CliPlan.Output → m UInt32)
    (path file msg : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool)
    (hread : readWhole file = pure (some msg)) :
    continueFileM readWhole continueSession emit path file requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag =
      continueSession path msg requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag := by
  simp [continueFileM, hread]

theorem continueFileM_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (readWhole : String → m (Option String))
    (continueSession : String → String → Bool → Bool → Bool → Bool → Bool → Bool → m UInt32)
    (emit : CliPlan.Output → m UInt32)
    (path file : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool)
    (hread : readWhole file = pure none) :
    continueFileM readWhole continueSession emit path file requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag =
      emit (contUnreadable file) := by
  simp [continueFileM, hread]

#guard Id.run (apiKeyM (fun k => pure (if k == "LUNG_API_KEY" then some "sk-1" else none)) (fun _ => pure none)) == "sk-1"
#guard Id.run (apiKeyM (fun k => pure (if k == "LUNG_CREDENTIAL_FILE" then some "f" else none)) (fun _ => pure (some "sk-file
"))) == "sk-file"
#guard Id.run (verifyJournalM (fun _ => pure (0, none)) (fun o => pure o.exit.toUInt32) "j") == 3
#guard Id.run (verifyJournalM (fun _ => pure (1, some (0, 0))) (fun o => pure o.exit.toUInt32) "j") == 0
#guard Id.run (readJournalM (fun _ _ => pure #[]) (fun o => pure o.exit.toUInt32) "j" usageOut) == 0
#guard Id.run (closeJournalM (Jr := Unit) (fun _ _ => pure #[]) (fun _ _ => pure ()) (fun _ _ => pure ()) (fun _ => pure ()) (fun o => pure o.exit.toUInt32) "j" "{}") == 1
#guard Id.run (continueFileM (fun _ => pure none) (fun _ _ _ _ _ _ _ _ => pure 0) (fun o => pure o.exit.toUInt32) "j" "f" true false false false false false) == 2

/-! ## `IO` wrappers for `Lung.CoreMain` (`ioReadWhole`, `ioApiKey`, `ioReadJournal`, `ioCloseJournal`, `ioChatEvents`, `ioWatch`, `ioRun`, `ioMain`) -/

/-- Read a file whole in `IO`, returning `none` if reading fails. -/
def ioReadWhole (file : String) : IO (Option String) := do
  try
    if file == "-" then
      let stdin ← IO.getStdin
      let t ← stdin.readToEnd
      return some t
    else
      let t ← IO.FS.readFile file
      return some t
  catch _ => return none

/-- Resolve the API key in `IO` via `apiKeyM` and `ioReadWhole`. -/
def ioApiKey : IO String :=
  apiKeyM (fun k => (IO.getEnv k : IO (Option String))) ioReadWhole

/-- Parse memory wiring in `IO` via `memoryWiringM`. -/
def ioMemoryWiring {Wiring : Type}
    (switchVar profileVar : String)
    (ofEnv : Option String → Option String → Except String (Option Wiring)) :
    IO (Except String (Option Wiring)) :=
  memoryWiringM (fun k => (IO.getEnv k : IO (Option String))) switchVar profileVar ofEnv

/-- Run a memory effect in `IO` that must never fail the run (`unfailingM`). -/
def ioUnfailing (act : IO Unit) : IO Unit :=
  unfailingM (ε := IO.Error) IO.eprintln act

/-- Retain a finished run's journal in `IO` via `retainWithM`. -/
def ioRetainWith {Wiring : Type}
    (runIdVar : String)
    (runIdOf : Option String → String → String)
    (freshId : List Nat → String)
    (retainEnd : Option Wiring → String → Option (String × String) → List Entry → IO Unit)
    (w : Option Wiring) (ctx : Option (String × String)) (es : List Entry) : IO Unit :=
  retainWithM
    (fun k => (IO.getEnv k : IO (Option String)))
    (fun n => do pure ((← IO.getRandomBytes n.toUSize).toList.map (·.toNat)))
    runIdVar runIdOf freshId retainEnd w ctx es

/-- Retain at the end of a run in `IO` via `retainFrontM`. -/
def ioRetainFront
    (onlyIf : Bool → IO Unit → Unit → IO Unit)
    (owesRetain : Bool)
    (openReadOnly : String → Bool → IO (Array Entry))
    (retainWith : List Entry → IO Unit → IO Unit)
    (persisted : IO.Ref Nat)
    (crashAfter : Option Nat)
    (die : Nat → IO Unit)
    (jpath : String) (requireSig : Bool := true) : IO Unit :=
  retainFrontM onlyIf ioUnfailing owesRetain
    (openReadOnly jpath requireSig)
    retainWith
    (persisted.modifyGet fun n => (n + 1, n + 1))
    crashAfter die

/-- Resend a finished run's retained intents during recovery in `IO` via `resendEndedM`. -/
def ioResendEnded {Jr : Type}
    (onlyIf : Bool → IO Unit → Unit → IO Unit)
    (resendOwed : Bool)
    (openFenced : String → Bool → IO Jr)
    (retainWith : Jr → IO Unit)
    (release : Jr → IO Unit)
    (path : String) (requireSig : Bool := true) : IO Unit :=
  resendEndedM onlyIf ioUnfailing resendOwed
    (openFenced path requireSig) retainWith release

/-- Emit `CliPlan.Output` in `IO` via `emitM IO.println IO.eprintln`. -/
def ioEmit (o : CliPlan.Output) : IO UInt32 :=
  emitM IO.println IO.eprintln o

/-- Verify a journal in `IO` via `verifyJournalM`. -/
def ioVerifyJournal (inspect : String → IO (Nat × Option (Nat × Nat))) (path : String) : IO UInt32 :=
  verifyJournalM inspect ioEmit path

/-- Read-only journal command in `IO` via `readJournalM`. -/
def ioReadJournal (openReadOnly : String → Bool → IO (Array Entry))
    (path : String) (f : List Entry → CliPlan.Output) (requireSig : Bool := true) : IO UInt32 :=
  readJournalM openReadOnly ioEmit path f requireSig

/-- Close a journal in `IO` via `closeJournalM`. -/
def ioCloseJournal {Jr : Type}
    (openReadOnly : String → Bool → IO (Array Entry))
    (openFenced : String → Bool → IO Jr)
    (appendJr : Jr → Entry → IO Unit)
    (releaseJr : Jr → IO Unit)
    (path json : String) (requireSig : Bool := true) : IO UInt32 :=
  closeJournalM openReadOnly openFenced appendJr releaseJr ioEmit path json requireSig

/-- `close JOURNAL --outcome-file PATH` in `IO` via `closeFileM`. -/
def ioCloseFile
    (closeJournal : String → String → Bool → IO UInt32)
    (path file : String) (requireSig : Bool := true) : IO UInt32 :=
  closeFileM ioReadWhole closeJournal ioEmit path file requireSig

/-- `chat-events JOURNAL [--after N]` in `IO` via `chatEventsM`. -/
def ioChatEvents
    (openReadOnly : String → Bool → IO (Array Entry))
    (path : String) (after : Nat) (requireSig : Bool := true) : IO UInt32 :=
  chatEventsM
    (fun p => System.FilePath.pathExists p)
    (fun msg => throw (IO.userError msg))
    (fun k => (IO.getEnv k : IO (Option String)))
    (fun d => do
      let entries ← try System.FilePath.readDir d catch _ => pure #[]
      pure (entries.toList.map fun e => (e.fileName, e.path.toString)))
    ioReadWhole
    (fun f => ioReadJournal openReadOnly path f requireSig)
    path after

/-- `watch` in `IO` via `watchM`. -/
def ioWatch
    (listInstances : IO (Array (Instances.Instance × Bool)))
    (openReadOnly : String → Bool → IO (Array Entry))
    (arg : String) (from_ : Nat) (requireSig : Bool := true) : IO UInt32 :=
  watchM listInstances (@ioReadJournal openReadOnly) arg from_ requireSig

/-- `--continue JOURNAL --message-file PATH` in `IO` via `continueFileM`. -/
def ioContinueFile
    (continueSession : String → String → Bool → Bool → Bool → Bool → Bool → Bool → IO UInt32)
    (path file : String) (requireSig : Bool := true) (sessionFlag : Bool := false) (chatFlag : Bool := false)
    (noOrient : Bool := false) (noSkills : Bool := false) (reviewerFlag : Bool := false) : IO UInt32 :=
  continueFileM ioReadWhole continueSession ioEmit path file requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag

/-- Assemble `CoreMainHooks IO` from concrete `IO` port callbacks, keeping `IO.println`, `IO.eprintln`,
`IO.getEnv`, `ioReadWhole`, `ioApiKey`, `IO.FS.removeFile`, `IO.mkRef`, `ST.Ref.get`, `System.FilePath.toString`,
`toString`, and the subcommand wrappers inside `LungSpec.CoreMainRead`. -/
def ioCoreMainHooks
    {Wiring Jr Vars Setup Env FilePath Login : Type}
    (memoryWiring : IO (Except String (Option Wiring)))
    (moneyRefusal : (String → IO (Option String)) → IO (Option String))
    (openReadOnly : String → Bool → IO (Array Entry))
    (openFenced : String → Bool → IO (Jr × Array Entry))
    (openFreshFenced : String → Bool → IO Jr)
    (appendJournal : Jr → Entry → IO Unit)
    (jrCount : Jr → IO Nat)
    (startBeat : Jr → String → IO (IO Unit))
    (rebuild : Array Entry → Except String (RunLimits.Limits × Array String × List SEvent × List String))
    (loadVars : IO Vars)
    (getVar : Vars → String → IO (Option String))
    (thisKind : IO Policy.Kind)
    (resolveRoute : Policy.Kind → (String → IO (Option String)) → Option String → IO Policy.Route)
    (resolveLimitsWith : String → String → String → Option String → (String → IO (Option String)) → Option String → IO (Except String RunLimits.Limits))
    (setupFor : RunLimits.Limits → Vars → Bool → Bool → Bool → Bool → IO Setup)
    (setupStore : Setup → Option String)
    (setupSysText : Setup → String)
    (buildEnvWith : RunLimits.Limits → Policy.Route → String → String → Setup → Array String → Jr → String →
                    List String → Option Nat → String → (String → IO (Option String)) → Option Wiring → Nat → Bool → Bool → IO (Env × Profile))
    (envSession : Env → Bool)
    (setReminders : Env → Outcome.Reminders → IO Unit)
    (putEnv : Env → String → IO Payload)
    (drive : Profile → Env → Host → IO.Ref (Option String) → IO Turn)
    (printMetrics : Env → IO Unit)
    (recallFront : Env → Option Wiring → MemoryPlan.Moment → String → Nat → IO (Option (SEvent × Option String)))
    (startQueueOf : Option (SEvent × Option String) → Payload → List (SEvent × Option String))
    (contQueueOf : Option (SEvent × Option String) → List (SEvent × Option String) → List (SEvent × Option String))
    (noteCount : List Entry → Nat)
    (retainFront : Env → Option Wiring → String → Option (String × String) → Bool → IO Unit)
    (resendEnded : String → Option Wiring → List Entry → Bool → IO Unit)
    (instancesHome : IO FilePath)
    (filePathStr : FilePath → String)
    (registerInst : FilePath → String → String → String → IO Unit)
    (inspectJournal : String → IO (Nat × Option (Nat × Nat)))
    (closeFenced : String → Bool → IO Jr)
    (releaseJournal : Jr → IO Unit)
    (runJudge : String → String → IO UInt32)
    (runRoute : String → IO UInt32)
    (lsRows : FilePath → IO UInt32)
    (retireInst : FilePath → String → IO Bool)
    (stopInst : FilePath → String → String → IO (Except String Unit))
    (stopAllInst : FilePath → String → IO (List String))
    (listInstances : IO (Array (Instances.Instance × Bool)))
    (runLogin : String → IO Unit)
    (runImportPi : String → String → IO Unit)
    (loadCopilot : String → IO (Option Login))
    (loginToString : Login → String)
    (runAcp : IO UInt32 := pure 0)
    (docHydrationActive : Option Wiring → (String → IO (Option String)) → IO Bool := fun _ _ => pure false)
    (hydrateStatic : Env → Option Wiring → (String → IO (Option String)) → Nat → IO (Option (SEvent × Option String)) := fun _ _ _ _ => pure none)
    (hydrateDynamic : Env → Option Wiring → (String → IO (Option String)) → Bool → Nat → IO (Option (SEvent × Option String)) := fun _ _ _ _ _ => pure none)
    (resendDocWrites : Jr → Option Wiring → List Entry → IO Unit := fun _ _ _ => pure ())
    (archive : Jr → String → Option Wiring → Bool → Bool → Option (List Entry) → IO (Except String (IO Unit)) :=
      fun _ _ _ _ _ _ => pure (.ok (pure ())))
    (bindArchive : String → String → IO Bool := fun _ _ => pure false) :
    CoreMainHooks IO Wiring Jr Vars Setup Env (IO.Ref (Option String)) :=
  mkCoreMainHooks
    IO.println IO.eprintln (fun k => (IO.getEnv k : IO (Option String))) ioReadWhole
    memoryWiring ioApiKey moneyRefusal
    openReadOnly openFenced openFreshFenced appendJournal jrCount startBeat rebuild
    loadVars getVar thisKind resolveRoute resolveLimitsWith
    setupFor setupStore (fun p => try IO.FS.removeFile p catch _ => pure ()) setupSysText
    buildEnvWith envSession setReminders putEnv (IO.mkRef none) ST.Ref.get drive printMetrics
    recallFront startQueueOf contQueueOf noteCount retainFront resendEnded
    instancesHome filePathStr registerInst
    (ioVerifyJournal inspectJournal)
    (@usageJournalM IO _ (@ioReadJournal openReadOnly))
    (@outcomeJournalM IO _ (@ioReadJournal openReadOnly))
    (@roundEndJournalM IO _ (@ioReadJournal openReadOnly))
    (@ioChatEvents openReadOnly)
    (@reviewJournalM IO (@ioReadJournal openReadOnly))
    (@ioCloseJournal Jr openReadOnly closeFenced appendJournal releaseJournal)
    runJudge runRoute lsRows retireInst stopInst stopAllInst
    (@watchM IO _ listInstances (@ioReadJournal openReadOnly))
    runLogin runImportPi loadCopilot loginToString runAcp
    docHydrationActive hydrateStatic hydrateDynamic resendDocWrites archive bindArchive

/-- Run `lung-agent ARGS` in `IO` via `runH` and `finally leaving.set true`. -/
def ioMain {Wiring Jr Vars Setup Env ReportRef : Type}
    (hooks : CoreMainHooks IO Wiring Jr Vars Setup Env ReportRef)
    (leaving : IO.Ref Bool) (args : List String) (imgPrefix : String := "") : IO UInt32 := do
  try runH hooks args imgPrefix finally leaving.set true

/-! ### Theorems and non-vacuity witnesses for the `IO` wrappers -/

theorem ioEmit_eq (o : CliPlan.Output) :
    ioEmit o = emitM IO.println IO.eprintln o := rfl

theorem ioVerifyJournal_eq (inspect : String → IO (Nat × Option (Nat × Nat))) (path : String) :
    ioVerifyJournal inspect path = verifyJournalM inspect ioEmit path := rfl

theorem ioReadJournal_eq (openReadOnly : String → Bool → IO (Array Entry))
    (path : String) (f : List Entry → CliPlan.Output) (requireSig : Bool) :
    ioReadJournal openReadOnly path f requireSig = readJournalM openReadOnly ioEmit path f requireSig := rfl

theorem ioCloseFile_eq (closeJournal : String → String → Bool → IO UInt32)
    (path file : String) (requireSig : Bool) :
    ioCloseFile closeJournal path file requireSig = closeFileM ioReadWhole closeJournal ioEmit path file requireSig := rfl

theorem ioContinueFile_eq
    (continueSession : String → String → Bool → Bool → Bool → Bool → Bool → Bool → IO UInt32)
    (path file : String) (requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag : Bool) :
    ioContinueFile continueSession path file requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag =
      continueFileM ioReadWhole continueSession ioEmit path file requireSig sessionFlag chatFlag noOrient noSkills reviewerFlag := rfl

theorem ioWatch_eq
    (listInstances : IO (Array (Instances.Instance × Bool)))
    (openReadOnly : String → Bool → IO (Array Entry))
    (arg : String) (from_ : Nat) (requireSig : Bool) :
    ioWatch listInstances openReadOnly arg from_ requireSig =
      watchM listInstances (@ioReadJournal openReadOnly) arg from_ requireSig := rfl

theorem ioUnfailing_eq (act : IO Unit) :
    ioUnfailing act = unfailingM (ε := IO.Error) IO.eprintln act := rfl

theorem ioReadWhole_eq (file : String) :
    ioReadWhole file = (do try if file == "-" then let stdin ← IO.getStdin; let t ← stdin.readToEnd; return some t else let t ← IO.FS.readFile file; return some t catch _ => return none) := rfl

theorem ioApiKey_eq :
    ioApiKey = apiKeyM (fun k => (IO.getEnv k : IO (Option String))) ioReadWhole := rfl

theorem ioRetainWith_eq {Wiring : Type}
    (runIdVar : String) (runIdOf : Option String → String → String) (freshId : List Nat → String)
    (retainEnd : Option Wiring → String → Option (String × String) → List Entry → IO Unit)
    (w : Option Wiring) (ctx : Option (String × String)) (es : List Entry) :
    ioRetainWith runIdVar runIdOf freshId retainEnd w ctx es =
      retainWithM (fun k => (IO.getEnv k : IO (Option String)))
        (fun n => do pure ((← IO.getRandomBytes n.toUSize).toList.map (·.toNat)))
        runIdVar runIdOf freshId retainEnd w ctx es := rfl

theorem ioRetainFront_eq
    (onlyIf : Bool → IO Unit → Unit → IO Unit)
    (owesRetain : Bool)
    (openReadOnly : String → Bool → IO (Array Entry))
    (retainWith : List Entry → IO Unit → IO Unit)
    (persisted : IO.Ref Nat) (crashAfter : Option Nat) (die : Nat → IO Unit)
    (jpath : String) (requireSig : Bool) :
    ioRetainFront onlyIf owesRetain openReadOnly retainWith persisted crashAfter die jpath requireSig =
      retainFrontM onlyIf ioUnfailing owesRetain (openReadOnly jpath requireSig) retainWith
        (persisted.modifyGet fun n => (n + 1, n + 1)) crashAfter die := rfl

theorem ioResendEnded_eq {Jr : Type}
    (onlyIf : Bool → IO Unit → Unit → IO Unit)
    (resendOwed : Bool)
    (openFenced : String → Bool → IO Jr)
    (retainWith : Jr → IO Unit) (release : Jr → IO Unit)
    (path : String) (requireSig : Bool) :
    ioResendEnded onlyIf resendOwed openFenced retainWith release path requireSig =
      resendEndedM onlyIf ioUnfailing resendOwed (openFenced path requireSig) retainWith release := rfl

theorem ioCloseJournal_eq {Jr : Type}
    (openReadOnly : String → Bool → IO (Array Entry))
    (openFenced : String → Bool → IO Jr)
    (appendJr : Jr → Entry → IO Unit) (releaseJr : Jr → IO Unit)
    (path json : String) (requireSig : Bool) :
    ioCloseJournal openReadOnly openFenced appendJr releaseJr path json requireSig =
      closeJournalM openReadOnly openFenced appendJr releaseJr ioEmit path json requireSig := rfl

theorem ioChatEvents_eq
    (openReadOnly : String → Bool → IO (Array Entry))
    (path : String) (after : Nat) (requireSig : Bool) :
    ioChatEvents openReadOnly path after requireSig =
      @chatEventsM IO _ UInt32
        (fun p => System.FilePath.pathExists p)
        (fun msg => throw (IO.userError msg))
        (fun k => (IO.getEnv k : IO (Option String)))
        (fun d => do
          let entries ← try System.FilePath.readDir d catch _ => pure #[]
          pure (entries.toList.map fun e => (e.fileName, e.path.toString)))
        ioReadWhole
        (fun f => ioReadJournal openReadOnly path f requireSig)
        path after := rfl

theorem ioCoreMainHooks_println
    {Wiring Jr Vars Setup Env FilePath Login : Type}
    (memoryWiring : IO (Except String (Option Wiring)))
    (moneyRefusal : (String → IO (Option String)) → IO (Option String))
    (openReadOnly : String → Bool → IO (Array Entry))
    (openFenced : String → Bool → IO (Jr × Array Entry))
    (openFreshFenced : String → Bool → IO Jr)
    (appendJournal : Jr → Entry → IO Unit)
    (jrCount : Jr → IO Nat)
    (startBeat : Jr → String → IO (IO Unit))
    (rebuild : Array Entry → Except String (RunLimits.Limits × Array String × List SEvent × List String))
    (loadVars : IO Vars) (getVar : Vars → String → IO (Option String))
    (thisKind : IO Policy.Kind)
    (resolveRoute : Policy.Kind → (String → IO (Option String)) → Option String → IO Policy.Route)
    (resolveLimitsWith : String → String → String → Option String → (String → IO (Option String)) → Option String → IO (Except String RunLimits.Limits))
    (setupFor : RunLimits.Limits → Vars → Bool → Bool → Bool → Bool → IO Setup)
    (setupStore : Setup → Option String) (setupSysText : Setup → String)
    (buildEnvWith : RunLimits.Limits → Policy.Route → String → String → Setup → Array String → Jr → String →
                    List String → Option Nat → String → (String → IO (Option String)) → Option Wiring → Nat → Bool → Bool → IO (Env × Profile))
    (envSession : Env → Bool) (setReminders : Env → Outcome.Reminders → IO Unit) (putEnv : Env → String → IO Payload)
    (drive : Profile → Env → Host → IO.Ref (Option String) → IO Turn) (printMetrics : Env → IO Unit)
    (recallFront : Env → Option Wiring → MemoryPlan.Moment → String → Nat → IO (Option (SEvent × Option String)))
    (startQueueOf : Option (SEvent × Option String) → Payload → List (SEvent × Option String))
    (contQueueOf : Option (SEvent × Option String) → List (SEvent × Option String) → List (SEvent × Option String))
    (noteCount : List Entry → Nat)
    (retainFront : Env → Option Wiring → String → Option (String × String) → Bool → IO Unit)
    (resendEnded : String → Option Wiring → List Entry → Bool → IO Unit)
    (instancesHome : IO FilePath) (filePathStr : FilePath → String)
    (registerInst : FilePath → String → String → String → IO Unit)
    (inspectJournal : String → IO (Nat × Option (Nat × Nat)))
    (closeFenced : String → Bool → IO Jr) (releaseJournal : Jr → IO Unit)
    (runJudge : String → String → IO UInt32) (runRoute : String → IO UInt32)
    (lsRows : FilePath → IO UInt32) (retireInst : FilePath → String → IO Bool)
    (stopInst : FilePath → String → String → IO (Except String Unit)) (stopAllInst : FilePath → String → IO (List String))
    (listInstances : IO (Array (Instances.Instance × Bool)))
    (runLogin : String → IO Unit) (runImportPi : String → String → IO Unit)
    (loadCopilot : String → IO (Option Login)) (loginToString : Login → String) :
    (ioCoreMainHooks memoryWiring moneyRefusal openReadOnly openFenced openFreshFenced appendJournal jrCount startBeat
      rebuild loadVars getVar thisKind resolveRoute resolveLimitsWith setupFor setupStore setupSysText buildEnvWith
      envSession setReminders putEnv drive printMetrics recallFront startQueueOf contQueueOf noteCount retainFront
      resendEnded instancesHome filePathStr registerInst inspectJournal closeFenced releaseJournal runJudge runRoute
      lsRows retireInst stopInst stopAllInst listInstances runLogin runImportPi loadCopilot loginToString).println =
      IO.println := rfl

theorem ioMemoryWiring_eq {Wiring : Type} (switchVar profileVar : String)
    (ofEnv : Option String → Option String → Except String (Option Wiring)) :
    ioMemoryWiring switchVar profileVar ofEnv =
      memoryWiringM (fun k => (IO.getEnv k : IO (Option String))) switchVar profileVar ofEnv := rfl

theorem ioMain_eq {Wiring Jr Vars Setup Env ReportRef : Type}
    (hooks : CoreMainHooks IO Wiring Jr Vars Setup Env ReportRef)
    (leaving : IO.Ref Bool) (args : List String) :
    ioMain hooks leaving args = (try runH hooks args finally leaving.set true) := rfl

theorem ioMain_hooks_id {Wiring Jr Vars Setup Env ReportRef : Type}
    (hooks : CoreMainHooks Id Wiring Jr Vars Setup Env ReportRef)
    (args : List String) (line : String)
    (hver : CacheMark.verdict (Cli.stripCache args).1 = some line) :
    runH hooks args = emitM hooks.println hooks.eprintln (refusalOut line) :=
  runH_cache_error hooks args line hver

example :
    ioEmit { out := [], err := [], exit := 0 } = emitM IO.println IO.eprintln {} ∧
    ioCloseFile (fun _ _ _ => pure 0) "j" "f" true = closeFileM ioReadWhole (fun _ _ _ => pure 0) ioEmit "j" "f" true :=
  ⟨rfl, rfl⟩

/-! ## NDJSON streaming event line encoding (`--output-format ndjson`) -/

/-- Typed NDJSON stream event for `lung-agent --output-format ndjson`, covering turn lifecycle,
assistant text, tool calls/results, usage, and refusals over `ChatTrace`/`Outcome`. -/
inductive NdjsonEvent where
  | turnStart (turn : Nat)
  | assistant (seq turn : Nat) (text : String)
  | toolCall (seq turn : Nat) (id tool input : String)
  | toolResult (seq turn : Nat) (id : String) (ok : Bool) (output : String) (size : Nat)
  | usage (seq turn promptTokens cachedTokens outputTokens : Nat) (spentPico : Option String)
  | turnEnd (turn : Nat) (outcome : ChatTrace.TurnOutcome) (reason : Option String)
  | refusal (turn : Nat) (reason : String)
  deriving DecidableEq, Repr

/-- The event kind tag written in the NDJSON `"type"` field. -/
def NdjsonEvent.typeName : NdjsonEvent → String
  | .turnStart .. => "turn_start"
  | .assistant .. => "assistant"
  | .toolCall .. => "tool_call"
  | .toolResult .. => "tool_result"
  | .usage .. => "usage"
  | .turnEnd .. => "turn_end"
  | .refusal .. => "refusal"

/-- Encode an `NdjsonEvent` as one compact JSON object line (no embedded newline). -/
def NdjsonEvent.toLine (e : NdjsonEvent) : String :=
  let fields : List String := match e with
    | .turnStart turn =>
      ["\"type\":" ++ ChatTrace.jstr e.typeName, "\"turn\":" ++ ChatTrace.jnum turn]
    | .assistant seq turn text =>
      ["\"type\":" ++ ChatTrace.jstr e.typeName, "\"seq\":" ++ ChatTrace.jnum seq,
       "\"turn\":" ++ ChatTrace.jnum turn, "\"text\":" ++ ChatTrace.jstr text]
    | .toolCall seq turn id tool input =>
      ["\"type\":" ++ ChatTrace.jstr e.typeName, "\"seq\":" ++ ChatTrace.jnum seq,
       "\"turn\":" ++ ChatTrace.jnum turn, "\"id\":" ++ ChatTrace.jstr id,
       "\"tool\":" ++ ChatTrace.jstr tool, "\"input\":" ++ ChatTrace.jstr input]
    | .toolResult seq turn id ok output size =>
      ["\"type\":" ++ ChatTrace.jstr e.typeName, "\"seq\":" ++ ChatTrace.jnum seq,
       "\"turn\":" ++ ChatTrace.jnum turn, "\"id\":" ++ ChatTrace.jstr id,
       "\"ok\":" ++ (if ok then "true" else "false"), "\"output\":" ++ ChatTrace.jstr output,
       "\"size\":" ++ ChatTrace.jnum size]
    | .usage seq turn prompt cached out spentPico =>
      ["\"type\":" ++ ChatTrace.jstr e.typeName, "\"seq\":" ++ ChatTrace.jnum seq,
       "\"turn\":" ++ ChatTrace.jnum turn, "\"promptTokens\":" ++ ChatTrace.jnum prompt,
       "\"cachedTokens\":" ++ ChatTrace.jnum cached, "\"outputTokens\":" ++ ChatTrace.jnum out,
       "\"spentPico\":" ++ ChatTrace.jopt spentPico]
    | .turnEnd turn outcome reason =>
      ["\"type\":" ++ ChatTrace.jstr e.typeName, "\"turn\":" ++ ChatTrace.jnum turn,
       "\"outcome\":" ++ ChatTrace.jstr outcome.name, "\"reason\":" ++ ChatTrace.jopt reason]
    | .refusal turn reason =>
      ["\"type\":" ++ ChatTrace.jstr e.typeName, "\"turn\":" ++ ChatTrace.jnum turn,
       "\"reason\":" ++ ChatTrace.jstr reason]
  "{" ++ ",".intercalate fields ++ "}"

/-- Project a `ChatTrace.ChatEvent` into an `NdjsonEvent` when the event is part of the
streaming NDJSON surface (`user` starts a turn; `notice`/`thinking` are omitted as `none`). -/
def ndjsonEventOfChatEvent (e : ChatTrace.ChatEvent) : Option NdjsonEvent :=
  match e.body with
  | .user _ => some (.turnStart e.turn)
  | .assistant text => some (.assistant e.seq e.turn text)
  | .toolCall id tool input => some (.toolCall e.seq e.turn id tool input)
  | .toolResult id ok output size _ => some (.toolResult e.seq e.turn id ok output size)
  | .usage p c o spent => some (.usage e.seq e.turn p c o spent)
  | .turnEnd outcome reason => some (.turnEnd e.turn outcome reason)
  | .refusal reason => some (.refusal e.turn reason)
  | .notice _ => none
  | .thinking _ _ => none

/-- Encode a typed `VbmWork.Outcome` directly as a terminal `turn_end` or `refusal` NDJSON event,
using `ChatTrace.endBody` so spend-governor stops map to `refusal` and all other outcomes to `turn_end`. -/
def ndjsonEventOfOutcome (turn : Nat) (o : VbmWork.Outcome) (cancelled : Bool := false) : NdjsonEvent :=
  match ChatTrace.endBody o cancelled with
  | .refusal reason => .refusal turn reason
  | .turnEnd outcome reason => .turnEnd turn outcome reason
  | _ => .turnEnd turn .answered none

/-- Encode a list of `ChatTrace.ChatEvent`s as NDJSON lines, keeping only events mapped by `ndjsonEventOfChatEvent`. -/
def ndjsonLinesOfChatEvents (es : List ChatTrace.ChatEvent) : List String :=
  es.filterMap fun e => (ndjsonEventOfChatEvent e).map NdjsonEvent.toLine

theorem NdjsonEvent.toLine_nonempty (e : NdjsonEvent) : (e.toLine).isEmpty = false := by
  cases e <;> simp [NdjsonEvent.toLine]

theorem ndjsonEventOfChatEvent_user (seq turn : Nat) (txt : String) :
    ndjsonEventOfChatEvent ⟨seq, turn, .user txt⟩ = some (.turnStart turn) := rfl

theorem ndjsonEventOfChatEvent_assistant (seq turn : Nat) (txt : String) :
    ndjsonEventOfChatEvent ⟨seq, turn, .assistant txt⟩ = some (.assistant seq turn txt) := rfl

theorem ndjsonEventOfChatEvent_toolCall (seq turn : Nat) (id tool input : String) :
    ndjsonEventOfChatEvent ⟨seq, turn, .toolCall id tool input⟩ = some (.toolCall seq turn id tool input) := rfl

theorem ndjsonEventOfChatEvent_toolResult (seq turn : Nat) (id : String) (ok : Bool) (out : String) (sz : Nat) (ptr : Option String) :
    ndjsonEventOfChatEvent ⟨seq, turn, .toolResult id ok out sz ptr⟩ = some (.toolResult seq turn id ok out sz) := rfl

theorem ndjsonEventOfChatEvent_usage (seq turn p c o : Nat) (sp : Option String) :
    ndjsonEventOfChatEvent ⟨seq, turn, .usage p c o sp⟩ = some (.usage seq turn p c o sp) := rfl

theorem ndjsonEventOfOutcome_done (turn : Nat) (ev : List VbmWork.Citation) :
    ndjsonEventOfOutcome turn (.done ev) false = .turnEnd turn .answered none := rfl

theorem ndjsonEventOfOutcome_fuse (turn : Nat) (r : String) (ev : List VbmWork.Citation) :
    ndjsonEventOfOutcome turn (.blocked .fuse r ev) false = .refusal turn r := rfl

theorem ndjsonEventOfOutcome_cancelled (turn : Nat) (o : VbmWork.Outcome) :
    ndjsonEventOfOutcome turn o true = .turnEnd turn .aborted none := rfl

example : (NdjsonEvent.turnStart 1).toLine = "{\"type\":\"turn_start\",\"turn\":1}" := by native_decide
example : (NdjsonEvent.turnEnd 1 .answered none).toLine = "{\"type\":\"turn_end\",\"turn\":1,\"outcome\":\"answered\",\"reason\":null}" := by native_decide
example : (ndjsonEventOfOutcome 2 (.blocked .fuse "limit" []) false).toLine = "{\"type\":\"refusal\",\"turn\":2,\"reason\":\"limit\"}" := by native_decide
example : ndjsonLinesOfChatEvents [⟨1, 1, .user "hi"⟩, ⟨2, 1, .notice "rem"⟩, ⟨3, 1, .assistant "ok"⟩] =
    ["{\"type\":\"turn_start\",\"turn\":1}", "{\"type\":\"assistant\",\"seq\":3,\"turn\":1,\"text\":\"ok\"}"] := by native_decide

/-! ## Incremental NDJSON streaming sink (`--output-format ndjson`) -/

/-- Incremental state of the live NDJSON stream: the `ChatTrace` reader state and the next record index. -/
structure NdjsonStreamState where
  st : ChatTrace.St
  idx : Nat := 0

/-- Initial NDJSON stream state, optionally seeded from already-recorded journal entries
(for `--continue` and `--recover`, so prior `puts`, `calls`, `turn`, and `seq` are preserved without re-emitting). -/
def ndjsonInit (prices : Option Spend.Prices := none) (seed : List Entry := []) : NdjsonStreamState :=
  let (st', _) := ChatTrace.go (ChatTrace.St.init prices) 0 seed
  { st := st', idx := seed.length }

/-- Advance the incremental NDJSON stream by one newly appended journal `Entry`,
returning the updated state and the formatted NDJSON lines to emit immediately. -/
def ndjsonStep (s : NdjsonStreamState) (e : Entry) : NdjsonStreamState × List String :=
  let (st', evs) := ChatTrace.step s.st s.idx e
  let lines := evs.filterMap fun (_, ev) => (ndjsonEventOfChatEvent ev).map NdjsonEvent.toLine
  ({ st := st', idx := s.idx + 1 }, lines)

/-- Print one NDJSON line to stdout and flush immediately so pipe consumers see each event live. -/
def ioPrintlnFlush (line : String) : IO Unit := do
  IO.println line
  (← IO.getStdout).flush

/-- Atomically advance an `IO.Ref NdjsonStreamState` on each appended `Entry` and emit any resulting NDJSON lines. -/
def ioNdjsonSink (ref : IO.Ref NdjsonStreamState) (emitLine : String → IO Unit) (e : Entry) : IO Unit := do
  let lines ← ref.modifyGet fun s =>
    let (s', lines) := ndjsonStep s e
    (lines, s')
  lines.forM emitLine

/-- Wrap a journal `append` function so every durable append is immediately mirrored to `onAppend`. -/
def ioAppendStream {Jr : Type} (append : Jr → Entry → IO Unit) (onAppend : Entry → IO Unit) (jr : Jr) (e : Entry) : IO Unit := do
  append jr e
  onAppend e

/-- Open a fenced journal and seed the `IO.Ref NdjsonStreamState` with its existing entries before resuming. -/
def ioOpenFencedSeed {Jr : Type}
    (openFenced : String → Bool → IO (Jr × Array Entry))
    (ref : IO.Ref NdjsonStreamState) (prices : Option Spend.Prices)
    (path : String) (req : Bool) : IO (Jr × Array Entry) := do
  let (jr, entries) ← openFenced path req
  ref.set (ndjsonInit prices entries.toList)
  pure (jr, entries)

/-- Top-level `IO` entry point for `lung-agent` with live NDJSON streaming when `--output-format ndjson` is passed. -/
def ioMainNdjson {Wiring Jr Vars Setup Env ReportRef : Type}
    (mkHooks : Option (IO.Ref NdjsonStreamState) → CoreMainHooks IO Wiring Jr Vars Setup Env ReportRef)
    (leaving : IO.Ref Bool) (args : List String) (imgPrefix : String := "") : IO UInt32 := do
  match (Cli.stripOutputFormat args).1 with
  | .ok .ndjson =>
    let ref ← IO.mkRef (ndjsonInit none [])
    ioMain (mkHooks (some ref)) leaving args imgPrefix
  | _ =>
    ioMain (mkHooks none) leaving args imgPrefix

theorem ndjsonInit_empty_idx (prices : Option Spend.Prices) :
    (ndjsonInit prices []).idx = 0 := rfl

theorem ndjsonStep_idx (s : NdjsonStreamState) (e : Entry) :
    (ndjsonStep s e).1.idx = s.idx + 1 := rfl

theorem ndjsonStep_header (s : NdjsonStreamState) (h : String) :
    (ndjsonStep s (.header h)).2 = [] := by
  simp only [ndjsonStep, ChatTrace.step, ChatTrace.emit, ChatTrace.bodies]
  by_cases h0 : s.st.ctx.turn = 0 <;> simp [h0, ChatTrace.number]

theorem reportOutFor_ndjson_out (session : Bool) (path : String) (report : Option String) :
    (reportOutFor .ndjson session path report).out = [] := rfl

theorem endSayFor_ndjson_out (report : Option String) :
    (endSayFor .ndjson report).out = [] := rfl

-- Non-vacuity witnesses for `ndjsonStep`, `reportOutFor`, and `endSayFor`
example :
    let (s1, l1) := ndjsonStep (ndjsonInit none []) (Entry.put 1 "hello")
    let (s2, l2) := ndjsonStep s1 (Entry.ev (.deliver .owner ⟨0, .ref 1 2⟩) none)
    s1.idx = 1 ∧ l1 = [] ∧ s2.idx = 2 ∧ l2 = ["{\"type\":\"turn_start\",\"turn\":1}"] := by
  native_decide

example :
    (reportOutFor .ndjson true "j" (some "ok")).out = [] ∧
    (reportOutFor .ndjson true "j" (some "ok")).exit = 0 ∧
    (reportOutFor .ndjson false "j" none).exit = 1 ∧
    (endSayFor .ndjson (some "ok")).out = [] := by
  decide

end LungSpec.CoreMainRead
