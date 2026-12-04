import LungSpec.SessionRound
import LungSpec.RecoverPlan
import LungSpec.RoleSetup
import LungSpec.AgentCore
import LungSpec.ChatTrace
/-! # LungSpec.CoreMainRead: what `lung-agent`'s command line decides, as pure functions (decision 0043, decision 0047)

`Lung.CoreMain` (the `lung-agent` interpreter) reads the environment and journals, runs the machine and prints. What it DECIDED beside the plans of `CliPlan`, `RecoverPlan` and `SessionRound` is here, as total functions of typed data, so that
the interpreter only moves bytes:

* **Settings read from the environment**: the model endpoint (`baseOf`), the key (`keyOf`: `LUNG_API_KEY`, else `OPENROUTER_API_KEY`, else empty), the journal's path (`journalPathOf`), the session switch (`sessionOn`, a reviewer is never a
  session), the principal's `stop-all` directory (`stopAllBelow`), the context of the plan (`ctxOf`).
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

/-- The session mode as a run reads it: `--session`, and `--reviewer` makes the run a reviewer (never a session); the run is solo. -/
def sessionOn (sessionFlag reviewer : Bool) : Bool := SessionRound.on sessionFlag reviewer true

theorem sessionOn_reviewer (sessionFlag : Bool) : sessionOn sessionFlag true = false := by
  simp [sessionOn, SessionRound.on, SessionRound.enabled]

theorem sessionOn_solo : sessionOn true false = true := by decide
theorem sessionOn_default : sessionOn false false = false := by decide

/-- The directory `stop-all` looks below: the one asked for, else the instance home. -/
def stopAllBelow (asked : Option String) (home : String) : String := asked.getD home

theorem stopAllBelow_some (d home : String) : stopAllBelow (some d) home = d := rfl
theorem stopAllBelow_none (home : String) : stopAllBelow none home = home := rfl
example : stopAllBelow (some "d") "h" = "d" ∧ stopAllBelow none "h" = "h" := ⟨rfl, rfl⟩

/-- What the plan is given of the world: the profile variable and `HOME`. -/
def ctxOf (profile home : Option String) : CliPlan.Ctx := { profile := profile, home := home }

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
def interruptedNote : String := "[interrupted: the process died while this call was in flight; it was not run again]"

/-- **What the run prints when the machine returns**: a report goes to stdout (exit 0), and under the session switch the round-end note goes to stderr (`SessionRound.roundEndSay`: this process ended its
ROUND, not the run); no report is one stderr line and exit 1. `path` is the journal named in the note. -/
def reportOut (session : Bool) (path : String) (report : Option String) : CliPlan.Output :=
  match report with
  | some r => { out := [s!"report from agent: {r}"], err := if session then [SessionRound.roundEndSay path r] else [] }
  | none => { err := ["no report"], exit := 1 }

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

end LungSpec.CoreMainRead
