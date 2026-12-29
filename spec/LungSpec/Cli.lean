import LungSpec.Delegation
import LungSpec.Questions
import Std.Data.String.ToNat
/-! # The command line of `lung-agent` (glue inventory row 15)

`CoreMain.run` used to decide what a command line means (which verb, which defaults, which argument is a number, which is a usage error)
inside the handler. The grammar is here: `parse : List String → Command` is total and decides everything; the handler only performs the
command it is handed (I/O) and prints `Usage.text` for a refused line. A line that is not understood is a typed `Command.usage`, never a
partly-parsed command.

Theorems: `parse_render` (every canonical command is recovered from its own rendering), `usage_exit` (a refused line exits 2),
`usage_judge_text` / `verb_mem_iff` (the words a refusal prints are the tables' own, and so is the list of verbs).

**A known limitation of the grammar, not fixed here:** the first word of a line decides whether it is a command, so a prompt that
begins with a verb cannot be given to the agent. Five verbs shadow real prompts today — `judge` (`judge SET STATEFILE`),
`route` (`route ITEM-JSON-FILE`), `outcome` (`outcome [JOURNAL]`), `round-end` (`round-end [JOURNAL]`) and `review`
(`review [JOURNAL]`) — and so do the older ones (`stop`, `retire`, `watch`, ...).
What is lost is stated, not hidden: `Command.Canonical` excludes exactly those prompts (a prompt that is one of `verbs` has no
rendering that reads back as itself, which is why `parse_render` takes the hypothesis), and a redesign (an explicit `--prompt`
escape, or a verb taken as one only when its arguments parse) is a change of the grammar for another item, not a guard added to
one verb. -/
namespace LungSpec.Cli
open LungSpec

/-! ### The act names (the vocabulary of `Records`' authority tokens: `ordinary` has none, it needs no grant) -/

def actOfName : String → Option Act
  | "merge" => some .merge | "discard" => some .discard | "irreversible" => some .irreversible
  | "security" => some .securitySensitive | _ => none

def actName : Act → String
  | .merge => "merge" | .discard => "discard" | .irreversible => "irreversible"
  | .securitySensitive => "security" | .ordinary => "ordinary"

/-- No name parses to `ordinary`: an authority token can never name an act that needs no authority. -/
theorem actOfName_ne_ordinary (s : String) : actOfName s ≠ some .ordinary := by
  unfold actOfName; split <;> simp

theorem actOfName_actName (a : Act) (h : a ≠ .ordinary) : actOfName (actName a) = some a := by
  cases a <;> first | exact absurd rfl h | rfl

theorem actOfName_privileged (s : String) (a : Act) (h : actOfName s = some a) : a.needsAuthority = true := by
  unfold actOfName at h; split at h <;> simp_all <;> subst h <;> rfl

/-! ### The grammar -/

def defaultPrompt : String := "Reply with exactly one word: pong."
def defaultJournal : String := "lung-agent.journal"

inductive AuthVerb | login | importPi | status
  deriving DecidableEq

def AuthVerb.word : AuthVerb → String
  | .login => "login" | .importPi => "import-pi" | .status => "status"

/-- The commands that refuse a line they do not understand, each with its own usage text. -/
inductive Usage | stop | auth | judge | route | chat | acp | messageFile | archiveBind | reflect
  deriving DecidableEq

/-- **The names the question table has a row for**: `Questions.setNames`, the table's own list (`setNames_eq`), so the usage
text's `SET:` list is the table's and nothing typed out beside it. Adding a set to `Questions.set` is adding it there, and
the usage text follows it. -/
def setNames : List String := LungSpec.Questions.setNames

/-- **The usage text's `SET:` list is the question table's**: `Cli.setNames` is `Questions.setNames`, and that list is
`Questions.set`'s rows and only them (`Questions.mem_setNames_iff`) — so a set added to the table is offered by the
refusal and nobody has to remember a second copy. -/
theorem setNames_eq : setNames = ["fidelity"] := LungSpec.Questions.mem_setNames_iff_witness.2.2

/-- **A word is a set name exactly when the table names it**: nothing is listed that `Questions.set` refuses, and no row of
the table is left out (`usage_judge_text`, the refusal's list). -/
theorem verb_mem_iff {s : String} : s ∈ setNames ↔ (LungSpec.Questions.set s).isSome :=
  LungSpec.Questions.mem_setNames_iff

/-- The words between a set list's brackets: `a,b,c` and `a` (an empty list has none). -/
def bracketSep (l : List String) : String := ",".intercalate l

/-- The usage text's `SET:` note: the sets the table names, listed once (`setNames`), and nothing typed out beside it. -/
def judgeSetsNote : String := s!"   (SET: {bracketSep setNames})"

/-- The usage of `judge`, built from the set list the table gives (`usage_judge_text`). -/
def judgeUsage : String := "usage: lung-agent judge SET STATEFILE" ++ judgeSetsNote

def Usage.text : Usage → String
  | .stop => "usage: lung-agent stop INSTANCE [reason]"
  | .auth => "usage: lung-agent auth login|import-pi|status   (LUNG_AUTH_PROFILE selects the login profile)"
  | .judge => judgeUsage
  | .route => "usage: lung-agent route ITEM-JSON-FILE"
  | .chat => "usage: lung-agent chat-events JOURNAL [--after N]"
  | .acp => "usage: lung-agent --acp [--continue JOURNAL]"
  | .messageFile => "usage: lung-agent [chat] --message-file PATH|-"
  | .archiveBind => "usage: lung-agent archive-bind JOURNAL REVIEWED_HEAD"
  | .reflect => "usage: lung-agent reflect JOURNAL [--revisit EPOCH | --prior TURN]"

/-- **`judge`'s refusal lists the table's sets and only them**: the `SET:` words are `setNames`, which is `Questions.set`'s
rows (`verb_mem_iff`), so the usage text has no second copy of the table to fall out of step. -/
theorem usage_judge_text :
    Usage.text .judge = "usage: lung-agent judge SET STATEFILE   (SET: " ++ bracketSep setNames ++ ")" ∧
      judgeSetsNote = "   (SET: fidelity)" :=
  ⟨rfl, by decide⟩

/-- The exit code of a refused line (the same for every command). -/
def Usage.exit (_ : Usage) : Nat := 2

theorem usage_exit (u : Usage) : u.exit = 2 := rfl

inductive Reflection
  | next
  | epoch (seq : Nat)
  | prior (turn : Nat)
  deriving DecidableEq, Repr

inductive Command
  | run (prompt : String)
  | runFile (file : String)
  | recover (path : String)
  | models
  | limits
  | verifyJournal (path : String)
  | archiveBind (path head : String)
  | reflect (path : String) (revisit : Reflection)
  | numbers (path : String)      -- `usage JOURNAL`: the per-call numbers of a journal (`LungSpec.CallNumbers`)
  | outcome (path : String)      -- `outcome JOURNAL`: the run's typed end, one JSON line (`LungSpec.Outcome.outcomeOf`); a journal with no outcome record says `none`
  | roundEnd (path : String)     -- `round-end JOURNAL`: the LAST round end's typed payload, one JSON line (`LungSpec.SessionRound.roundOutcomeOf`): what a harness reads a session's item from; a journal with no round end says `none`
  | close (path json : String)   -- `close JOURNAL OUTCOME-JSON`: the harness appends the RUN END to a journal at a round end (`LungSpec.SessionRound.closeVerdict`); a run that ended, or a journal not at a round end, is refused
  | closeOf (path file : String) -- `close JOURNAL --outcome-file PATH`: the same, the outcome JSON read WHOLE from a file (a failure's text does not fit a command line, and shell quoting eats newlines)
  | cont (path message : String) -- `--continue JOURNAL --message TEXT`: wake the session (`Session.wake`), append the message as one follow-up event, and run to the next round end (`LungSpec.SessionRound`)
  | contFile (path file : String) -- `--continue JOURNAL --message-file PATH`: the same, the message read WHOLE from a file (the lander's complete output, never a digest of it)
  | chatEvents (path : String) (after : Nat) -- `chat-events JOURNAL [--after N]`: the session's typed events as JSON lines (`LungSpec.ChatTrace`), those after the Nth; the flag absent is the whole list (`after 0`)
  | review (path : String)       -- `review JOURNAL`: a reviewer's typed result, one JSON line (`LungSpec.ReviewTool.verdictOfJournal` and its findings); no valid report is `unreviewed`
  | judge (set stateFile : String) -- `judge SET STATEFILE`: the decision model's answers to a named set of typed questions about the state, one JSON line (`LungSpec.JudgeRun.judgeLine`)
  | routeCommand (itemFile : String) -- `route ITEM-JSON-FILE`: the item's class, level, model and reasoning parameter, one JSON line (`LungSpec.RouteRun.line`)
  | ls
  | retire (id : String)
  | stop (id why : String)
  | stopAll (dir : Option String)          -- `stop-all [CHIEF_DIR]`: the owner's stop to every unretired running member below the directory
  | watch (arg : String) (from_ : Nat)
  | auth (v : AuthVerb)
  | acp (continueJournal : Option String := none) -- `--acp [--continue JOURNAL]`: serve ACP v1 JSON-RPC 2.0 over stdio, optionally resuming an existing journal
  | version
  | usage (u : Usage)

/-- The words that open a command; any other first word is the prompt of a run. -/
def verbs : List String :=
  ["--recover", "models", "limits", "verify-journal", "archive-bind", "reflect", "usage", "outcome", "round-end", "chat-events", "review", "close", "--continue", "--message-file", "judge", "route", "ls", "retire", "stop", "stop-all", "watch", "auth", "--acp", "--version"]

def parseAuth (r : List String) : Command :=
  match r.getD 0 "" with
  | "login" => .auth .login
  | "import-pi" => .auth .importPi
  | "status" => .auth .status
  | _ => .usage .auth

/-- `--continue JOURNAL [--message TEXT | --message-file PATH]`: the journal (the default one, as `--recover` has it), then either the
message as the words after `--message`, joined by one space (quoting is the caller's), or a PATH whose whole text is the message
(`--message-file`: what a failure too long for a command line, or one whose newlines a shell would eat, is given by). A line with
neither continues with an empty message (a nudge); a line naming both takes the first flag that names one, and `--message` takes
every word after it, so it must come last. -/
def parseContinue (r : List String) : Command :=
  match r.drop 1 with
  | "--message-file" :: f :: _ => .contFile (r.getD 0 defaultJournal) f
  | "--message" :: ws => .cont (r.getD 0 defaultJournal) (" ".intercalate ws)
  | _ => .cont (r.getD 0 defaultJournal) ""

/-- `close JOURNAL [OUTCOME-JSON | --outcome-file PATH]`: the outcome JSON on the line, or the whole text of a file. Today's
line is unchanged: `close JOURNAL JSON`, and `close JOURNAL` with no JSON at all (refused as an outcome that does not decode). -/
def parseClose (r : List String) : Command :=
  match r.drop 1 with
  | "--outcome-file" :: f :: _ => .closeOf (r.getD 0 defaultJournal) f
  | j :: _ => .close (r.getD 0 defaultJournal) j
  | [] => .close (r.getD 0 defaultJournal) ""

/-- `chat-events JOURNAL [--after N]`: the journal (the default one with no word), and the count of events already seen (absent: 0, the whole list). Any other shape, or an N that is not a number, is refused with the usage. -/
def parseChat (r : List String) : Command :=
  match r with
  | [] => .chatEvents defaultJournal 0
  | [p] => .chatEvents p 0
  | [p, "--after", n] => match n.toNat? with
    | some k => .chatEvents p k
    | none => .usage .chat
  | _ => .usage .chat

/-- `watch ARG [FROM]`: a FROM that is not a number reads as 0 (it used to panic, then read as 0: the diagnostic is gone, the behaviour is the same). -/
def parseWatch (r : List String) : Command :=
  .watch (r.getD 0 defaultJournal) (((r.getD 1 "0").toNat?).getD 0)

/-- `--acp [--continue JOURNAL]`: serve ACP v1 JSON-RPC 2.0 over stdio, optionally resuming an existing journal.
Any other trailing arguments fail closed with `.usage .acp`. -/
def parseAcp : List String → Command
  | [] => .acp none
  | ["--continue", j] => .acp (some j)
  | _ => .usage .acp

def parseVerb (w : String) (r : List String) : Command :=
  match w with
  | "--recover" => .recover (r.getD 0 defaultJournal)
  | "models" => .models
  | "limits" => .limits
  | "verify-journal" => .verifyJournal (r.getD 0 defaultJournal)
  | "reflect" => match r with
    | [p] => .reflect p .next
    | [p, "--prior", n] => match n.toNat? with
      | some i => .reflect p (.prior i)
      | none => .usage .reflect
    | [p, "--revisit", n] => match n.toNat? with
      | some i => .reflect p (.epoch i)
      | none => .usage .reflect
    | _ => .usage .reflect
  | "archive-bind" => match r with | [p, head] => .archiveBind p head | _ => .usage .archiveBind
  | "usage" => .numbers (r.getD 0 defaultJournal)
  | "outcome" => .outcome (r.getD 0 defaultJournal)
  | "round-end" => .roundEnd (r.getD 0 defaultJournal)
  | "chat-events" => parseChat r
  | "review" => .review (r.getD 0 defaultJournal)
  | "close" => parseClose r
  | "--continue" => parseContinue r
  | "--message-file" => match r with | f :: _ => .runFile f | [] => .usage .messageFile
  | "judge" => match r with | set :: f :: _ => .judge set f | _ => .usage .judge
  | "route" => match r with | f :: _ => .routeCommand f | [] => .usage .route
  | "ls" => .ls
  | "retire" => .retire (r.getD 0 "")
  | "stop" => match r with | id :: why => .stop id (" ".intercalate why) | [] => .usage .stop
  | "stop-all" => .stopAll r.head?
  | "watch" => parseWatch r
  | "auth" => parseAuth r
  | "--acp" => parseAcp r
  | "--version" => .version
  | _ => .run w

/-- Strip the `--no-sig` harness seam flag from `args`, returning `(noSig, rest)`. -/
def stripNoSig (args : List String) : Bool × List String :=
  (args.contains "--no-sig", args.filter (· != "--no-sig"))

theorem stripNoSig_absent (args : List String) (h : "--no-sig" ∉ args) : stripNoSig args = (false, args) := by
  simp only [stripNoSig, List.contains_eq_mem, decide_eq_false h, Prod.mk.injEq, true_and]
  exact List.filter_eq_self.mpr fun a ha => bne_iff_ne.mpr fun he => h (he ▸ ha)

example : stripNoSig ["--no-sig", "outcome", "j"] = (true, ["outcome", "j"]) := rfl
example : stripNoSig ["outcome", "j"] = (false, ["outcome", "j"]) := rfl

/-- Strip the explicit `--session` CLI mode flag from `args`, returning `(session, rest)`.
Direct CLI runs omit `--session` and keep the non-session default (`session = false`). -/
def stripSession (args : List String) : Bool × List String :=
  (args.contains "--session", args.filter (· != "--session"))

theorem stripSession_absent (args : List String) (h : "--session" ∉ args) : stripSession args = (false, args) := by
  simp only [stripSession, List.contains_eq_mem, decide_eq_false h, Prod.mk.injEq, true_and]
  exact List.filter_eq_self.mpr fun a ha => bne_iff_ne.mpr fun he => h (he ▸ ha)

example : stripSession ["--session", "Fix it."] = (true, ["Fix it."]) := rfl
example : stripSession ["Fix it."] = (false, ["Fix it."]) := rfl

/-- Strip the explicit `chat` CLI mode flag from `args`, returning `(chat, rest)`.
`lung-agent chat ...` runs in conversational session mode (plain replies end the round as `done` without reminders). -/
def stripChat (args : List String) : Bool × List String :=
  match args with
  | "chat" :: rest => (true, rest)
  | _ => (false, args)

theorem stripChat_absent (args : List String) (h : args.head? ≠ some "chat") : stripChat args = (false, args) := by
  cases args with
  | nil => rfl
  | cons x xs =>
    have hx : x ≠ "chat" := fun he => h (by simp [he])
    simp [stripChat, hx]

example : stripChat ["chat", "Say hello."] = (true, ["Say hello."]) := rfl
example : stripChat ["chat", "--continue", "j", "--message", "hi"] = (true, ["--continue", "j", "--message", "hi"]) := rfl
example : stripChat ["Say hello."] = (false, ["Say hello."]) := rfl

/-- Strip the explicit `--reviewer` CLI mode flag from `args`, returning `(reviewer, rest)`.
Direct CLI runs omit `--reviewer` and keep the solo-coder default (`reviewer = false`). -/
def stripReviewer (args : List String) : Bool × List String :=
  (args.contains "--reviewer", args.filter (· != "--reviewer"))

theorem stripReviewer_absent (args : List String) (h : "--reviewer" ∉ args) : stripReviewer args = (false, args) := by
  simp only [stripReviewer, List.contains_eq_mem, decide_eq_false h, Prod.mk.injEq, true_and]
  exact List.filter_eq_self.mpr fun a ha => bne_iff_ne.mpr fun he => h (he ▸ ha)

example : stripReviewer ["--reviewer", "Review the change."] = (true, ["Review the change."]) := rfl
example : stripReviewer ["Review the change."] = (false, ["Review the change."]) := rfl

/-- Strip repeatable `--image PATH` flags from `args`, returning `(imagePaths, rest)`. -/
def stripImages : List String → List String × List String
  | [] => ([], [])
  | x :: rest =>
    if x == "--image" then
      match rest with
      | p :: rest' =>
        let (ps, r) := stripImages rest'
        (p :: ps, r)
      | [] => ([], [x])
    else
      let (ps, r) := stripImages rest
      (ps, x :: r)

theorem stripImages_absent (args : List String) (h : "--image" ∉ args) : stripImages args = ([], args) := by
  induction args with
  | nil => rfl
  | cons a rest ih =>
    have ha : (a == "--image") = false := beq_false_of_ne (fun he => h (he ▸ List.mem_cons_self ..))
    have hr : "--image" ∉ rest := fun hm => h (List.mem_cons_of_mem a hm)
    unfold stripImages
    simp [ha, ih hr]

example : stripImages ["--image", "a.jpg", "chat", "--image", "b.png", "describe"] = (["a.jpg", "b.png"], ["chat", "describe"]) := rfl
example : stripImages ["chat", "hello"] = ([], ["chat", "hello"]) := rfl

/-- Strip the `--no-orient` test/golden opt-out flag from `args`, returning `(noOrient, rest)`. -/
def stripNoOrient (args : List String) : Bool × List String :=
  (args.contains "--no-orient", args.filter (· != "--no-orient"))

theorem stripNoOrient_absent (args : List String) (h : "--no-orient" ∉ args) : stripNoOrient args = (false, args) := by
  simp only [stripNoOrient, List.contains_eq_mem, decide_eq_false h, Prod.mk.injEq, true_and]
  exact List.filter_eq_self.mpr fun a ha => bne_iff_ne.mpr fun he => h (he ▸ ha)

example : stripNoOrient ["--no-orient", "go"] = (true, ["go"]) := rfl
example : stripNoOrient ["go"] = (false, ["go"]) := rfl

/-- Strip the `--no-skills` test/golden opt-out flag from `args`, returning `(noSkills, rest)`. -/
def stripNoSkills (args : List String) : Bool × List String :=
  (args.contains "--no-skills", args.filter (· != "--no-skills"))

theorem stripNoSkills_absent (args : List String) (h : "--no-skills" ∉ args) : stripNoSkills args = (false, args) := by
  simp only [stripNoSkills, List.contains_eq_mem, decide_eq_false h, Prod.mk.injEq, true_and]
  exact List.filter_eq_self.mpr fun a ha => bne_iff_ne.mpr fun he => h (he ▸ ha)

example : stripNoSkills ["--no-skills", "go"] = (true, ["go"]) := rfl
example : stripNoSkills ["go"] = (false, ["go"]) := rfl

/-- Strip the `--cache VALUE` route cache-marker setting from `args`, returning `(cache, rest)`. -/
def stripCache : List String → Option String × List String
  | [] => (none, [])
  | ["--cache"] => (some "", [])
  | "--cache" :: v :: rest => (some v, rest)
  | x :: rest =>
    let (c, rest') := stripCache rest
    (c, x :: rest')

theorem stripCache_absent (args : List String) (h : "--cache" ∉ args) :
    stripCache args = (none, args) := by
  induction args with
  | nil => rfl
  | cons x rest ih =>
    have hx : x ≠ "--cache" := fun he => h (he ▸ List.mem_cons_self ..)
    have hr : "--cache" ∉ rest := fun hm => h (List.mem_cons_of_mem x hm)
    cases rest with
    | nil => simp [stripCache, hx]
    | cons y ys => simp [stripCache, hx, ih hr]

example : stripCache ["--cache", "breakpoint", "Fix it."] = (some "breakpoint", ["Fix it."]) := rfl
example : stripCache ["Fix it."] = (none, ["Fix it."]) := rfl

/-- Output format for `lung-agent` stdout (`text` default, or `ndjson` streaming). -/
inductive OutputFormat where
  | text
  | ndjson
  deriving DecidableEq, Repr

/-- The canonical CLI spelling of an `OutputFormat`. -/
def OutputFormat.word : OutputFormat → String
  | .text => "text"
  | .ndjson => "ndjson"

/-- The closed list of `--output-format` values. -/
def OutputFormat.values : List String := ["text", "ndjson"]

/-- Parse `--output-format` fail-closed: only `"text"` and `"ndjson"` are accepted. -/
def OutputFormat.ofString? : String → Option OutputFormat
  | "text" => some .text
  | "ndjson" => some .ndjson
  | _ => none

theorem OutputFormat.ofString?_text : OutputFormat.ofString? "text" = some .text := rfl
theorem OutputFormat.ofString?_ndjson : OutputFormat.ofString? "ndjson" = some .ndjson := rfl

theorem OutputFormat.ofString?_word (f : OutputFormat) : OutputFormat.ofString? f.word = some f := by
  cases f <;> rfl

theorem OutputFormat.word_inj {a b : OutputFormat} (h : a.word = b.word) : a = b := by
  cases a <;> cases b <;> simp_all [OutputFormat.word]

theorem OutputFormat.ofString?_closed (s : String) :
    (OutputFormat.ofString? s).isSome = true ↔ s = "text" ∨ s = "ndjson" := by
  by_cases h1 : s = "text"
  · subst h1; simp [OutputFormat.ofString?]
  · by_cases h2 : s = "ndjson"
    · subst h2; simp [OutputFormat.ofString?]
    · simp [OutputFormat.ofString?, h1, h2]

theorem OutputFormat.ofString?_none (s : String) (h1 : s ≠ "text") (h2 : s ≠ "ndjson") :
    OutputFormat.ofString? s = none := by
  rw [← Option.not_isSome_iff_eq_none]
  intro hs
  rcases (OutputFormat.ofString?_closed s).1 hs with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

/-- Usage refusal line for an invalid or missing `--output-format` argument. -/
def outputFormatUsage (v : Option String) : String :=
  match v with
  | none => "usage: lung-agent --output-format text|ndjson (missing value)"
  | some raw => s!"usage: lung-agent --output-format text|ndjson (got: {raw})"

/-- Strip `--output-format text|ndjson` from `args`, defaulting to `.ok .text` when absent and failing closed on missing or invalid values. -/
def stripOutputFormat : List String → Except String OutputFormat × List String
  | [] => (.ok .text, [])
  | ["--output-format"] => (.error (outputFormatUsage none), [])
  | "--output-format" :: v :: rest =>
    match OutputFormat.ofString? v with
    | some fmt => (.ok fmt, rest)
    | none => (.error (outputFormatUsage (some v)), rest)
  | x :: rest =>
    let (fmt, rest') := stripOutputFormat rest
    (fmt, x :: rest')

theorem stripOutputFormat_absent (args : List String) (h : "--output-format" ∉ args) :
    stripOutputFormat args = (.ok .text, args) := by
  induction args with
  | nil => rfl
  | cons x rest ih =>
    have hx : x ≠ "--output-format" := fun he => h (he ▸ List.mem_cons_self ..)
    have hr : "--output-format" ∉ rest := fun hm => h (List.mem_cons_of_mem x hm)
    cases rest with
    | nil => simp [stripOutputFormat, hx]
    | cons y ys => simp [stripOutputFormat, hx, ih hr]

theorem stripOutputFormat_missing :
    stripOutputFormat ["--output-format"] = (.error (outputFormatUsage none), []) := rfl

theorem stripOutputFormat_valid (fmt : OutputFormat) (rest : List String) :
    stripOutputFormat ("--output-format" :: fmt.word :: rest) = (.ok fmt, rest) := by
  cases fmt <;> rfl

theorem stripOutputFormat_invalid (v : String) (rest : List String) (h : OutputFormat.ofString? v = none) :
    stripOutputFormat ("--output-format" :: v :: rest) = (.error (outputFormatUsage (some v)), rest) := by
  simp [stripOutputFormat, h]

example : stripOutputFormat ["Fix it."] = (.ok .text, ["Fix it."]) := rfl
example : stripOutputFormat ["--output-format", "ndjson", "Fix it."] = (.ok .ndjson, ["Fix it."]) := rfl
example : stripOutputFormat ["--output-format", "text", "Fix it."] = (.ok .text, ["Fix it."]) := rfl
example : stripOutputFormat ["--output-format"] = (.error (outputFormatUsage none), []) := rfl
example : stripOutputFormat ["--output-format", "yaml", "Fix it."] = (.error (outputFormatUsage (some "yaml")), ["Fix it."]) := rfl

/-- Strip the `--test-crash-after N` fault-injection test hook from `args`, returning `(crashAfter, rest)`. -/
def stripTestCrashAfter : List String → Option Nat × List String
  | [] => (none, [])
  | ["--test-crash-after"] => (none, [])
  | "--test-crash-after" :: n :: rest => (n.toNat?, rest)
  | x :: rest =>
    let (k, rest') := stripTestCrashAfter rest
    (k, x :: rest')

theorem stripTestCrashAfter_absent (args : List String) (h : "--test-crash-after" ∉ args) :
    stripTestCrashAfter args = (none, args) := by
  induction args with
  | nil => rfl
  | cons x rest ih =>
    have hx : x ≠ "--test-crash-after" := fun he => h (he ▸ List.mem_cons_self ..)
    have hr : "--test-crash-after" ∉ rest := fun hm => h (List.mem_cons_of_mem x hm)
    cases rest with
    | nil => simp [stripTestCrashAfter, hx]
    | cons y ys => simp [stripTestCrashAfter, hx, ih hr]

example : stripTestCrashAfter ["--test-crash-after", "2", "Compute."] = (some 2, ["Compute."]) := by
  simp [stripTestCrashAfter]
  exact Nat.toNat?_repr 2
example : stripTestCrashAfter ["Compute."] = (none, ["Compute."]) := rfl
example : stripTestCrashAfter ["--test-crash-after", "x", "Compute."] = (none, ["Compute."]) := by
  simp [stripTestCrashAfter]
  rw [Bool.eq_false_iff]
  intro h
  rw [← String.isNat_toSlice, String.Slice.isNat_iff] at h
  simp at h

/-- The whole grammar: total. No arguments is the default prompt; anything that is not a verb is the prompt. -/
def parse : List String → Command
  | [] => .run defaultPrompt
  | w :: r => parseVerb w r

/-! ### Rendering, and the round trip -/

def Command.render : Command → List String
  | .run p => [p]
  | .runFile f => ["--message-file", f]
  | .recover p => ["--recover", p]
  | .models => ["models"]
  | .limits => ["limits"]
  | .verifyJournal p => ["verify-journal", p]
  | .archiveBind p h => ["archive-bind", p, h]
  | .reflect p .next => ["reflect", p]
  | .reflect p (.epoch n) => ["reflect", p, "--revisit", Nat.repr n]
  | .reflect p (.prior n) => ["reflect", p, "--prior", Nat.repr n]
  | .numbers p => ["usage", p]
  | .outcome p => ["outcome", p]
  | .roundEnd p => ["round-end", p]
  | .chatEvents p n => ["chat-events", p, "--after", Nat.repr n]
  | .review p => ["review", p]
  | .close p j => ["close", p, j]
  | .closeOf p f => ["close", p, "--outcome-file", f]
  | .cont p m => ["--continue", p, "--message", m]
  | .contFile p f => ["--continue", p, "--message-file", f]
  | .judge s f => ["judge", s, f]
  | .routeCommand f => ["route", f]
  | .ls => ["ls"]
  | .retire id => ["retire", id]
  | .stop id why => ["stop", id, why]
  | .stopAll d => "stop-all" :: d.toList
  | .watch a n => ["watch", a, Nat.repr n]
  | .auth v => ["auth", v.word]
  | .acp none => ["--acp"]
  | .acp (some j) => ["--acp", "--continue", j]
  | .version => ["--version"]
  | .usage .stop => ["stop"]
  | .usage .auth => ["auth"]
  | .usage .judge => ["judge"]
  | .usage .route => ["route"]
  | .usage .chat => ["chat-events", "a", "b", "c"]
  | .usage .acp => ["--acp", "--bad"]
  | .usage .messageFile => ["--message-file"]
  | .usage .archiveBind => ["archive-bind"]
  | .usage .reflect => ["reflect"]

/-- The commands whose rendering is read back as themselves: a run whose prompt is not a verb (it would be read as that verb). Every other command is canonical as it stands. -/
def Command.Canonical : Command → Prop
  | .run p => p ∉ verbs
  | _ => True




/-- **The round trip.** Every canonical command is recovered from the arguments it renders to. -/
theorem parse_render (c : Command) (h : c.Canonical) : parse c.render = c := by
  cases c with
  | run p =>
    simp only [Command.Canonical, verbs] at h
    simp only [Command.render, parse, parseVerb]
    split <;> simp_all
  | runFile f => rfl
  | recover p => rfl
  | models => rfl
  | limits => rfl
  | verifyJournal p => rfl
  | archiveBind p head => rfl
  | reflect p n => cases n <;> simp [Command.render,parse,parseVerb,Nat.toNat?_repr]
  | numbers p => rfl
  | outcome p => rfl
  | roundEnd p => rfl
  | chatEvents p n => simp [Command.render, parse, parseVerb, parseChat, Nat.toNat?_repr]
  | review p => rfl
  | close p j => simp [Command.render, parse, parseVerb, parseClose]
  | closeOf p f => simp [Command.render, parse, parseVerb, parseClose]
  | cont p m => simp [Command.render, parse, parseVerb, parseContinue, String.intercalate_singleton]
  | contFile p f => simp [Command.render, parse, parseVerb, parseContinue]
  | judge s f => rfl
  | routeCommand f => rfl
  | ls => rfl
  | retire id => rfl
  | stop id why => simp [Command.render, parse, parseVerb, String.intercalate_singleton]
  | stopAll d => cases d <;> rfl
  | watch a n => simp [Command.render, parse, parseVerb, parseWatch, Nat.toNat?_repr]
  | auth v => cases v <;> rfl
  | acp j => cases j <;> rfl
  | version => rfl
  | usage u => cases u <;> rfl

/-- `--acp` with no arguments parses to `.acp none` and roundtrips. -/
theorem parse_acp_empty : parse ["--acp"] = .acp none := rfl

/-- `--acp --continue JOURNAL` parses to `.acp (some j)` and roundtrips. -/
theorem parse_acp_continue (j : String) : parse ["--acp", "--continue", j] = .acp (some j) := rfl

/-- `--acp` with any invalid trailing arguments fails closed to `.usage .acp` (exit 2). -/
theorem parse_acp_missing_journal : parse ["--acp", "--continue"] = .usage .acp := rfl

example : parse (Command.acp none).render = .acp none := parse_render _ trivial
example : parse (Command.acp (some "session.journal")).render = .acp (some "session.journal") :=
  parse_render _ trivial
example : parse (Command.usage .acp).render = .usage .acp := parse_render _ trivial

example : parse ["--message-file", "/tmp/prompt.txt"] = .runFile "/tmp/prompt.txt" := rfl
example : parse ["--message-file", "-"] = .runFile "-" := rfl
example : parse ["--message-file"] = .usage .messageFile := rfl

end LungSpec.Cli
