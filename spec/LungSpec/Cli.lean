import LungSpec.Delegation
import LungSpec.Questions
import Std.Data.String.ToNat
/-! # The command line of `lung-agent` (glue inventory row 15)

`CoreMain.run` used to decide what a command line means (which verb, which defaults, which argument is a number, which is a usage error)
inside the handler. The grammar is here: `parse : List String → Command` is total and decides everything; the handler only performs the
command it is handed (I/O) and prints `Usage.text` for a refused line. A line that is not understood is a typed `Command.usage`, never a
partly-parsed command: in particular `Command.grant` carries `List Act`, so a grant reaches `mint` only with acts that were parsed.

Theorems: `parse_render` (every canonical command is recovered from its own rendering), `parse_grant_sound` / `grant_acts_privileged`
(a grant's acts were all parsed from the argument, none is `ordinary`, there is at least one), `usage_exit` (a refused line exits 2),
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

/-! ### The act names (the principal's vocabulary: `ordinary` has none, it needs no grant) -/

def actOfName : String → Option Act
  | "merge" => some .merge | "discard" => some .discard | "irreversible" => some .irreversible
  | "security" => some .securitySensitive | _ => none

def actName : Act → String
  | .merge => "merge" | .discard => "discard" | .irreversible => "irreversible"
  | .securitySensitive => "security" | .ordinary => "ordinary"

/-- No name parses to `ordinary`: a grant can never name an act that needs no authority. -/
theorem actOfName_ne_ordinary (s : String) : actOfName s ≠ some .ordinary := by
  unfold actOfName; split <;> simp

theorem actOfName_actName (a : Act) (h : a ≠ .ordinary) : actOfName (actName a) = some a := by
  cases a <;> first | exact absurd rfl h | rfl

theorem actName_no_comma (a : Act) : ',' ∉ (actName a).toList := by
  cases a <;> decide

theorem actOfName_privileged (s : String) (a : Act) (h : actOfName s = some a) : a.needsAuthority = true := by
  unfold actOfName at h; split at h <;> simp_all <;> subst h <;> rfl

/-! ### The grammar -/

/-- A comma-separated act list: `merge,discard`; an empty item is an unparsed act (`merge,` is refused), as is any name `actOfName` refuses. -/
def splitCommas (s : String) : List String := (s.split ',').toList.map (·.copy)

def actsOfCsv (s : String) : Option (List Act) := (splitCommas s).mapM actOfName

def defaultPrompt : String := "Reply with exactly one word: pong."
def defaultJournal : String := "lung-agent.journal"

inductive AuthVerb | login | importPi | status
  deriving DecidableEq

def AuthVerb.word : AuthVerb → String
  | .login => "login" | .importPi => "import-pi" | .status => "status"

/-- The commands that refuse a line they do not understand, each with its own usage text. -/
inductive Usage | stop | auth | resolve | away | grant | judge | route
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
  | .resolve => "usage: lung-agent resolve KEY \"answer\""
  | .away => "usage: lung-agent away on|off"
  | .grant => "usage: lung-agent grant PROJECT REQUEST merge[,discard,irreversible,security]"
  | .judge => judgeUsage
  | .route => "usage: lung-agent route ITEM-JSON-FILE"

/-- **`judge`'s refusal lists the table's sets and only them**: the `SET:` words are `setNames`, which is `Questions.set`'s
rows (`verb_mem_iff`), so the usage text has no second copy of the table to fall out of step. -/
theorem usage_judge_text :
    Usage.text .judge = "usage: lung-agent judge SET STATEFILE   (SET: " ++ bracketSep setNames ++ ")" ∧
      judgeSetsNote = "   (SET: fidelity)" :=
  ⟨rfl, by decide⟩

/-- The exit code of a refused line (the same for every command). -/
def Usage.exit (_ : Usage) : Nat := 2

theorem usage_exit (u : Usage) : u.exit = 2 := rfl

inductive Command
  | run (prompt : String)
  | recover (path : String)
  | models
  | limits
  | verifyJournal (path : String)
  | numbers (path : String)      -- `usage JOURNAL`: the per-call numbers of a journal (`LungSpec.CallNumbers`)
  | outcome (path : String)      -- `outcome JOURNAL`: the run's typed end, one JSON line (`LungSpec.Outcome.outcomeOf`); a journal with no outcome record says `none`
  | roundEnd (path : String)     -- `round-end JOURNAL`: the LAST round end's typed payload, one JSON line (`LungSpec.SessionRound.roundOutcomeOf`): what a harness reads a session's item from; a journal with no round end says `none`
  | close (path json : String)   -- `close JOURNAL OUTCOME-JSON`: the harness appends the RUN END to a journal at a round end (`LungSpec.SessionRound.closeVerdict`); a run that ended, or a journal not at a round end, is refused
  | closeOf (path file : String) -- `close JOURNAL --outcome-file PATH`: the same, the outcome JSON read WHOLE from a file (a failure's text does not fit a command line, and shell quoting eats newlines)
  | cont (path message : String) -- `--continue JOURNAL --message TEXT`: wake the session (`Session.wake`), append the message as one follow-up event, and run to the next round end (`LungSpec.SessionRound`)
  | contFile (path file : String) -- `--continue JOURNAL --message-file PATH`: the same, the message read WHOLE from a file (the lander's complete output, never a digest of it)
  | review (path : String)       -- `review JOURNAL`: a reviewer's typed result, one JSON line (`LungSpec.ReviewTool.verdictOfJournal` and its findings); no valid report is `unreviewed`
  | judge (set stateFile : String) -- `judge SET STATEFILE`: the decision model's answers to a named set of typed questions about the state, one JSON line (`LungSpec.JudgeRun.judgeLine`)
  | routeCommand (itemFile : String) -- `route ITEM-JSON-FILE`: the item's class, level, model and reasoning parameter, one JSON line (`LungSpec.RouteRun.line`)
  | ls
  | retire (id : String)
  | stop (id why : String)
  | stopAll (dir : Option String)          -- `stop-all [CHIEF_DIR]`: the owner's stop to every unretired running member below the directory
  | watch (arg : String) (from_ : Nat)
  | auth (v : AuthVerb)
  | resolve (key : Nat) (answer : String)
  | away (on : Bool)
  | grant (project request : Nat) (acts : List Act)
  | wake
  | version
  | usage (u : Usage)

/-- The words that open a command; any other first word is the prompt of a run. -/
def verbs : List String :=
  ["--recover", "models", "limits", "verify-journal", "usage", "outcome", "round-end", "review", "close", "--continue", "judge", "route", "ls", "retire", "stop", "stop-all", "watch", "auth", "resolve", "away", "grant", "wake", "--version"]

def parseAuth (r : List String) : Command :=
  match r.getD 0 "" with
  | "login" => .auth .login
  | "import-pi" => .auth .importPi
  | "status" => .auth .status
  | _ => .usage .auth

def parseGrant (r : List String) : Command :=
  match (r.getD 0 "").toNat?, (r.getD 1 "").toNat?, actsOfCsv (r.getD 2 "") with
  | some p, some q, some as => .grant p q as
  | _, _, _ => .usage .grant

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

/-- `watch ARG [FROM]`: a FROM that is not a number reads as 0 (it used to panic, then read as 0: the diagnostic is gone, the behaviour is the same). -/
def parseWatch (r : List String) : Command :=
  .watch (r.getD 0 defaultJournal) (((r.getD 1 "0").toNat?).getD 0)

/-- `close` parses to `close`, `closeOf` or a usage only: a grant's constructor cannot come out of it (the refusal branch of
`parse_grant_sound` needs exactly that). -/
theorem parseClose_not_grant (r : List String) (p q : Nat) (as : List Act) : parseClose r ≠ .grant p q as := by
  unfold parseClose
  split <;> simp

def parseVerb (w : String) (r : List String) : Command :=
  match w with
  | "--recover" => .recover (r.getD 0 defaultJournal)
  | "models" => .models
  | "limits" => .limits
  | "verify-journal" => .verifyJournal (r.getD 0 defaultJournal)
  | "usage" => .numbers (r.getD 0 defaultJournal)
  | "outcome" => .outcome (r.getD 0 defaultJournal)
  | "round-end" => .roundEnd (r.getD 0 defaultJournal)
  | "review" => .review (r.getD 0 defaultJournal)
  | "close" => parseClose r
  | "--continue" => parseContinue r
  | "judge" => match r with | set :: f :: _ => .judge set f | _ => .usage .judge
  | "route" => match r with | f :: _ => .routeCommand f | [] => .usage .route
  | "ls" => .ls
  | "retire" => .retire (r.getD 0 "")
  | "stop" => match r with | id :: why => .stop id (" ".intercalate why) | [] => .usage .stop
  | "stop-all" => .stopAll r.head?
  | "watch" => parseWatch r
  | "auth" => parseAuth r
  | "resolve" => match (r.getD 0 "").toNat? with | some k => .resolve k (r.getD 1 "") | none => .usage .resolve
  | "away" => match r.getD 0 "" with | "on" => .away true | "off" => .away false | _ => .usage .away
  | "grant" => parseGrant r
  | "wake" => .wake
  | "--version" => .version
  | _ => .run w

/-- The whole grammar: total. No arguments is the default prompt; anything that is not a verb is the prompt. -/
def parse : List String → Command
  | [] => .run defaultPrompt
  | w :: r => parseVerb w r

/-! ### Rendering, and the round trip -/

def Command.render : Command → List String
  | .run p => [p]
  | .recover p => ["--recover", p]
  | .models => ["models"]
  | .limits => ["limits"]
  | .verifyJournal p => ["verify-journal", p]
  | .numbers p => ["usage", p]
  | .outcome p => ["outcome", p]
  | .roundEnd p => ["round-end", p]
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
  | .resolve k ans => ["resolve", Nat.repr k, ans]
  | .away b => ["away", if b then "on" else "off"]
  | .grant p q as => ["grant", Nat.repr p, Nat.repr q, ",".intercalate (as.map actName)]
  | .wake => ["wake"]
  | .version => ["--version"]
  | .usage .stop => ["stop"]
  | .usage .auth => ["auth"]
  | .usage .resolve => ["resolve"]
  | .usage .away => ["away"]
  | .usage .grant => ["grant"]
  | .usage .judge => ["judge"]
  | .usage .route => ["route"]

/-- The commands whose rendering is read back as themselves: a run whose prompt is not a verb (it would be read as that verb), and a grant of at
least one act, none `ordinary` (the act list has no name for it). Every other command is canonical as it stands. -/
def Command.Canonical : Command → Prop
  | .run p => p ∉ verbs
  | .grant _ _ as => as ≠ [] ∧ ∀ a ∈ as, a ≠ .ordinary
  | _ => True




theorem splitCommas_intercalate (l : List String) (hl : ∀ s ∈ l, ',' ∉ s.toList) (hne : l ≠ []) :
    splitCommas (",".intercalate l) = l := by
  have := String.toList_split_intercalate (c := ',') hl
  simp only [splitCommas]
  have e : String.singleton ',' = "," := rfl
  rw [e] at this
  simpa [hne] using this

theorem mapM_actOfName_actName (as : List Act) (ho : ∀ a ∈ as, a ≠ .ordinary) :
    (as.map actName).mapM actOfName = some as := by
  induction as with
  | nil => rfl
  | cons a t ih =>
    have ha := actOfName_actName a (ho a (by simp))
    have := ih (fun b hb => ho b (by simp [hb]))
    simp [List.mapM_cons, ha, this]

theorem actsOfCsv_render (as : List Act) (hne : as ≠ []) (ho : ∀ a ∈ as, a ≠ .ordinary) :
    actsOfCsv (",".intercalate (as.map actName)) = some as := by
  unfold actsOfCsv
  rw [splitCommas_intercalate _ (by simpa using fun a _ => actName_no_comma a) (by simpa using hne)]
  exact mapM_actOfName_actName as ho

theorem empty_toNat : "".toNat? = none := by
  apply String.toNat?_eq_none
  cases h : "".isNat
  · rfl
  · exact absurd rfl (String.isNat_iff.mp h).1

/-- **The round trip.** Every canonical command is recovered from the arguments it renders to. -/
theorem parse_render (c : Command) (h : c.Canonical) : parse c.render = c := by
  cases c with
  | run p =>
    simp only [Command.Canonical, verbs] at h
    simp only [Command.render, parse, parseVerb]
    split <;> simp_all
  | recover p => rfl
  | models => rfl
  | limits => rfl
  | verifyJournal p => rfl
  | numbers p => rfl
  | outcome p => rfl
  | roundEnd p => rfl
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
  | resolve k ans => simp [Command.render, parse, parseVerb, Nat.toNat?_repr]
  | away b => cases b <;> rfl
  | wake => rfl
  | version => rfl
  | grant p q as =>
    obtain ⟨hne, ho⟩ := h
    simp [Command.render, parse, parseVerb, parseGrant, Nat.toNat?_repr, actsOfCsv_render as hne ho]
  | usage u => cases u <;> first | rfl | simp [Command.render, parse, parseVerb, parseGrant, empty_toNat]

theorem mapM_actOfName_privileged (l : List String) (as : List Act) (hm : l.mapM actOfName = some as) :
    (l = [] ↔ as = []) ∧ ∀ a ∈ as, a.needsAuthority = true := by
  induction l generalizing as with
  | nil => simp at hm; subst hm; simp
  | cons x t ih =>
    simp only [List.mapM_cons] at hm
    cases hx : actOfName x with
    | none => simp [hx] at hm
    | some b =>
      cases ht : t.mapM actOfName with
      | none => simp [hx, ht] at hm
      | some bs =>
        simp [hx, ht] at hm; subst hm
        refine ⟨by simp, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hb
        · exact actOfName_privileged x _ hx
        · exact (ih bs ht).2 a hb

theorem splitCommas_ne_nil (s : String) : splitCommas s ≠ [] := by
  intro h
  have := congrArg List.length h
  simp only [splitCommas, List.length_map] at this
  have e := congrArg List.length (String.toList_split_char (s := s) (c := ','))
  simp only [List.length_map] at e
  rw [this] at e
  have hl : (List.splitOn ',' s.toList) ≠ [] := by simp [List.splitOn]
  exact hl (List.length_eq_zero_iff.mp e.symm)

/-! ### A grant never reaches `mint` with an unparsed act -/

/-- A parsed grant: the line was `grant P R ACTS ...`, P and R are numerals and every comma-separated item of ACTS is the name of an act. -/
theorem parse_grant_sound (args : List String) (p q : Nat) (as : List Act) (h : parse args = .grant p q as) :
    ∃ rest, args = "grant" :: rest ∧ (rest.getD 0 "").toNat? = some p ∧ (rest.getD 1 "").toNat? = some q ∧
      (splitCommas (rest.getD 2 "")).mapM actOfName = some as := by
  cases args with
  | nil => simp [parse] at h
  | cons w r =>
    by_cases hw : w = "grant"
    · subst hw
      refine ⟨r, rfl, ?_⟩
      simp only [parse, parseVerb, parseGrant, actsOfCsv] at h
      split at h <;> simp_all
    · exfalso
      simp only [parse, parseVerb] at h
      split at h
      all_goals first | (simp_all; done) | skip
      all_goals (try split at h)
      all_goals (try simp [parseWatch, parseAuth, parseContinue, parseClose_not_grant] at h)
      all_goals (try (split at h <;> simp at h))
      all_goals (try exact hw rfl)

/-- A grant carries at least one act and none is `ordinary`: every act in it needs the principal's authority. -/
theorem grant_acts_privileged (args : List String) (p q : Nat) (as : List Act) (h : parse args = .grant p q as) :
    as ≠ [] ∧ ∀ a ∈ as, a.needsAuthority = true := by
  obtain ⟨rest, _, _, _, hm⟩ := parse_grant_sound args p q as h
  obtain ⟨hnil, hall⟩ := mapM_actOfName_privileged _ as hm
  refine ⟨fun h0 => (splitCommas_ne_nil _) (hnil.mpr h0), hall⟩

end LungSpec.Cli
