import LungSpec.Cli
import LungSpec.Codec
import LungSpec.Policy
import LungSpec.Off
import LungSpec.Outcome
import LungSpec.ReviewTool
import LungSpec.Questions
import LungSpec.JudgeRun
import LungSpec.RouteRun
/-! # What a command of `lung-agent` asks of the handler, and what it says (decision 0007, the plan-record design: `CoreMain.run` becomes one interpreter)

`CoreMain.run` took the parsed `Cli.Command` apart with a `match` of fourteen arms; each arm decided what to print and what to exit with (the
usage of a refused line, `retired X` or `no instance X`, the chain-and-signature verdict of a journal and its exit 3, the line `watch` shows
and where it cuts it, the profile of an `auth`, the words of a grant), and the compiler lifted the arms into functions of their own. Here the command's **plan** is data:
the one effect it asks for, as an `Option` field, and the words and exit code that are known before the effect runs. The words that depend on how the effect went
(`retired` or not, a stop refused, a journal signed or not, a login found or not) are the functions below, of that outcome. The handler is one interpreter over
the plan: it performs the effect that is set and prints the `Output` the spec worded.

* **A command asks for one effect, a refusal for none** (`plan_asks`, `plan_usage`): a line that was not understood prints its usage on stderr, exits 2 and asks for nothing.
* **The run and the recovery are the command's** (`plan_prompt_iff`, `plan_recover_iff`): the prompt and the journal the handler is given are the ones the grammar parsed.
* **The exit codes** are the spec's: `retire` and `stop` exit 0 exactly when they did the thing (`retireSay_exit`, `stopSay_exit`), an unsigned journal exits 3
  and a signed one 0 (`verifySay_exit`), `watch` shows one line for each record from the one asked (`watchSay_length`), `models` lists each kind of agent once
  (`modelKinds_complete`).

What is **not** proved: that the handler performs the plan as written (one `if let` per field); the world reads (the environment, the journal, the index); the
wording of the model and limits descriptions (`Route.describe`, `Limits.describe`), which are those modules' own. `impl/Lung/CliPlanCheck.lean` pins every line
byte for byte against what `CoreMain.run` printed before. -/
namespace LungSpec.CliPlan
open LungSpec LungSpec.Cli LungSpec.Outcome
open VbmWork (Outcome)   -- the vocabulary package's typed outcome (decision 0037)

/-- What a command prints, and the exit code it ends with. -/
structure Output where
  out  : List String := []
  err  : List String := []
  exit : Nat := 0
  deriving DecidableEq

/-- What `lung-agent --version` prints: the capabilities an operator or a unit's pre-step checks before it relies on them. `inbox-envelope/1`: the inbox is read by the stamp of an envelope
(`LungSpec.Provenance`, decision 0016 S2/S3), so a stop filed as an envelope is a cancel for this binary. A binary that does not know `--version` (it reads it as a prompt) is older than that. -/
def versionLine : String := "lung-agent inbox-envelope/1"

/-- What a command asks the handler to do: at most one of these effects, and the words that need no outcome. -/
structure Plan where
  said : Output := {}
  recover    : Option String := none
  prompt     : Option String := none
  promptFile : Option String := none
  models     : Option (List Policy.Kind) := none
  limits     : Option Unit := none
  verify     : Option String := none
  archiveBind : Option (String × String) := none
  reflect : Option (String × Cli.Reflection) := none
  numbers    : Option String := none
  outcome    : Option String := none
  roundEnd   : Option String := none
  chatEvents : Option (String × Nat) := none
  review     : Option String := none
  close      : Option (String × String) := none
  closeOf    : Option (String × String) := none
  cont       : Option (String × String) := none
  contFile   : Option (String × String) := none
  judge      : Option (String × String) := none
  route      : Option String := none
  ls         : Option Unit := none
  retire     : Option String := none
  stop       : Option (String × String) := none
  stopAll    : Option (Option String) := none
  watch      : Option (String × Nat) := none
  login      : Option String := none
  importPi   : Option (String × String) := none
  authStatus : Option String := none
  acp        : Option Unit := none

/-- How many effects the plan asks for. -/
def Plan.asks (p : Plan) : Nat :=
  p.recover.isSome.toNat + p.prompt.isSome.toNat + p.promptFile.isSome.toNat + p.models.isSome.toNat + p.limits.isSome.toNat + p.verify.isSome.toNat + p.numbers.isSome.toNat + p.outcome.isSome.toNat + p.roundEnd.isSome.toNat + p.chatEvents.isSome.toNat + p.review.isSome.toNat + p.judge.isSome.toNat + p.route.isSome.toNat + p.ls.isSome.toNat +
  p.retire.isSome.toNat + p.stop.isSome.toNat + p.stopAll.isSome.toNat + p.watch.isSome.toNat + p.login.isSome.toNat + p.importPi.isSome.toNat + p.authStatus.isSome.toNat +
  p.close.isSome.toNat + p.closeOf.isSome.toNat + p.cont.isSome.toNat + p.contFile.isSome.toNat +
  p.acp.isSome.toNat + p.archiveBind.isSome.toNat + p.reflect.isSome.toNat

/-! ### The words -/

def defaultBase : String := "https://openrouter.ai/api/v1"
def defaultProfile : String := "default"

/-- The kinds of agent `models` lists, in this order. -/
def modelKinds : List Policy.Kind := [.crew, .validator, .solo]

/-- Every kind but the two retired roles (decision 0049) is listed: `Policy.Kind` still has `chief` and `steward` (`kindOf` and the model variables are the survivors', not changed here). -/
theorem modelKinds_complete (k : Policy.Kind) (h1 : k ≠ .chief) (h2 : k ≠ .steward) : k ∈ modelKinds := by
  cases k <;> simp_all [modelKinds]

theorem modelKinds_nodup : modelKinds.Nodup := by decide

def modelLine (k : Policy.Kind) (described : String) : String := s!"{k.name}: {described}"

/-- `limits`: the model and where it is reached, then the limits it runs under. -/
def limitsSay (model : String) (copilot : Bool) (base described : String) : Output :=
  { out := [s!"model: {model} ({if copilot then "github-copilot" else base})", described] }

def usageSay (u : Usage) : Output := { err := [u.text], exit := u.exit }

/-- `verify-journal`: the records checked, and the signature (`none`: unsigned; `some (index, unsignedTail)`). An unsigned journal exits 3. -/
def verifySay (path : String) (records : Nat) : Option (Nat × Nat) → Output
  | none => { out := [s!"{path}: chain ok ({records} records), UNSIGNED"], exit := 3 }
  | some (i, tail) => { out := [s!"{path}: chain ok ({records} records), signature ok at record {i}{if tail > 0 then s!" ({tail} unsigned after)" else ""}"] }

theorem verifySay_exit (path : String) (n : Nat) (s : Option (Nat × Nat)) : (verifySay path n s).exit = if s.isNone then 3 else 0 := by
  cases s <;> rfl

/-! ### `outcome JOURNAL`: the run's typed end, one JSON line (`LungSpec.Outcome`) -/

/-- The one JSON line of a journal's typed outcome: the spec's own `Outcome.toJson`, whatever the tag, so only the record's `outcome` and `kind` fields are read by a caller, never a sentence. -/
def outcomeLine (o : Outcome) : String := o.toJson.compress

/-- The line of a journal with **no outcome record** (a wall-clock kill, a crash, a run whose route never answered): a defined state, `none`, not a guess. -/
def noOutcomeLine : String := "{\"outcome\":\"none\"}"

/-- `outcome`: the JSON line of the run's typed end (`some o`: the record the run wrote), or `none` when the journal holds no outcome record. -/
def outcomeSay : Option Outcome → Output
  | some o => { out := [outcomeLine o] }
  | none => { out := [noOutcomeLine] }

/-- `review JOURNAL`: a reviewer's typed result, one JSON line — the verdict the spec's reader computes (`LungSpec.ReviewTool.verdictOfJournal`) and the findings of
the report it read (`LungSpec.ReviewTool.verdictLine`); a journal that never made a valid report says `unreviewed` and reports nothing, never an approval. -/
def reviewSay (es : List Entry) : Output := { out := [LungSpec.ReviewTool.verdictLine es] }

/-- The line a review prints is read from the journal's records alone (`verdictLine_verdict`, `verdictLine_unreviewed`). -/
theorem reviewSay_some (es : List Entry) : (reviewSay es).out = [LungSpec.ReviewTool.verdictLine es] := rfl
theorem reviewSay_exit (es : List Entry) : (reviewSay es).exit = 0 := rfl

/-- `judge SET STATEFILE`: **the decision model's answers to one named set of typed questions about a state**, as ONE
JSON line — `{"set":…,"answers":{…}}`, one entry per question of the set and always all of them, built by the spec's
`LungSpec.JudgeRun.judgeLine` out of `JudgeWire.judgmentOf`. A set the table does not name is a **usage error** and prints
its usage (nothing is asked and no model is called); a call that fails speaks entirely through the line (`failed`, never an
exception), so the exit code is 0 and the caller reads the answers, as it reads `outcome` and `review`. -/
def judgeSay (setName : String) (js : List (String × LungSpec.Judge.Judgment)) : Output :=
  { out := [LungSpec.JudgeRun.judgeLine setName js] }

/-- **The judge's line is one line on stdout**, of the spec's own `judgeLine`, and exits 0 whatever the judgments say. -/
theorem judgeSay_line (setName : String) (js : List (String × LungSpec.Judge.Judgment)) :
    (judgeSay setName js).out = [LungSpec.JudgeRun.judgeLine setName js] ∧ (judgeSay setName js).exit = 0 :=
  ⟨rfl, rfl⟩

/-- `route ITEM-JSON-FILE`: **the router's decision about one item**, as ONE JSON line — the class, the level, the model
and the provider's reasoning parameter the host's registry serves for that pair, and where each of the two fields came
from (`LungSpec.RouteRun.line` out of `Route.decide` and `Route.plan`). A FAILED JUDGEMENT is not a failure of the
command: it is the host's configured default, tagged `default`, and the exit code is 0. What is not routed at all — an
item naming a field its ladder does not hold, or a profile that spells no registry — is a refusal (exit 2, one line on
stderr, no line on stdout). -/
def routeSay (d : LungSpec.Route.Decision) (r : LungSpec.Route.Route) : Output :=
  { out := [LungSpec.RouteRun.line d r] }

/-- **The router's line is one line on stdout**, of the spec's own `line`, and exits 0. -/
theorem routeSay_line (d : LungSpec.Route.Decision) (r : LungSpec.Route.Route) :
    (routeSay d r).out = [LungSpec.RouteRun.line d r] ∧ (routeSay d r).exit = 0 := ⟨rfl, rfl⟩

/-- `round-end JOURNAL`: the payload of the journal's LAST round end, one JSON line — the record's own bytes (`Outcome.toJson`,
read back by `Outcome.decode`), so a caller reads the same `outcome` and `kind` fields `outcome` prints — or `none` when the
journal holds no round end. It is what a harness reads an item's LAST ROUND from under the session switch (decision 0030;
`pool/claim`'s `sessions` key): `outcome` reads the run end, which under the switch only the harness writes (`close`). The
round end's payload is the one the round ended with (`LungSpec.SessionRound.endReportR`), so this line is that outcome's. -/
def roundSay (last : Option Outcome) : Output :=
  match last with
  | some o => { out := [outcomeLine o] }
  | none => { out := [noOutcomeLine] }

/-- **`round-end` prints the round's outcome, in the same shape `outcome` prints the run's**, and exits 0. -/
theorem roundSay_some (o : Outcome) :
    (roundSay (some o)).out = [o.toJson.compress] ∧ (roundSay (some o)).exit = 0 := ⟨rfl, rfl⟩

/-- **A journal with no round end says `none`**, the defined state `outcome` names for a journal with no run end. -/
theorem roundSay_none : (roundSay none).out = [noOutcomeLine] := rfl

/-- A journal that holds its run's outcome is read back as it was written: the line names the same four tags and the same kind (`Outcome.decodeRaw_tag`, `Outcome.decodeRaw_kind`). -/
theorem outcomeSay_some (o : Outcome) : (outcomeSay (some o)).out = [o.toJson.compress] := rfl

/-- A journal with no outcome record says `none`: no tag is invented for it. -/
theorem outcomeSay_none : (outcomeSay none).out = [noOutcomeLine] := rfl

theorem noOutcomeLine_tag : (noOutcomeLine) = "{\"outcome\":\"none\"}" := rfl

def retireSay (id : String) : Bool → Output
  | true => { out := [s!"retired {id}"] }
  | false => { err := [s!"no instance {id}"], exit := 1 }

theorem retireSay_exit (id : String) (ok : Bool) : (retireSay id ok).exit = if ok then 0 else 1 := by cases ok <;> rfl

/-- `stop`: the refusal the index gave (`some words`), or the request. -/
def stopSay (id : String) : Option String → Output
  | none => { out := [s!"stop requested for {id}"] }
  | some m => { err := [m], exit := 1 }

theorem stopSay_exit (id : String) (r : Option String) : (stopSay id r).exit = if r.isNone then 0 else 1 := by cases r <;> rfl

/-- `stop-all`: the members it asked to stop (`LungSpec.Off.stopAllSay`); exit 0 (a directory with none running is not a failure). -/
def stopAllSay (ids : List String) : Output := { out := [Off.stopAllSay ids] }

/-- `watch`: a line for each record from `from_` on, its index, a tab and its JSON cut at 200 characters. -/
def watchSay (from_ : Nat) (entries : List Entry) : Output :=
  { out := (entries.zipIdx.drop from_).map fun (e, i) => s!"{i}\t{(Entry.toJson e).compress.take 200}" }

theorem watchSay_length (from_ : Nat) (entries : List Entry) : (watchSay from_ entries).out.length = entries.length - from_ := by
  simp [watchSay]

def importPiSay (prof : String) : Output :=
  { err := [s!"imported the GitHub token from pi into profile '{prof}' (read-only on pi's store)"] }

/-- `auth status`: the login shown (`none`: there is none). -/
def authStatusSay (prof : String) : Option String → Output
  | none => { err := [s!"no copilot login for profile '{prof}'"], exit := 1 }
  | some l => { out := [s!"profile '{prof}': {l}"] }

/-! ### The plan -/

/-- What the handler read: the login profile (`LUNG_AUTH_PROFILE`) and the home directory (`HOME`). -/
structure Ctx where
  profile : Option String
  home : Option String
  piAuthOverride : Option String := none

def Ctx.prof (x : Ctx) : String := x.profile.getD defaultProfile

/-- The store of pi's login, read-only: `LUNG_PI_AUTH` when non-empty, else `$HOME/.pi/agent/auth.json`. -/
def Ctx.piAuth (x : Ctx) : String :=
  match x.piAuthOverride with
  | some p => if p.isEmpty then x.home.getD "." ++ "/.pi/agent/auth.json" else p
  | none => x.home.getD "." ++ "/.pi/agent/auth.json"

theorem Ctx.piAuth_override (prof home : Option String) (p : String) (hne : p.isEmpty = false) :
    Ctx.piAuth { profile := prof, home := home, piAuthOverride := some p } = p := by
  simp [Ctx.piAuth, hne]

example : Ctx.piAuth { profile := none, home := some "/home/u", piAuthOverride := some "/custom/auth.json" } = "/custom/auth.json" := rfl
example : Ctx.piAuth { profile := none, home := some "/home/u", piAuthOverride := none } = "/home/u/.pi/agent/auth.json" := rfl

/-- **The plan of a command.** -/
def plan (x : Ctx) : Command → Plan
  | .run p => { prompt := some p }
  | .runFile f => { promptFile := some f }
  | .recover p => { recover := some p }
  | .models => { models := some modelKinds }
  | .limits => { limits := some () }
  | .verifyJournal p => { verify := some p }
  | .archiveBind p h => { archiveBind := some (p,h) }
  | .reflect p n => { reflect := some (p,n) }
  | .numbers p => { numbers := some p }
  | .outcome p => { outcome := some p }
  | .roundEnd p => { roundEnd := some p }
  | .chatEvents p n => { chatEvents := some (p, n) }
  | .review p => { review := some p }
  | .close p j => { close := some (p, j) }
  | .closeOf p f => { closeOf := some (p, f) }
  | .cont p m => { cont := some (p, m) }
  | .contFile p f => { contFile := some (p, f) }
  | .judge s f => { judge := some (s, f) }
  | .routeCommand f => { route := some f }
  | .ls => { ls := some () }
  | .retire id => { retire := some id }
  | .stop id why => { stop := some (id, why) }
  | .stopAll d => { stopAll := some d }
  | .watch a n => { watch := some (a, n) }
  | .auth .login => { login := some x.prof }
  | .auth .importPi => { importPi := some (x.prof, x.piAuth), said := importPiSay x.prof }
  | .auth .status => { authStatus := some x.prof }
  | .acp _ => { acp := some () }
  | .version => { said := { out := [versionLine] } }
  | .usage u => { said := usageSay u }

/-- **A command asks for one effect.** -/
theorem plan_asks (x : Ctx) (c : Command) (h : ∀ u, c ≠ .usage u) (hv : c ≠ .version) : (plan x c).asks = 1 := by
  cases c <;> first | rfl | exact absurd rfl (h _) | exact absurd rfl hv | (rename_i v; cases v <;> rfl)

/-- **`--version` asks for nothing and prints its line**, on stdout, exit 0: it never starts an agent, reads a journal or calls a model. -/
theorem plan_version (x : Ctx) : (plan x .version).asks = 0 ∧ (plan x .version).said = { out := [versionLine] } := ⟨rfl, rfl⟩

/-- **A refused line is printed with its usage on stderr, exits 2, and asks for nothing.** -/
theorem plan_usage (x : Ctx) (u : Usage) : (plan x (.usage u)).asks = 0 ∧ (plan x (.usage u)).said = { err := [u.text], exit := 2 } := ⟨rfl, rfl⟩

theorem plan_prompt_iff (x : Ctx) (c : Command) (p : String) : (plan x c).prompt = some p ↔ c = .run p := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- `stop-all` is the command's own effect, and its directory is the one parsed (none: the handler's chief directory). -/
theorem plan_stopAll_iff (x : Ctx) (c : Command) (d : Option String) : (plan x c).stopAll = some d ↔ c = .stopAll d := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

theorem plan_recover_iff (x : Ctx) (c : Command) (p : String) : (plan x c).recover = some p ↔ c = .recover p := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- `close` is the command's own effect, and its journal and outcome JSON are the ones parsed. -/
theorem plan_close_iff (x : Ctx) (c : Command) (p j : String) : (plan x c).close = some (p, j) ↔ c = .close p j := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- `--continue` is the command's own effect, and its journal and message are the ones parsed. -/
theorem plan_cont_iff (x : Ctx) (c : Command) (p m : String) : (plan x c).cont = some (p, m) ↔ c = .cont p m := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- **`--message-file` is a command of its own**, and its journal and path are the ones parsed: a handler that reads the file
and calls the continuation hands over exactly the message the file holds, whole (`CoreMain.continueFile`: it reads the file
and passes the text on unchanged; an unreadable file is a refusal, exit 2). -/
theorem plan_contFile_iff (x : Ctx) (c : Command) (p f : String) : (plan x c).contFile = some (p, f) ↔ c = .contFile p f := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- **`close --outcome-file` is a command of its own**, and its journal and path are the ones parsed: a handler that reads the
file and closes hands over exactly the outcome JSON the file holds (`CoreMain.closeFile`; an unreadable file is a refusal,
exit 2, and nothing is written). -/
theorem plan_closeOf_iff (x : Ctx) (c : Command) (p f : String) : (plan x c).closeOf = some (p, f) ↔ c = .closeOf p f := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- **`round-end` is a command of its own**, and its journal is the one parsed: a handler that reads the journal and prints
the last round's outcome (`CoreMain.roundEndJournal`) words exactly what `roundSay` words. -/
theorem plan_roundEnd_iff (x : Ctx) (c : Command) (p : String) : (plan x c).roundEnd = some p ↔ c = .roundEnd p := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- **`chat-events` is a command of its own**, and its journal and the count seen are the ones parsed (`CoreMain.chatEventsJournal` reads the journal and words the events after that count). -/
theorem plan_chatEvents_iff (x : Ctx) (c : Command) (p : String) (n : Nat) : (plan x c).chatEvents = some (p, n) ↔ c = .chatEvents p n := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- `chat-events` parses back from what it renders (witness of `Cli.parse_render` for it): the journal alone is the whole list, `--after N` the events after the Nth. -/
example : Cli.parse (Cli.Command.chatEvents "j" 3).render = .chatEvents "j" 3 := Cli.parse_render _ trivial

example : Cli.parse ["chat-events", "j"] = .chatEvents "j" 0 := rfl

/-- `review` is the command's own effect, and its journal is the one parsed. -/
theorem plan_review_iff (x : Ctx) (c : Command) (p : String) : (plan x c).review = some p ↔ c = .review p := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- **The judge asks for one effect, and its two words are the ones parsed**: the handler is given the set name and the
state file exactly as they were typed. Whether that name selects a set is `Questions.set`'s answer and is decided in
`LungSpec.JudgeRun` — a name the table does not hold asks the model nothing (`Questions.set_none_of`, and the command's
usage line is the refusal). -/
theorem plan_judge (x : Ctx) (s f : String) :
    (plan x (.judge s f)).asks = 1 ∧ (plan x (.judge s f)).judge = some (s, f) ∧
      (plan x (.judge s f)).said = ({} : Plan).said :=
  ⟨rfl, rfl, rfl⟩

/-- **The judge is the command's own effect, and its two words are the ones parsed.** -/
theorem plan_judge_iff (x : Ctx) (c : Command) (s f : String) : (plan x c).judge = some (s, f) ↔ c = .judge s f := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- **`route` asks for one effect, and its item file is the one parsed**: the handler is given the path exactly as it was
typed. What the line means (a route, or a refusal for the operator) is `LungSpec.RouteRun.route`'s; a refused routing is
this command's exit 2, and `pool/claim` then keeps the host's configured route and records it as `default`
(`LungSpec.ClaimPlan.plan`, `RouteOf.configured`). -/
theorem plan_route (x : Ctx) (f : String) :
    (plan x (.routeCommand f)).asks = 1 ∧ (plan x (.routeCommand f)).route = some f ∧
      (plan x (.routeCommand f)).said = ({} : Plan).said :=
  ⟨rfl, rfl, rfl⟩

/-- **`route` is the command's own effect, and its file is the one parsed.** -/
theorem plan_route_iff (x : Ctx) (c : Command) (f : String) : (plan x c).route = some f ↔ c = .routeCommand f := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

/-- **`--acp` asks for one effect (`acp = some ()`) and prints nothing up front.** -/
theorem plan_acp (x : Ctx) (j : Option String := none) :
    (plan x (.acp j)).asks = 1 ∧ (plan x (.acp j)).acp = some () ∧
      (plan x (.acp j)).said = ({} : Plan).said :=
  ⟨rfl, rfl, rfl⟩

/-- **`--acp` is the command's own effect.** -/
theorem plan_acp_iff (x : Ctx) (c : Command) : (plan x c).acp = some () ↔ ∃ j, c = .acp j := by
  cases c <;> simp [plan] <;> (try rename_i v; cases v) <;> simp

example : Cli.parse (Cli.Command.acp none).render = .acp none := Cli.parse_render _ trivial

end LungSpec.CliPlan
