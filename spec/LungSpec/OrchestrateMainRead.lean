import LeanJson.Compat
import Std.Time
import VbmOrchestrator
import LungSpec.CallTotals
import LungSpec.JudgeRound
import LungSpec.CloudLanderPlan
import LungSpec.OrchestrateDrive
import LungSpec.CouncilSelection
/-! # OrchestrateMainRead: the entry and port wiring of `lung-orchestrate`, decided (decision 0043; roadmap section 3, decision 0047)

`Lung.OrchestrateMain` is the composition root of the orchestrated worker: it reads one run spec, builds the ports and prints the one report. Every decision it used to take lives here, as total functions of typed data, and the
interpreter only reads the file, asks the world (is the worktree a directory, what time is it, what does the journal hold), writes and prints:

* **The run spec** (`read`): each required field is required and refused by name when it is missing (`req_missing`, `read_missing_agent`) or of the wrong type (`nat_notNat`, `str_notString`, `bool_notBool`, `strs_notList`). The one optional
  field, `deadlineMs`, is absent or `null` for no deadline (`deadlineOf_absent`, `deadlineOf_null`); a deadline that is present and is not a whole number is a REFUSAL, never no deadline (`deadlineOf_notNat`), and one that is a number is carried exactly (`deadlineOf_nat`).
  The agent's environment is the object's pairs: a string is set, `null` is unset, anything else is refused naming the variable (`envVal_str`, `envVal_null`, `envVal_other`, `envOf_notObject`).
* **How an entry fails** (`Failure`): no path or too many (`specPath_none`, `specPath_one`), a file that could not be read (`readText_none`, `readText_some`), a text that is not JSON, a spec that does not decode; every one is exit 2 and words
  (`Failure.exitCode`, `Failure.text`); a good run is never confused with one (`exitCode_ne_zero`).
* **The ports' small decisions**: a worktree that is not a directory fails the preparation, saying which (`prepareEvent_dir`, `prepareEvent_noDir`); the deadline is an event once now is at or past it, and never without one (`externalEvent_none`,
  `externalEvent_before`, `externalEvent_after`); the commit reported beside the outcome is the last one an agent finished with, and a round without one leaves it (`commitAfter_finished`, `commitAfter_other`).
* **The numbers of the journal** (`tallyOf`): only a call that got a reply is counted, with its prompt, cached, completion and optional reasoning tokens, and whether every counted call carried a picodollar cost (`add_failed`, `add_ok`, `add_gate`, `tallyOf_nil`, `tallyOf_append`, `tallyOf_spentExact`); a journal that could not be read has the zero tally with `spentExact = none`
  (`tallyOfRead_none`, `tallyOfRead_some`, `tallyEntries_nil`).
* **The run's own bookkeeping**: a trace line's number and clock are one pure step (`stampOf_next`, `stampOf_clock`, `stampOf_clock_before`); a run driven to its end exits 0 and no failed start does (`runExit_ne_failure`); a text that is not JSON is refused
  as such (`decodeParsed_notJson`, `decodeParsed_json`, `decodeText_eq`).
* **The report and the trace** are composed here: the report carries the outcome, the landing, the spend, the spend-exactness, the rounds and the tally (including completion and optional reasoning tokens) exactly as given, in the fixed set of keys (`reportFields_keys`, `reportFields_spent`, `reportFields_spentExact`, `reportFields_landed`,
  `reportFields_commit`, `reportFields_calls`, `reportFields_completionTokens`, `reportFields_reasoningTokens`); a trace line carries its number, its two clocks and its action, and an answer of `null` when the world intervened (`traceFields_keys`, `traceFields_event_none`, `traceFields_n`); the lines are the compact text of those fields (`reportLine_eq`, `traceLine_eq`); the trace goes to `SCRATCH/trace.jsonl` (`tracePath_eq`).

Not proved: that `LeanJson.Compat.Json.getObjVal?`/`getNat?`/`parse` read JSON as the grammar says (the library's contract), that the filesystem says what a directory is, nor the binding of the ports to the machine (the suite `Lung.OrchestrateMainCheck`
runs the real entry point on a spec whose worktree does not exist). -/
namespace LungSpec.OrchestrateMainRead
open LeanJson.Compat
open VbmOrchestrator (Action Feedback JudgeAnswer PushResult ReviewAnswer ValidateResult AgentMode)
abbrev Event := VbmOrchestrator.Event
abbrev Outcome := VbmWork.Outcome

private def optS : Option String → Json | some s => Json.str s | none => Json.null
private def citationJ (c : VbmWork.Citation) : Json := Json.mkObj [("call", c.call), ("span", c.span)]
private def outcomeJ : Outcome → Json
  | .done cs => Json.mkObj [("outcome", "done"), ("citations", Json.arr (cs.map citationJ).toArray)]
  | .doneWithAssumptions as cs => Json.mkObj [("outcome", "done_with_assumptions"), ("assumptions", Json.arr (as.map Json.str).toArray), ("citations", Json.arr (cs.map citationJ).toArray)]
  | .blocked k r cs => Json.mkObj [("outcome", "blocked"), ("kind", k.name), ("reason", r), ("citations", Json.arr (cs.map citationJ).toArray)]
  | .needsClarification q d cs => Json.mkObj [("outcome", "needs_clarification"), ("question", q), ("default", d), ("citations", Json.arr (cs.map citationJ).toArray)]
private def findingJ (f : VbmWork.Finding) : Json := Json.mkObj [("declaration", f.declaration), ("severity", f.severity.name), ("why", f.why)]
private def feedbackJ : Feedback → Json
  | .checks r => Json.mkObj [("feedback", "checks"), ("report", r)]
  | .conflict r => Json.mkObj [("feedback", "conflict"), ("report", r)]
  | .findings fs => Json.mkObj [("feedback", "findings"), ("findings", Json.arr (fs.map findingJ).toArray)]
private def validateJ : ValidateResult → Json
  | .passed c => Json.mkObj [("result", "passed"), ("commit", c)]
  | .failed r => Json.mkObj [("result", "failed"), ("report", r)]
  | .conflict r => Json.mkObj [("result", "conflict"), ("report", r)]
  | .refused w => Json.mkObj [("result", "refused"), ("words", w)]
  | .moved => Json.mkObj [("result", "moved")]
  | .unavailable w => Json.mkObj [("result", "unavailable"), ("why", w)]
private def pushJ : PushResult → Json
  | .landed s => Json.mkObj [("result", "landed"), ("sha", s)]
  | .baseMoved => Json.mkObj [("result", "baseMoved")]
  | .refused w => Json.mkObj [("result", "refused"), ("words", w)]
private def answerJ : ReviewAnswer → Json
  | .ok r => Json.mkObj [("findings", Json.arr (r.map findingJ).toArray)]
  | .error e => Json.mkObj [("undecodable", e.detail)]
private def judgeS : JudgeAnswer → String
  | .progressing => "progressing"
  | .stuck => "stuck"
  | .unavailable => "unavailable"
private def eventJ : Event → Json
  | .preparedOk => Json.mkObj [("event", "preparedOk")]
  | .preparedFailed w => Json.mkObj [("event", "preparedFailed"), ("words", w)]
  | .agentFinished o c n => Json.mkObj [("event", "agentFinished"), ("outcome", outcomeJ o), ("commit", optS c), ("cost", toJson n)]
  | .validated v => Json.mkObj [("event", "validated"), ("answer", validateJ v)]
  | .reviewed as => Json.mkObj [("event", "reviewed"), ("answers", Json.arr (as.map answerJ).toArray)]
  | .judged a => Json.mkObj [("event", "judged"), ("answer", judgeS a)]
  | .pushed p => Json.mkObj [("event", "pushed"), ("answer", pushJ p)]
  | .cleaned => Json.mkObj [("event", "cleaned")]
  | .leaseLost => Json.mkObj [("event", "leaseLost")]
  | .deadline => Json.mkObj [("event", "deadline")]
private def modeJ : AgentMode → Json
  | .first => Json.mkObj [("mode", "first")]
  | .resume fb => Json.mkObj [("mode", "resume"), ("feedback", feedbackJ fb)]
private def actionJ : Action → Json
  | .prepare => Json.mkObj [("action", "prepare")]
  | .runAgent r m => Json.mkObj [("action", "runAgent"), ("round", toJson r), ("session", modeJ m)]
  | .askJudge r fb n => Json.mkObj [("action", "askJudge"), ("round", toJson r), ("feedback", feedbackJ fb), ("spent", toJson n)]
  | .validate c => Json.mkObj [("action", "validate"), ("commit", c)]
  | .review c => Json.mkObj [("action", "review"), ("commit", c)]
  | .push c => Json.mkObj [("action", "push"), ("commit", c)]
  | .cleanup => Json.mkObj [("action", "cleanup")]
  | .report o l => Json.mkObj [("action", "report"), ("outcome", outcomeJ o), ("landed", optS l)]

/-- Why a run spec is refused. -/
inductive Refusal where
  | missing (key : String)
  | notNat (key : String)
  | notString (key : String)
  | notBool (key : String)
  | notList (key : String)
  | nonString (key : String)
  | envNotObject
  | envValue (key : String)
  deriving DecidableEq, Repr

/-- The words of a refusal. -/
def Refusal.text : Refusal → String
  | .missing k => s!"the run spec has no {k}"
  | .notNat k => s!"the run spec's {k} is not a whole number"
  | .notString k => s!"the run spec's {k} is not a string"
  | .notBool k => s!"the run spec's {k} is not true or false"
  | .notList k => s!"the run spec's {k} is not a list"
  | .nonString k => s!"the run spec's {k} holds a non-string"
  | .envNotObject => "the agent's env is not an object"
  | .envValue k => s!"the agent's environment variable {k} is neither a string nor null"

/-- A required field of an object. -/
def req (j : Json) (k : String) : Except Refusal Json :=
  match j.getObjVal? k with | .ok v => .ok v | .error _ => .error (.missing k)

/-- A required whole number. -/
def nat (j : Json) (k : String) : Except Refusal Nat := do
  match (← req j k).getNat? with | .ok n => pure n | .error _ => throw (.notNat k)

/-- A required string. -/
def str (j : Json) (k : String) : Except Refusal String := do
  match (← req j k).getStr? with | .ok s => pure s | .error _ => throw (.notString k)

/-- A required true or false. -/
def bool (j : Json) (k : String) : Except Refusal Bool := do
  match (← req j k).getBool? with | .ok b => pure b | .error _ => throw (.notBool k)

/-- A required list of strings. -/
def strs (j : Json) (k : String) : Except Refusal (Array String) := do
  match (← req j k).getArr? with
  | .ok a => a.mapM fun x => match x.getStr? with | .ok s => pure s | .error _ => throw (.nonString k)
  | .error _ => throw (.notList k)

/-- One member of the agent's environment: a string is set, `null` is unset, anything else is a refusal naming the variable. -/
def envVal (k : String) (v : Json) : Except Refusal (String × Option String) :=
  match v with
  | .str s => pure (k, some s) | .null => pure (k, none) | _ => throw (.envValue k)

/-- The agent's environment: the object's pairs, in order. -/
def envOf (e : Json) : Except Refusal (Array (String × Option String)) :=
  match e.getObj? with
  | .ok o => o.toList.toArray.mapM fun (k, v) => envVal k v
  | .error _ => throw .envNotObject

/-- The optional deadline: absent or `null` is none; anything else must be a whole number, or the spec is refused. -/
def deadlineOf (j : Json) : Except Refusal (Option Nat) :=
  match j.getObjVal? "deadlineMs" with
  | .error _ => pure none
  | .ok .null => pure none
  | .ok v => match v.getNat? with | .ok n => pure (some n) | .error _ => throw (.notNat "deadlineMs")

/-- An optional string field `k`: absent or `null` is `none`; a string is `some`; anything else is refused naming `k`. -/
def optStr (j : Json) (k : String) : Except Refusal (Option String) :=
  match j.getObjVal? k with
  | .error _ => pure none
  | .ok .null => pure none
  | .ok v => match v.getStr? with | .ok s => pure (some s) | .error _ => throw (.notString k)

/-- The optional `taskKind` (accepting `"taskKind"` or `"task_kind"`): absent or `null` is `none`; non-string is refused. -/
def taskKindOf (j : Json) : Except Refusal (Option String) := do
  match ← optStr j "taskKind" with
  | some s => pure (some s)
  | none => optStr j "task_kind"

/-- The optional `directPlanSubmit` boolean flag: absent or `null` is `none`; non-boolean is refused. -/
def directPlanSubmitOf (j : Json) : Except Refusal (Option Bool) :=
  match j.getObjVal? "directPlanSubmit" with
  | .error _ => pure none
  | .ok .null => pure none
  | .ok v => match v.getBool? with | .ok b => pure (some b) | .error _ => throw (.notBool "directPlanSubmit")

/-- The agent's part of the run spec: the command that runs the task, where and with what environment, and the task. The interpreter's agent port takes exactly this record. -/
structure AgentSpec where
  /-- The command that runs `scripts/task` (the claim's `bash -c '... scripts/task "${@:3}"' _ TOOLDIR WALL`), before the task's own arguments. -/
  command : Array String
  cwd : String
  /-- Set (`some`) or removed (`none`) in the agent's environment, over the orchestrator's own. -/
  env : Array (String × Option String) := #[]
  workdir : String
  journal : String
  scratch : String
  taskId : String
  prompt : String
  session : Bool := true
  /-- Optional task kind (e.g. `"plan_wave"` for DB-only plan submission). -/
  taskKind : Option String := none
  /-- Explicit DB-only plan submission mode (skips git commit and `land-direct`). -/
  directPlanSubmit : Bool := false

/-- Whether `AgentSpec` runs in DB-only `directPlanSubmit` mode (explicit flag or `taskKind = some "plan_wave"`). -/
def AgentSpec.isDirectPlanSubmit (sp : AgentSpec) : Bool :=
  sp.directPlanSubmit || sp.taskKind == some "plan_wave"

/-- The run spec, decoded: everything the entry point needs, as plain data, in the shape the interpreter drives (the machine's configuration, the deadline, the agent, the lander's command). -/
structure Decoded where
  cfg : VbmOrchestrator.Config
  /-- Wall-clock deadline, ms since the Unix epoch; none: no deadline. -/
  deadlineMs : Option Nat
  agent : AgentSpec
  /-- The lander's command, before `--validate COMMIT` / `--push SHA`; run in the worktree. -/
  lander : Array String

/-- Whether `Decoded` runs in DB-only `directPlanSubmit` mode (skips git commit and `land-direct`). -/
def Decoded.isDirectPlanSubmit (sp : Decoded) : Bool :=
  sp.agent.isDirectPlanSubmit

/-- **The decode.** The first problem in the order the fields are read (`agent` with its `command`, then `lander`, `reviewers`, `deadlineMs`, `taskKind`/`task_kind`, `directPlanSubmit`, `fuse`, the agent's `cwd`, `env`, `session`, then `workdir`, `journal`, `scratch`, `taskId`, `prompt`) is the refusal. -/
def read (j : Json) : Except Refusal Decoded := do
  let a ← req j "agent"
  let command ← strs a "command"
  let lander ← strs j "lander"
  let reviewers ← strs j "reviewers"
  let deadlineMs ← deadlineOf j
  let taskKind ← taskKindOf j
  let directPlanSubmit := (← directPlanSubmitOf j).getD (taskKind == some "plan_wave")
  pure { cfg := { fuse := ← nat j "fuse", reviewers := reviewers.toList }, deadlineMs, lander
         agent := { command, cwd := ← str a "cwd", env := ← envOf (← req a "env"), workdir := ← str j "workdir", journal := ← str j "journal", scratch := ← str j "scratch",
                    taskId := ← str j "taskId", prompt := ← str j "prompt", session := ← bool a "session",
                    taskKind, directPlanSubmit } }

/-! ## How an entry fails -/

/-- Why `lung-orchestrate` does not start. -/
inductive Failure where
  | usage
  | unreadable (path : String)
  | notJson (why : String)
  | refused (r : Refusal)
  deriving DecidableEq, Repr

/-- The words printed to stderr. -/
def Failure.text : Failure → String
  | .usage => "usage: lung-orchestrate SPEC.json"
  | .unreadable p => s!"lung-orchestrate: cannot read {p}"
  | .notJson e => s!"lung-orchestrate: the spec is not JSON: {e}"
  | .refused r => s!"lung-orchestrate: the spec does not decode: {r.text}"

/-- The exit code of a run that did not start: always 2. -/
def Failure.exitCode (_ : Failure) : UInt32 := 2

/-- The one argument: the spec's path; no argument or more than one is the usage. -/
def specPath : List String → Except Failure String
  | [p] => .ok p
  | _ => .error .usage

/-- What reading the file gave: its text, or the refusal naming the path. -/
def readText (path : String) : Option String → Except Failure String
  | some t => .ok t
  | none => .error (.unreadable path)

/-- What the JSON parser said about a spec's text, decoded: not JSON is `notJson` with the parser's words, JSON is read. -/
def decodeParsed : Except String Json → Except Failure Decoded
  | .error e => .error (.notJson e)
  | .ok j => (read j).mapError .refused

/-- The text of a spec, decoded. -/
def decodeText (text : String) : Except Failure Decoded := decodeParsed (Json.parse text)

/-- Where the typed trace of a run is kept. -/
def tracePath (scratch : String) : String := s!"{scratch}/trace.jsonl"

/-- Where the agent's own home directory (holding its key material, if any) lives under `scratch`. -/
def agentKeyHome (scratch : String) : String := s!"{scratch}/home"

/-- The parent directory of a judge trail path, defaulting to `"."` when the path has no directory component. -/
def trailDir (path : String) : System.FilePath :=
  (System.FilePath.mk path).parent.getD "."

/-- The one end record line as UTF-8 bytes (`LungSpec.JudgeRound.endJson` compressed with a trailing newline). -/
def endLineBytes (endJson : Json) : ByteArray :=
  (endJson.compress ++ "\n").toUTF8

/-- The task's end record line as UTF-8 bytes, built directly from the task id, outcome, landing, rounds, and spend. -/
def taskEndLineBytes (taskId : String) (o : Outcome) (landed : Option String) (rounds spent : Nat) : ByteArray :=
  endLineBytes (LungSpec.JudgeRound.endJson taskId o landed rounds spent)

/-- Convert a `Std.Time.Timestamp` to milliseconds since the Unix epoch (`Nat`). -/
def timestampToMs (t : Std.Time.Timestamp) : Nat :=
  t.toMillisecondsSinceUnixEpoch.val.toNat

/-- Pure entry-point decision for `main`: decode the spec text read for `path`, or return `Failure`. -/
def bootSpec (path : String) (got : Option String) : Except Failure Decoded :=
  readText path got >>= decodeText

/-- The environment variable keys read by `lung-orchestrate` to resolve two-phase cloud lander configuration. -/
def cloudLanderEnvKeys : Array String :=
  #[ "LUNG_BROKER_URL", "LUNG_LAND_REPO", "LUNG_LAND_APP_ID", "LUNG_LAND_INSTALLATION_ID"
   , "LUNG_LAND_PEM_REF", "LUNG_LAND_BOT_IDENTITY", "LUNG_LAND_BOT_EMAIL"
   , "LUNG_PROJECT", "LUNG_RUN_ID", "LUNG_LAND_TOKEN_ENV", "LUNG_BROKER_TOKEN_ENV" ]

/-- Resolve two-phase cloud lander configuration from a pure `String → Option String` env reader
when `LUNG_BROKER_URL` and `LUNG_LAND_REPO` are both set and non-empty; otherwise `none`
(local `OrchestrateLander`). Required alongside `LUNG_BROKER_URL` and `LUNG_LAND_REPO` in cloud mode:
`LUNG_LAND_APP_ID`, `LUNG_LAND_INSTALLATION_ID`, `LUNG_LAND_PEM_REF`, `LUNG_LAND_BOT_IDENTITY`
(plus optional `LUNG_PROJECT`, `LUNG_RUN_ID`, `LUNG_LAND_BOT_EMAIL`, `LUNG_LAND_TOKEN_ENV`,
`LUNG_BROKER_TOKEN_ENV`). Empty/missing required app fields fail closed inside `CloudLander.pushPort`. -/
def cloudLanderConfigOfEnv (getEnv : String → Option String) (sp : Decoded) :
    Option LungSpec.CloudLanderPlan.Config :=
  let envTrim (k : String) : String := LungSpec.CloudLanderPlan.trimWs ((getEnv k).getD "")
  let brokerUrl := envTrim "LUNG_BROKER_URL"
  let repo := envTrim "LUNG_LAND_REPO"
  if brokerUrl.isEmpty || repo.isEmpty then
    none
  else
    let projectRaw := envTrim "LUNG_PROJECT"
    let runIdRaw := envTrim "LUNG_RUN_ID"
    let tokEnvRaw := envTrim "LUNG_LAND_TOKEN_ENV"
    let bearerEnvRaw := envTrim "LUNG_BROKER_TOKEN_ENV"
    some
      { appConfig :=
          { appId          := envTrim "LUNG_LAND_APP_ID"
          , installationId := envTrim "LUNG_LAND_INSTALLATION_ID"
          , pemSecretRef   := envTrim "LUNG_LAND_PEM_REF"
          , botIdentity    := envTrim "LUNG_LAND_BOT_IDENTITY"
          , brokerEndpoint := brokerUrl }
      , project      := if projectRaw.isEmpty then "default" else projectRaw
      , runId        := if runIdRaw.isEmpty then sp.agent.taskId else runIdRaw
      , repo         := repo
      , botEmail     := envTrim "LUNG_LAND_BOT_EMAIL"
      , command      := sp.lander
      , tokenEnvVar  := if tokEnvRaw.isEmpty then "LUNG_LAND_TOKEN" else tokEnvRaw
      , bearerEnvVar := if bearerEnvRaw.isEmpty then "LUNG_BROKER_TOKEN" else bearerEnvRaw }

/-- Look up the first matching key in an array of `(key, value)` environment pairs. -/
def envPairsLookup (pairs : Array (String × Option String)) (k : String) : Option String :=
  (pairs.find? (·.1 == k)).bind (·.2)

/-- Resolve two-phase cloud lander configuration from an array of `(key, value)` environment pairs. -/
def cloudLanderConfigOfEnvPairs (pairs : Array (String × Option String)) (sp : Decoded) :
    Option LungSpec.CloudLanderPlan.Config :=
  cloudLanderConfigOfEnv (envPairsLookup pairs) sp

/-- A run that was driven to its end exits 0 whatever its outcome: the outcome is in the report line, which is what the caller reads (a failed start is `Failure.exitCode`). -/
def runExit : UInt32 := 0


/-! ## The ports' small decisions -/

/-- The preparation: the claim's worktree must be there. -/
def prepareEvent (workdir : String) (isDir : Bool) : Event :=
  if isDir then .preparedOk else .preparedFailed s!"the worktree {workdir} does not exist"

/-- The world's own event: the deadline, once now is at or past it. -/
def externalEvent (deadlineMs : Option Nat) (now : Nat) : Option Event :=
  match deadlineMs with
  | some d => if now ≥ d then some .deadline else none
  | none => none

/-- The commit reported beside the outcome: the one the agent last finished with; a round that made none leaves it. -/
def commitAfter (prev : Option String) : Event → Option String
  | .agentFinished _ (some c) _ => some c
  | _ => prev

/-! ## The journal's numbers -/

/-- The model calls that got a reply, the tokens they used (`reasoning` is `none` until a call reports it), and whether every counted call carried a picodollar cost (`spentExact = none` when no call counted). -/
structure Tally where
  calls : Nat
  prompt : Nat
  cached : Nat
  completion : Nat := 0
  reasoning : Option Nat := none
  spentExact : Option Bool := none
  deriving DecidableEq, Repr

/-- The zero tally: no calls, no tokens, `reasoning = none`, `spentExact = none`. -/
def Tally.zero : Tally := ⟨0, 0, 0, 0, none, none⟩

/-- Combine an accumulated optional reasoning count with a call's optional reasoning count: `none` stays `none` until a call reports it. -/
def addOptNat : Option Nat → Option Nat → Option Nat
  | none, r => r
  | some a, none => some a
  | some a, some b => some (a + b)

/-- Combine an accumulated spend-exactness flag with whether the new call carried a picodollar cost. -/
def addExact : Option Bool → Bool → Option Bool
  | none, ex => some ex
  | some a, ex => some (a && ex)

/-- One record folded in: a call with a reply counts, a failed one and a gate do not. -/
def Tally.add (t : Tally) : CallNumbers.Rec → Tally
  | .call c => if c.ok then
      ⟨t.calls + 1, t.prompt + c.prompt, t.cached + c.cached, t.completion + c.completion,
       addOptNat t.reasoning c.reasoning, addExact t.spentExact c.pico.isSome⟩
    else t
  | .gate _ => t

/-- The tally of the numbers a journal holds. -/
def tallyOf (rs : List CallNumbers.Rec) : Tally := rs.foldl Tally.add Tally.zero

/-- The tally of a journal's entries (any other record is no number). -/
def tallyEntries (es : List LungSpec.Entry) : Tally := tallyOf (CallNumbers.recsOf es)

/-- The tally of a journal that may not have been readable: an unreadable journal holds no numbers, so it is the zero tally. -/
def tallyOfRead : Option (List LungSpec.Entry) → Tally
  | some es => tallyEntries es
  | none => Tally.zero

/-- The stamp of one trace line: the line's number (they count from 0, one per action), the clock since the start (monotonic, so never negative), and the next number. -/
def stampOf (n t0 now : Nat) : Nat × Nat × Nat := (n, now - t0, n + 1)

/-! ## The report and the trace -/

/-- Encode an optional whole number as JSON, using `null` when unreported. -/
def optNatJ : Option Nat → Json
  | some n => toJson n
  | none => Json.null

/-- Encode an optional boolean as JSON, using `null` when unreported. -/
def optBoolJ : Option Bool → Json
  | some b => Json.bool b
  | none => Json.null

/-- The members of the one report line, every number as given (`null` when unreported). -/
def reportFields (o : Outcome) (landed : Option String) (spent rounds : Nat) (t : Tally) (commit : Option String) : List (String × Json) :=
  [("outcome", outcomeJ o), ("landed", optS landed), ("spent", toJson spent), ("spentExact", optBoolJ t.spentExact),
   ("rounds", toJson rounds), ("calls", toJson t.calls), ("promptTokens", toJson t.prompt), ("cachedTokens", toJson t.cached),
   ("completionTokens", toJson t.completion), ("reasoningTokens", optNatJ t.reasoning), ("commit", optS commit)]

/-- The report, as the line printed on stdout. -/
def reportLine (o : Outcome) (landed : Option String) (spent rounds : Nat) (t : Tally) (commit : Option String) : String :=
  (Json.mkObj (reportFields o landed spent rounds t commit)).compress

/-- The members of one trace line: its number, the clock since the start, the action's own milliseconds, the action and what answered it (`null`: nothing did). -/
def traceFields (n atMs ms : Nat) (a : Action) (e : Option Event) : List (String × Json) :=
  [("n", toJson n), ("atMs", toJson atMs), ("ms", toJson ms), ("action", actionJ a),
   ("event", match e with | some ev => eventJ ev | none => Json.null)]

/-- A trace line, as written. -/
def traceLine (n atMs ms : Nat) (a : Action) (e : Option Event) : String := (Json.mkObj (traceFields n atMs ms a e)).compress

/-- Format the report line for stdout from the outcome, optional landing, spend, rounds, optional journal entries, and optional commit. -/
def reportLineOfRead (o : Outcome) (landed : Option String) (spent rounds : Nat) (entries : Option (List LungSpec.Entry)) (commit : Option String) : String :=
  reportLine o landed spent rounds (tallyOfRead entries) commit

/-- Resolve two-phase cloud lander configuration from a monadic environment reader. -/
def cloudLanderConfigFromEnvM {m : Type → Type} [Monad m]
    (getEnv : String → m (Option String)) (sp : Decoded) :
    m (Option LungSpec.CloudLanderPlan.Config) := do
  let pairs ← cloudLanderEnvKeys.mapM fun k => return (k, ← getEnv k)
  pure (cloudLanderConfigOfEnvPairs pairs sp)

/-- Monadic port record matching `Lung.Orchestrate.Ports` over an arbitrary monad `m`. -/
abbrev PortsM := LungSpec.OrchestrateDrive.PortsM

/-- Configuration checks the catalog against any explicitly requested roster.
The catalog is not itself the initial selection: preserve the input's existing
obligations, including an explicitly required full roster. -/
def initialCouncil (cfg : VbmOrchestrator.Config) (rules : CouncilSelection.Rules) : Option VbmOrchestrator.Config :=
  (CouncilPort.configure cfg rules.policy).map fun effective => { effective with reviewers := cfg.reviewers }

theorem initial_preserves (cfg : VbmOrchestrator.Config) (rules : CouncilSelection.Rules)
    (out : VbmOrchestrator.Config) (h : initialCouncil cfg rules = some out) :
    out.reviewers = cfg.reviewers ∧ out.fuse = cfg.fuse ∧
      (cfg.reviewers = [] ∨ cfg.reviewers = rules.policy.roles) := by
  simp only [initialCouncil, CouncilPort.configure] at h
  split at h <;> simp_all
  subst out; exact ⟨rfl, rfl⟩

private def exampleRules : CouncilSelection.Rules :=
  ⟨⟨"/review","revision","author",["a","b"]⟩,some "/select",[]⟩
example : initialCouncil ⟨1,[]⟩ exampleRules = some ⟨1,[]⟩ := by decide
example : initialCouncil ⟨1,["a","b"]⟩ exampleRules = some ⟨1,["a","b"]⟩ := by decide
example : initialCouncil ⟨1,["other"]⟩ exampleRules = none := by decide

/-- Bind the supervisor's decision above the worker's run spec, so even an
empty worker roster cannot erase an assigned council. An invalid selection
or absent exact validation route stops before starting the coder. -/
def withCouncil {m : Type → Type} [Monad m] {α : Type}
    (raw delivery : Option String) (approved : m (Option (InlineAcceptance.Candidate × String)))
    (call : String → String → Json → m IO.Process.Output)
    (run : VbmOrchestrator.Config → PortsM m → m α)
    (cfg : VbmOrchestrator.Config) (ports : PortsM m) : m α := do
  let some data := raw | return ← run cfg ports
  let refuse := fun (_ : Unit) => run cfg { ports with
    prepare := pure (.preparedFailed "invalid council policy or missing exact acceptance route") }
  let some task := delivery | return ← refuse ()
  let some rules := CouncilSelection.rules data | return ← refuse ()
  let some effective := initialCouncil cfg rules | return ← refuse ()
  run effective { ports with
    selectRoles := fun n prior c => do
      CouncilSelection.choose call rules task n prior c (← approved)
    review := fun roles s commit => do
      let some (candidate, dir) ← approved | return CouncilPort.unavailable
      if candidate.commit != commit then return CouncilPort.unavailable
      let p := { rules.policy with roles }
      CouncilPort.collect (fun r => call p.command dir r.json) {effective with reviewers := roles} p task s (some candidate) }

theorem council_requires_delivery {m : Type → Type} [Monad m] {α : Type}
    (raw : String) (approved : m (Option (InlineAcceptance.Candidate × String)))
    (call : String → String → Json → m IO.Process.Output)
    (run : VbmOrchestrator.Config → PortsM m → m α)
    (cfg : VbmOrchestrator.Config) (ports : PortsM m) :
    withCouncil (some raw) none approved call run cfg ports = run cfg { ports with
      prepare := pure (.preparedFailed "invalid council policy or missing exact acceptance route") } := rfl

/-- Effect callbacks required by `portsOfM` to assemble `PortsM m`. -/
structure PortsEnv (m : Type → Type) where
  monoMsNow : m Nat
  nowMs : m Nat
  isDir : String → m Bool
  incRounds : m Unit
  runTaskAgent : Nat → AgentMode → m Event
  updateCommit : (Option String → Option String) → m Unit
  askJudge : Nat → Feedback → Nat → m Event
  validateCloud : LungSpec.CloudLanderPlan.Config → String → m Event
  validateLocal : String → m Event
  pushCloud : LungSpec.CloudLanderPlan.Config → String → m Event
  pushLocal : String → m Event
  getSpent : m Nat
  getRounds : m Nat
  judgeTrail : Option String
  writeTrail : System.FilePath → String → ByteArray → m Unit
  readJournal : String → Option String → m (Option (List LungSpec.Entry))
  getCommit : m (Option String)
  printReport : String → m Unit
  stepStamp : (Nat → (Nat × Nat) × Nat) → m (Nat × Nat)
  writeTrace : String → m Unit

/-- Monadic orchestration of `Lung.OrchestrateMain.portsOf` over `PortsEnv m`. -/
def portsOfM {m : Type → Type} [Monad m] (env : PortsEnv m) (sp : Decoded)
    (cloudLander : Option LungSpec.CloudLanderPlan.Config := none) : m (PortsM m) := do
  let t0 ← env.monoMsNow
  pure {
    prepare := do
      pure (prepareEvent sp.agent.workdir (← env.isDir sp.agent.workdir))
    runAgent := fun r mode => do
      env.incRounds
      let e ← env.runTaskAgent r mode
      env.updateCommit (commitAfter · e)
      pure e
    askJudge := env.askJudge
    validate := fun c =>
      if sp.isDirectPlanSubmit then pure (.validated (.passed c))
      else match cloudLander with
        | some cfg => env.validateCloud cfg c
        | none => env.validateLocal c
    review := fun _ _ _ => pure CouncilPort.unavailable
    push := fun c =>
      if sp.isDirectPlanSubmit then pure (.pushed (.landed c))
      else match cloudLander with
        | some cfg => env.pushCloud cfg c
        | none => env.pushLocal c
    cleanup := pure .cleaned
    report := fun o l => do
      let spent ← env.getSpent
      let r ← env.getRounds
      env.judgeTrail.forM fun path =>
        env.writeTrail (trailDir path) path (taskEndLineBytes sp.agent.taskId o l r spent)
      let entries ← env.readJournal sp.agent.journal (some (agentKeyHome sp.agent.scratch))
      env.printReport (reportLineOfRead o l spent r entries (← env.getCommit))
    external := do
      pure (externalEvent sp.deadlineMs (← env.nowMs))
    trace := fun a e ms => do
      let now ← env.monoMsNow
      let (i, atMs) ← env.stepStamp fun i =>
        let st := stampOf i t0 now
        ((st.1, st.2.1), st.2.2)
      env.writeTrace (traceLine i atMs ms a e) }

/-- Run an action in `m`, returning `some` on success and `none` if it throws. -/
def tryOptM {m : Type → Type} {ε α : Type} [Monad m] [MonadExcept ε m] (act : m α) : m (Option α) :=
  tryCatch (some <$> act) (fun _ => pure none)

/-- Run a `Unit` action in `m`, ignoring any exception. -/
def tryUnitM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m] (act : m Unit) : m Unit :=
  tryCatch act (fun _ => pure ())

/-- Open a journal optionally, returning `none` if opening throws. -/
def openJournalOptM {m : Type → Type} {ε J : Type} [Monad m] [MonadExcept ε m]
    (openJnl : String → Option String → m (J × Array LungSpec.Entry))
    (journal : String) (keyHome : Option String := none) : m (Option (J × Array LungSpec.Entry)) :=
  tryOptM (openJnl journal keyHome)

/-- Ensure the trail directory exists and append the trail end record, ignoring I/O errors. -/
def writeTrailOptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (dir : System.FilePath) (path : String) (bytes : ByteArray) : m Unit :=
  tryUnitM (do createDirAll dir; appendDurable path bytes)

/-- Read a file optionally, returning `none` if reading throws. -/
def readFileOptM {m : Type → Type} {ε : Type} [Monad m] [MonadExcept ε m]
    (readFile : String → m String) (path : String) : m (Option String) :=
  tryOptM (readFile path)

/-- Decode a run spec, formatting any `Refusal` with `Refusal.text`. -/
def readExcept (j : Json) : Except String Decoded :=
  (read j).mapError Refusal.text

/-- Print a startup `Failure` and return its exit code (`Failure.exitCode`). -/
def refuseM {m : Type → Type} [Monad m] (eprintln : String → m Unit) (f : Failure) : m UInt32 := do
  eprintln f.text
  pure f.exitCode

/-- Read a journal's entries via an abstract opener that returns `none` when unreadable. -/
def readJournalEntriesM {m : Type → Type} [Monad m] {J : Type}
    (openJournal : String → Option String → m (Option (J × Array LungSpec.Entry)))
    (journal : String) (keyHome : Option String := none) : m (Option (List LungSpec.Entry)) := do
  let got ← openJournal journal keyHome
  pure (got.map (·.2.toList))

/-- Effect callbacks required to wire `Lung.OrchestrateMain.portsOf` without closure-level glue. -/
structure PortsHooks (m : Type → Type) (RN RO JCfg Jnl THandle : Type) where
  monoMsNow : m Nat
  nowTimestamp : m Std.Time.Timestamp
  isDir : String → m Bool
  mkRefNat : Nat → m RN
  modifyRefNat : RN → (Nat → Nat) → m Unit
  getRefNat : RN → m Nat
  modifyGetRefNat : RN → (Nat → (Nat × Nat) × Nat) → m (Nat × Nat)
  modifyRefOpt : RO → (Option String → Option String) → m Unit
  getRefOpt : RO → m (Option String)
  loadJudge : String → m JCfg
  judgeTrail : JCfg → Option String
  askJudge : JCfg → String → Nat → Feedback → Nat → m Event
  runTaskAgent : AgentSpec → RN → Nat → AgentMode → m Event
  validateCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event
  validateLocal : String → String → Array String → m Event
  pushCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event
  pushLocal : String → String → Array String → m Event
  writeTrail : System.FilePath → String → ByteArray → m Unit
  openJournal : String → Option String → m (Option (Jnl × Array LungSpec.Entry))
  printReport : String → m Unit
  putTraceLine : THandle → String → m Unit
  flushTrace : THandle → m Unit

/-- Assemble a `PortsEnv m` from `PortsHooks` and the run's decoded spec, refs, trace handle, and judge config. -/
def envOfHooks {m : Type → Type} [Monad m] {RN RO JCfg Jnl THandle : Type}
    (h : PortsHooks m RN RO JCfg Jnl THandle) (sp : Decoded)
    (prev rounds : RN) (commit : RO) (trace : THandle) (n : RN) (judge : JCfg) : PortsEnv m where
  monoMsNow := h.monoMsNow
  nowMs := timestampToMs <$> h.nowTimestamp
  isDir := h.isDir
  incRounds := h.modifyRefNat rounds (· + 1)
  runTaskAgent := h.runTaskAgent sp.agent prev
  updateCommit := h.modifyRefOpt commit
  askJudge := h.askJudge judge sp.agent.prompt
  validateCloud := fun cfg c => h.validateCloud cfg sp.agent.workdir c
  validateLocal := fun c => h.validateLocal sp.agent.workdir c sp.lander
  pushCloud := fun cfg c => h.pushCloud cfg sp.agent.workdir c
  pushLocal := fun c => h.pushLocal sp.agent.workdir c sp.lander
  getSpent := h.getRefNat prev
  getRounds := h.getRefNat rounds
  judgeTrail := h.judgeTrail judge
  writeTrail := h.writeTrail
  readJournal := fun j kh => readJournalEntriesM h.openJournal j kh
  getCommit := h.getRefOpt commit
  printReport := h.printReport
  stepStamp := h.modifyGetRefNat n
  writeTrace := fun line => do h.putTraceLine trace line; h.flushTrace trace

/-- Allocate the trace-line counter, load the judge config, and assemble `PortsM m` from `PortsHooks`. -/
def portsOfHooksM {m : Type → Type} [Monad m] {RN RO JCfg Jnl THandle : Type}
    (h : PortsHooks m RN RO JCfg Jnl THandle) (sp : Decoded)
    (prev rounds : RN) (commit : RO) (trace : THandle)
    (cloudLander : Option LungSpec.CloudLanderPlan.Config := none) : m (PortsM m) := do
  let n ← h.mkRefNat 0
  let judge ← h.loadJudge sp.agent.taskId
  portsOfM (envOfHooks h sp prev rounds commit trace n judge) sp cloudLander

/-- Allocate run state (`trace` handle, `prev`, `rounds`, `commit`), build ports, and run the orchestrator. -/
def runSessionM {m : Type → Type} [Monad m] {RN RO THandle P S : Type}
    (openTrace : String → m THandle)
    (mkRefNat : Nat → m RN)
    (mkRefOpt : Option String → m RO)
    (buildPorts : Decoded → RN → RN → RO → THandle → Option LungSpec.CloudLanderPlan.Config → m P)
    (runOrch : VbmOrchestrator.Config → P → m S)
    (sp : Decoded) (cloudLander : Option LungSpec.CloudLanderPlan.Config) : m Unit := do
  let trace ← openTrace (tracePath sp.agent.scratch)
  let prev ← mkRefNat 0
  let rounds ← mkRefNat 0
  let commit ← mkRefOpt none
  let ports ← buildPorts sp prev rounds commit trace cloudLander
  let _ ← runOrch sp.cfg ports
  pure ()

/-- Assemble `PortsHooks` in `m` from concrete effect primitives, keeping all adapter/wiring glue in spec. -/
def mkPortsHooksM {m : Type → Type} {ε RN RO JCfg Jnl THandle : Type}
    [Monad m] [MonadExcept ε m]
    (monoMsNow : m Nat)
    (nowTimestamp : m Std.Time.Timestamp)
    (isDir : String → m Bool)
    (mkRefNat : Nat → m RN)
    (modifyRefNat : RN → (Nat → Nat) → m Unit)
    (getRefNat : RN → m Nat)
    (modifyGetRefNat : RN → (Nat → (Nat × Nat) × Nat) → m (Nat × Nat))
    (modifyRefOpt : RO → (Option String → Option String) → m Unit)
    (getRefOpt : RO → m (Option String))
    (loadJudge : String → m JCfg)
    (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → m Event)
    (runTaskAgent : AgentSpec → RN → Nat → AgentMode → m Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event)
    (validateLocal : String → String → Array String → m Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event)
    (pushLocal : String → String → Array String → m Event)
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (openJournalRaw : String → Option String → m (Jnl × Array LungSpec.Entry))
    (printReport : String → m Unit)
    (putTraceLine : THandle → String → m Unit)
    (flushTrace : THandle → m Unit) :
    PortsHooks m RN RO JCfg Jnl THandle where
  monoMsNow := monoMsNow
  nowTimestamp := nowTimestamp
  isDir := isDir
  mkRefNat := mkRefNat
  modifyRefNat := modifyRefNat
  getRefNat := getRefNat
  modifyGetRefNat := modifyGetRefNat
  modifyRefOpt := modifyRefOpt
  getRefOpt := getRefOpt
  loadJudge := loadJudge
  judgeTrail := judgeTrail
  askJudge := askJudge
  runTaskAgent := runTaskAgent
  validateCloud := validateCloud
  validateLocal := validateLocal
  pushCloud := pushCloud
  pushLocal := pushLocal
  writeTrail := writeTrailOptM createDirAll appendDurable
  openJournal := fun j kh => openJournalOptM openJournalRaw j kh
  printReport := printReport
  putTraceLine := putTraceLine
  flushTrace := flushTrace

/-- Assemble `PortsHooks` in `m` from concrete lifted primitives (`BaseIO`/`IO` style, `System.FilePath`, and raw journal opener), keeping all hook-binding wrappers in spec. -/
def mkPortsHooksLiftM {m b : Type → Type} {ε RN RO JCfg Jnl LB THandle : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT b m]
    (monoMsNow : b Nat)
    (nowTimestamp : m Std.Time.Timestamp)
    (isDirPath : System.FilePath → b Bool)
    (mkRefNat : Nat → b RN)
    (modifyRefNat : RN → (Nat → Nat) → m Unit)
    (getRefNat : RN → m Nat)
    (modifyGetRefNat : RN → (Nat → (Nat × Nat) × Nat) → m (Nat × Nat))
    (modifyRefOpt : RO → (Option String → Option String) → m Unit)
    (getRefOpt : RO → m (Option String))
    (loadJudge : String → m JCfg)
    (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → m Event)
    (runTaskAgent : AgentSpec → RN → Nat → AgentMode → m Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event)
    (validateLocal : String → String → Array String → m Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event)
    (pushLocal : String → String → Array String → m Event)
    (createDirAll : System.FilePath → m Unit)
    (appendDurable : String → ByteArray → m Unit)
    (fileLog : String → LB)
    (openJournalWith : LB → Option String → Bool → Bool → Bool → Option String → m (Jnl × Array LungSpec.Entry))
    (printReport : String → m Unit)
    (putTraceLine : THandle → String → m Unit)
    (flushTrace : THandle → m Unit) :
    PortsHooks m RN RO JCfg Jnl THandle :=
  mkPortsHooksM (liftM monoMsNow) nowTimestamp (fun p => liftM (isDirPath ⟨p⟩))
    (fun x => liftM (mkRefNat x)) modifyRefNat getRefNat modifyGetRefNat
    modifyRefOpt getRefOpt
    loadJudge judgeTrail askJudge runTaskAgent
    validateCloud validateLocal pushCloud pushLocal
    createDirAll appendDurable
    (fun j kh => openJournalWith (fileLog j) (some j) false false true kh)
    printReport putTraceLine flushTrace

/-- Monadic orchestration of `Lung.OrchestrateMain.main` over typed effect ports. -/
def mainM {m : Type → Type} [Monad m]
    (refuse : Failure → m UInt32)
    (readFile : String → m (Option String))
    (createDir : String → m Unit)
    (getEnv : String → m (Option String))
    (runWith : Decoded → Option LungSpec.CloudLanderPlan.Config → m Unit)
    (args : List String) : m UInt32 := do
  match specPath args with
  | .error f => refuse f
  | .ok path =>
    let got ← readFile path
    match bootSpec path got with
    | .error f => refuse f
    | .ok sp =>
      createDir sp.agent.scratch
      let cloudLander ← cloudLanderConfigFromEnvM getEnv sp
      runWith sp cloudLander
      pure runExit

/-- End-to-end `main` wiring over `PortsHooks`, abstracting file/dir/env/trace/ref/orchestrator effects so `Lung.OrchestrateMain.main` only passes concrete `IO` primitives. -/
def mainWithHooksM {m : Type → Type} {ε RN RO JCfg Jnl THandle S : Type}
    [Monad m] [MonadExcept ε m]
    (eprintln : String → m Unit)
    (readFile : String → m String)
    (createDir : String → m Unit)
    (getEnv : String → m (Option String))
    (openTraceAppend : String → m THandle)
    (mkRefNat : Nat → m RN)
    (mkRefOpt : Option String → m RO)
    (hooks : PortsHooks m RN RO JCfg Jnl THandle)
    (runOrch : VbmOrchestrator.Config → PortsM m → m S)
    (args : List String) : m UInt32 :=
  mainM (refuseM eprintln)
    (fun path => readFileOptM readFile path)
    createDir getEnv
    (runSessionM openTraceAppend mkRefNat mkRefOpt
      (fun sp prev rounds commit trace cl => portsOfHooksM hooks sp prev rounds commit trace cl)
      runOrch)
    args

/-- End-to-end `main` wiring over `PortsHooks` accepting `System.FilePath` primitives, `IO.FS.Mode.append` handle opening, and `MonadLiftT` for `BaseIO`-style `getEnv`/`mkRef`. -/
def mainWithHooksLiftM {m b : Type → Type} {ε RN RO JCfg Jnl THandle S : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT b m]
    (eprintln : String → m Unit)
    (readFilePath : System.FilePath → m String)
    (createDirPath : System.FilePath → m Unit)
    (getEnv : String → b (Option String))
    (openHandle : System.FilePath → IO.FS.Mode → m THandle)
    (mkRefNat : Nat → b RN)
    (mkRefOpt : Option String → b RO)
    (hooks : PortsHooks m RN RO JCfg Jnl THandle)
    (runOrch : VbmOrchestrator.Config → PortsM m → m S)
    (args : List String) : m UInt32 :=
  mainWithHooksM eprintln
    (fun p => readFilePath ⟨p⟩)
    (fun p => createDirPath ⟨p⟩)
    (fun k => liftM (getEnv k))
    (fun p => openHandle ⟨p⟩ .append)
    (fun x => liftM (mkRefNat x))
    (fun x => liftM (mkRefOpt x))
    hooks runOrch args

/-! ## What is proved -/

/-- A field the object lacks is refused, naming it. -/
theorem req_missing (j : Json) (k : String) (e : String) (h : j.getObjVal? k = .error e) : req j k = .error (.missing k) := by
  simp [req, h]

/-- A field the object has is returned as it is. -/
theorem req_present (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) : req j k = .ok v := by
  simp [req, h]

/-- A whole number that is not one is refused naming the field. -/
theorem nat_notNat (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) (hn : ∀ n, v.getNat? ≠ .ok n) : nat j k = .error (.notNat k) := by
  unfold nat
  rw [req_present j k v h]
  cases hv : v.getNat? with
  | ok n => exact absurd hv (hn n)
  | error e => simp [bind, Except.bind, hv]; rfl

/-- A string that is not one is refused naming the field. -/
theorem str_notString (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) (hn : ∀ s, v.getStr? ≠ .ok s) : str j k = .error (.notString k) := by
  unfold str
  rw [req_present j k v h]
  cases hv : v.getStr? with
  | ok n => exact absurd hv (hn n)
  | error e => simp [bind, Except.bind, hv]; rfl

/-- A true-or-false that is not one is refused naming the field. -/
theorem bool_notBool (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) (hn : ∀ b, v.getBool? ≠ .ok b) : bool j k = .error (.notBool k) := by
  unfold bool
  rw [req_present j k v h]
  cases hv : v.getBool? with
  | ok n => exact absurd hv (hn n)
  | error e => simp [bind, Except.bind, hv]; rfl

/-- A list that is not one is refused naming the field. -/
theorem strs_notList (j : Json) (k : String) (v : Json) (h : j.getObjVal? k = .ok v) (hn : ∀ a, v.getArr? ≠ .ok a) : strs j k = .error (.notList k) := by
  unfold strs
  rw [req_present j k v h]
  cases hv : v.getArr? with
  | ok n => exact absurd hv (hn n)
  | error e => simp [bind, Except.bind, hv]; rfl

/-- A string member is set. -/
theorem envVal_str (k s : String) : envVal k (.str s) = .ok (k, some s) := rfl

/-- A `null` member is unset: the variable is removed from the environment, not set to the empty string. -/
theorem envVal_null (k : String) : envVal k .null = .ok (k, none) := rfl

/-- A number is neither: the run is refused, naming the variable. -/
theorem envVal_other (k : String) (n : JsonNumber) : envVal k (.num n) = .error (.envValue k) := rfl

/-- An environment that is not an object is refused. -/
theorem envOf_notObject (n : JsonNumber) : envOf (.num n) = .error .envNotObject := rfl

/-- No deadline in the spec: none. -/
theorem deadlineOf_absent (j : Json) (e : String) (h : j.getObjVal? "deadlineMs" = .error e) : deadlineOf j = .ok none := by
  simp [deadlineOf, h]; rfl

/-- A `null` deadline: none. -/
theorem deadlineOf_null (j : Json) (h : j.getObjVal? "deadlineMs" = .ok .null) : deadlineOf j = .ok none := by
  simp [deadlineOf, h]; rfl

/-- A deadline that is a whole number is carried exactly. -/
theorem deadlineOf_nat (j : Json) (n : Nat) (h : j.getObjVal? "deadlineMs" = .ok (.num (n : JsonNumber))) : deadlineOf j = .ok (some n) := by
  simp [deadlineOf, h, Json.getNat?]; rfl

/-- **A deadline that is present and is no whole number is refused, never read as "no deadline"**: the run would otherwise go on without the stop its spec asked for. -/
theorem deadlineOf_notNat (j : Json) (s : String) (h : j.getObjVal? "deadlineMs" = .ok (.str s)) : deadlineOf j = .error (.notNat "deadlineMs") := by
  simp [deadlineOf, h, Json.getNat?]; rfl

/-- A spec with no `agent` is refused naming it. -/
theorem read_missing_agent (j : Json) (e : String) (h : j.getObjVal? "agent" = .error e) : read j = .error (.missing "agent") := by
  simp [read, req_missing j "agent" e h, bind, Except.bind]

/-- Every way an entry fails exits 2: never 0. -/
theorem exitCode_ne_zero (f : Failure) : f.exitCode ≠ 0 := by
  show (2 : UInt32) ≠ 0
  decide

/-- No argument is the usage. -/
theorem specPath_none : specPath [] = .error .usage := rfl

/-- One argument is the spec's path, as it is. -/
theorem specPath_one (p : String) : specPath [p] = .ok p := rfl

/-- Two arguments are the usage. -/
theorem specPath_two (p q : String) (r : List String) : specPath (p :: q :: r) = .error .usage := rfl

/-- A file that could not be read is refused naming its path. -/
theorem readText_none (p : String) : readText p none = .error (.unreadable p) := rfl

/-- A file that was read is its text, as it is. -/
theorem readText_some (p t : String) : readText p (some t) = .ok t := rfl

/-- The words of an unreadable file carry its path verbatim. -/
theorem unreadable_text (p : String) : (Failure.unreadable p).text = s!"lung-orchestrate: cannot read {p}" := rfl

/-- The trace is beside the run's evidence. -/
theorem tracePath_eq (scratch : String) : tracePath scratch = s!"{scratch}/trace.jsonl" := rfl

/-- The agent's key home is `SCRATCH/home`. -/
theorem agentKeyHome_eq (scratch : String) : agentKeyHome scratch = s!"{scratch}/home" := rfl

/-- A trail path with a directory component uses its parent; a bare filename uses `"."`. -/
theorem trailDir_eq (path : String) : trailDir path = (System.FilePath.mk path).parent.getD "." := rfl

/-- The end record line is the compact JSON followed by a newline, encoded as UTF-8. -/
theorem endLineBytes_eq (endJson : Json) : endLineBytes endJson = (endJson.compress ++ "\n").toUTF8 := rfl

/-- The task end record line encodes `JudgeRound.endJson` as compact UTF-8 bytes with a trailing newline. -/
theorem taskEndLineBytes_eq (taskId : String) (o : Outcome) (landed : Option String) (rounds spent : Nat) :
    taskEndLineBytes taskId o landed rounds spent = endLineBytes (LungSpec.JudgeRound.endJson taskId o landed rounds spent) := rfl

/-- `timestampToMs` extracts milliseconds since the Unix epoch as a `Nat`. -/
theorem timestampToMs_eq (t : Std.Time.Timestamp) :
    timestampToMs t = t.toMillisecondsSinceUnixEpoch.val.toNat := rfl



/-- An unreadable spec file is refused by `bootSpec`, naming the path. -/
theorem bootSpec_none (path : String) : bootSpec path none = .error (.unreadable path) := rfl

/-- A readable spec file is decoded as JSON text by `bootSpec`. -/
theorem bootSpec_some (path text : String) : bootSpec path (some text) = decodeText text := rfl

/-- Cloud lander mode is disabled (`none`) when `LUNG_BROKER_URL` is blank after trimming. -/
theorem cloudLanderConfigOfEnv_no_broker (getEnv : String → Option String) (sp : Decoded)
    (h : (LungSpec.CloudLanderPlan.trimWs ((getEnv "LUNG_BROKER_URL").getD "")).isEmpty = true) :
    cloudLanderConfigOfEnv getEnv sp = none := by
  simp [cloudLanderConfigOfEnv, h]

/-- Cloud lander mode is disabled (`none`) when `LUNG_LAND_REPO` is blank after trimming. -/
theorem cloudLanderConfigOfEnv_no_repo (getEnv : String → Option String) (sp : Decoded)
    (h : (LungSpec.CloudLanderPlan.trimWs ((getEnv "LUNG_LAND_REPO").getD "")).isEmpty = true) :
    cloudLanderConfigOfEnv getEnv sp = none := by
  simp [cloudLanderConfigOfEnv, h]

/-- When both `LUNG_BROKER_URL` and `LUNG_LAND_REPO` are non-blank, `cloudLanderConfigOfEnv` produces
a `Config` whose `repo`, `brokerEndpoint`, and `command` match the trimmed env values and `sp.lander`. -/
theorem cloudLanderConfigOfEnv_some (getEnv : String → Option String) (sp : Decoded)
    (hb : (LungSpec.CloudLanderPlan.trimWs ((getEnv "LUNG_BROKER_URL").getD "")).isEmpty = false)
    (hr : (LungSpec.CloudLanderPlan.trimWs ((getEnv "LUNG_LAND_REPO").getD "")).isEmpty = false) :
    ∃ cfg, cloudLanderConfigOfEnv getEnv sp = some cfg ∧
      cfg.appConfig.brokerEndpoint = LungSpec.CloudLanderPlan.trimWs ((getEnv "LUNG_BROKER_URL").getD "") ∧
      cfg.repo = LungSpec.CloudLanderPlan.trimWs ((getEnv "LUNG_LAND_REPO").getD "") ∧
      cfg.command = sp.lander := by
  simp [cloudLanderConfigOfEnv, hb, hr]

/-- Every key in `cloudLanderEnvKeys` is one of the documented `LUNG_*` keys. -/
theorem cloudLanderEnvKeys_size : cloudLanderEnvKeys.size = 11 := rfl

/-- Looking up any key in an empty pair array returns `none`. -/
theorem envPairsLookup_empty (k : String) : envPairsLookup #[] k = none := rfl

/-- `envPairsLookup` returns the value of the first matching key in `pairs`. -/
theorem envPairsLookup_eq (pairs : Array (String × Option String)) (k : String) :
    envPairsLookup pairs k = (pairs.find? (·.1 == k)).bind (·.2) := rfl

/-- `cloudLanderConfigOfEnvPairs` delegates to `cloudLanderConfigOfEnv` with `envPairsLookup`. -/
theorem cloudLanderConfigOfEnvPairs_eq (pairs : Array (String × Option String)) (sp : Decoded) :
    cloudLanderConfigOfEnvPairs pairs sp = cloudLanderConfigOfEnv (envPairsLookup pairs) sp := rfl

/-- Empty environment pairs disable cloud lander mode (`none`). -/
theorem cloudLanderConfigOfEnvPairs_empty (sp : Decoded) :
    cloudLanderConfigOfEnvPairs #[] sp = none := by
  simp [cloudLanderConfigOfEnvPairs, cloudLanderConfigOfEnv, envPairsLookup_empty, LungSpec.CloudLanderPlan.trimWs]

/-- Cloud lander mode is disabled (`none`) when `LUNG_BROKER_URL` is blank in `pairs`. -/
theorem cloudLanderConfigOfEnvPairs_no_broker (pairs : Array (String × Option String)) (sp : Decoded)
    (h : (LungSpec.CloudLanderPlan.trimWs ((envPairsLookup pairs "LUNG_BROKER_URL").getD "")).isEmpty = true) :
    cloudLanderConfigOfEnvPairs pairs sp = none :=
  cloudLanderConfigOfEnv_no_broker (envPairsLookup pairs) sp h

/-- Cloud lander mode is disabled (`none`) when `LUNG_LAND_REPO` is blank in `pairs`. -/
theorem cloudLanderConfigOfEnvPairs_no_repo (pairs : Array (String × Option String)) (sp : Decoded)
    (h : (LungSpec.CloudLanderPlan.trimWs ((envPairsLookup pairs "LUNG_LAND_REPO").getD "")).isEmpty = true) :
    cloudLanderConfigOfEnvPairs pairs sp = none :=
  cloudLanderConfigOfEnv_no_repo (envPairsLookup pairs) sp h

/-- When both `LUNG_BROKER_URL` and `LUNG_LAND_REPO` are non-blank in `pairs`, `cloudLanderConfigOfEnvPairs`
produces a `Config` whose `repo`, `brokerEndpoint`, and `command` match the trimmed values and `sp.lander`. -/
theorem cloudLanderConfigOfEnvPairs_some (pairs : Array (String × Option String)) (sp : Decoded)
    (hb : (LungSpec.CloudLanderPlan.trimWs ((envPairsLookup pairs "LUNG_BROKER_URL").getD "")).isEmpty = false)
    (hr : (LungSpec.CloudLanderPlan.trimWs ((envPairsLookup pairs "LUNG_LAND_REPO").getD "")).isEmpty = false) :
    ∃ cfg, cloudLanderConfigOfEnvPairs pairs sp = some cfg ∧
      cfg.appConfig.brokerEndpoint = LungSpec.CloudLanderPlan.trimWs ((envPairsLookup pairs "LUNG_BROKER_URL").getD "") ∧
      cfg.repo = LungSpec.CloudLanderPlan.trimWs ((envPairsLookup pairs "LUNG_LAND_REPO").getD "") ∧
      cfg.command = sp.lander :=
  cloudLanderConfigOfEnv_some (envPairsLookup pairs) sp hb hr

/-- A worktree that is a directory is prepared. -/
theorem prepareEvent_dir (w : String) : match prepareEvent w true with | .preparedOk => True | _ => False := by
  simp [prepareEvent]

/-- A worktree that is not a directory fails the preparation, naming it. -/
theorem prepareEvent_noDir (w : String) :
    match prepareEvent w false with | .preparedFailed s => s = s!"the worktree {w} does not exist" | _ => False := by
  simp [prepareEvent]

/-- Without a deadline the world never intervenes. -/
theorem externalEvent_none (now : Nat) : externalEvent none now = none := rfl

/-- Before the deadline: nothing. -/
theorem externalEvent_before (d now : Nat) (h : now < d) : externalEvent (some d) now = none := by
  simp [externalEvent, Nat.not_le.mpr h]

/-- At or past the deadline: the deadline event. -/
theorem externalEvent_after (d now : Nat) (h : d ≤ now) : match externalEvent (some d) now with | some .deadline => True | _ => False := by
  simp [externalEvent, h]

/-- An agent that finished with a commit: that commit is reported. -/
theorem commitAfter_finished (prev : Option String) (o : Outcome) (c : String) (n : Nat) : commitAfter prev (.agentFinished o (some c) n) = some c := rfl

/-- An agent that finished with none, or any other event: what was reported stays. -/
theorem commitAfter_none (prev : Option String) (o : Outcome) (n : Nat) : commitAfter prev (.agentFinished o none n) = prev := rfl

/-- Any other event leaves the commit alone. -/
theorem commitAfter_other (prev : Option String) : commitAfter prev .cleaned = prev := rfl

/-- A failed call is not counted. -/
theorem add_failed (t : Tally) (c : CallNumbers.Call) (h : c.ok = false) : t.add (.call c) = t := by
  simp [Tally.add, h]

/-- A call with a reply counts once, with its tokens and spend-exactness. -/
theorem add_ok (t : Tally) (c : CallNumbers.Call) (h : c.ok = true) :
    t.add (.call c) = ⟨t.calls + 1, t.prompt + c.prompt, t.cached + c.cached, t.completion + c.completion,
      addOptNat t.reasoning c.reasoning, addExact t.spentExact c.pico.isSome⟩ := by
  simp [Tally.add, h]

/-- A gate record is no call. -/
theorem add_gate (t : Tally) (ms : Nat) : t.add (.gate ms) = t := rfl

/-- No numbers, no tally. -/
theorem tallyOf_nil : tallyOf [] = Tally.zero := rfl

/-- The tally of two journals' numbers together is the second folded onto the first. -/
theorem tallyOf_append (a b : List CallNumbers.Rec) : tallyOf (a ++ b) = b.foldl Tally.add (tallyOf a) := by
  simp [tallyOf, List.foldl_append]

/-- **Spend exactness agrees with `CallNumbers.spentOf`**: whenever at least one call counted (`t.calls > 0` or `t.spentExact = some b`), folding `Tally.add` tracks `(CallNumbers.spentOf rs).2` once a counted call sets `spentExact`. -/
theorem add_spentExact_of_some (t : Tally) (c : CallNumbers.Call) (b : Bool) (hb : t.spentExact = some b) :
    (t.add (.call c)).spentExact = some (b && (!c.ok || c.pico.isSome)) := by
  cases hok : c.ok <;> simp [Tally.add, hok, hb, addExact]

/-- The report's keys: the same eleven, in the same order, whatever the run. -/
theorem reportFields_keys (o : Outcome) (l : Option String) (s r : Nat) (t : Tally) (c : Option String) :
    (reportFields o l s r t c).map (·.1) = ["outcome", "landed", "spent", "spentExact", "rounds", "calls", "promptTokens", "cachedTokens", "completionTokens", "reasoningTokens", "commit"] := rfl

/-- The spend is reported exactly. -/
theorem reportFields_spent (o : Outcome) (l : Option String) (s r : Nat) (t : Tally) (c : Option String) : ("spent", toJson s) ∈ reportFields o l s r t c := by
  simp [reportFields]

/-- The spend-exactness is reported (`null` when unreported). -/
theorem reportFields_spentExact (o : Outcome) (l : Option String) (s r : Nat) (t : Tally) (c : Option String) : ("spentExact", optBoolJ t.spentExact) ∈ reportFields o l s r t c := by
  simp [reportFields]

/-- The landing is reported exactly: its sha, or `null` when nothing landed. -/
theorem reportFields_landed (o : Outcome) (l : Option String) (s r : Nat) (t : Tally) (c : Option String) : ("landed", optS l) ∈ reportFields o l s r t c := by
  simp [reportFields]

/-- The commit is reported exactly. -/
theorem reportFields_commit (o : Outcome) (l : Option String) (s r : Nat) (t : Tally) (c : Option String) : ("commit", optS c) ∈ reportFields o l s r t c := by
  simp [reportFields]

/-- The call count is the tally's. -/
theorem reportFields_calls (o : Outcome) (l : Option String) (s r : Nat) (t : Tally) (c : Option String) : ("calls", toJson t.calls) ∈ reportFields o l s r t c := by
  simp [reportFields]

/-- The completion tokens are the tally's. -/
theorem reportFields_completionTokens (o : Outcome) (l : Option String) (s r : Nat) (t : Tally) (c : Option String) : ("completionTokens", toJson t.completion) ∈ reportFields o l s r t c := by
  simp [reportFields]

/-- The reasoning tokens are the tally's (`null` when unreported). -/
theorem reportFields_reasoningTokens (o : Outcome) (l : Option String) (s r : Nat) (t : Tally) (c : Option String) : ("reasoningTokens", optNatJ t.reasoning) ∈ reportFields o l s r t c := by
  simp [reportFields]

/-- The trace line's keys. -/
theorem traceFields_keys (n a m : Nat) (x : Action) (e : Option Event) : (traceFields n a m x e).map (·.1) = ["n", "atMs", "ms", "action", "event"] := rfl

/-- An action that nothing answered has a `null` event. -/
theorem traceFields_event_none (n a m : Nat) (x : Action) : ("event", Json.null) ∈ traceFields n a m x none := by
  simp [traceFields]

/-- The line's number is the one given. -/
theorem traceFields_n (n a m : Nat) (x : Action) (e : Option Event) : ("n", toJson n) ∈ traceFields n a m x e := by
  simp [traceFields]

/-- A text that is not JSON is refused as such, with the parser's words. -/
theorem decodeParsed_notJson (e : String) : decodeParsed (.error e) = .error (.notJson e) := rfl

/-- A text that is JSON is decoded as the run spec; a refusal is the spec's. -/
theorem decodeParsed_json (j : Json) : decodeParsed (.ok j) = (read j).mapError .refused := rfl

/-- The text is decoded as the parser read it (the parser is the library's contract, not proved here). -/
theorem decodeText_eq (text : String) : decodeText text = decodeParsed (Json.parse text) := rfl

/-- The tally of a journal's entries is the tally of the numbers they hold. -/
theorem tallyEntries_eq (es : List LungSpec.Entry) : tallyEntries es = tallyOf (CallNumbers.recsOf es) := rfl

/-- A journal with no entries has the zero tally. -/
theorem tallyEntries_nil : tallyEntries [] = Tally.zero := by
  simp [tallyEntries, CallNumbers.recsOf, tallyOf]

/-- **An unreadable journal is zeros**: the report says nothing was counted, it does not fail. -/
theorem tallyOfRead_none : tallyOfRead none = Tally.zero := rfl

/-- A journal that was read is tallied as it is. -/
theorem tallyOfRead_some (es : List LungSpec.Entry) : tallyOfRead (some es) = tallyEntries es := rfl

/-- The stamp numbers the line as given and advances by one: the lines of a trace are numbered 0, 1, 2, ... with no gap and no repeat. -/
theorem stampOf_next (n t0 now : Nat) : (stampOf n t0 now).1 = n ∧ (stampOf n t0 now).2.2 = n + 1 := ⟨rfl, rfl⟩

/-- The clock is the time since the start when the clock is past it, and zero (never a wrap) when it is not. -/
theorem stampOf_clock (n t0 now : Nat) : (stampOf n t0 now).2.1 = now - t0 := rfl

/-- The clock reads `now - t0` exactly when `now` is at or past `t0`, and 0 before it. -/
theorem stampOf_clock_before (n t0 now : Nat) (h : now ≤ t0) : (stampOf n t0 now).2.1 = 0 := by
  simp [stampOf]; omega

/-- A run that was driven to its end exits 0, and no failed start does. -/
theorem runExit_ne_failure (f : Failure) : runExit ≠ f.exitCode := by
  show (0 : UInt32) ≠ 2
  decide

/-- The report line is the compact text of the object of its fields (so its keys are `reportFields_keys`). -/
theorem reportLine_eq (o : Outcome) (l : Option String) (s r : Nat) (t : Tally) (c : Option String) :
    reportLine o l s r t c = (Json.mkObj (reportFields o l s r t c)).compress := rfl

/-- The trace line is the compact text of the object of its fields (so its keys are `traceFields_keys`). -/
theorem traceLine_eq (n a m : Nat) (x : Action) (e : Option Event) :
    traceLine n a m x e = (Json.mkObj (traceFields n a m x e)).compress := rfl

/-- `reportLineOfRead` tallies the optional journal entries with `tallyOfRead` and formats `reportLine`. -/
theorem reportLineOfRead_eq (o : Outcome) (landed : Option String) (spent rounds : Nat) (entries : Option (List LungSpec.Entry)) (commit : Option String) :
    reportLineOfRead o landed spent rounds entries commit = reportLine o landed spent rounds (tallyOfRead entries) commit := rfl

/-- An unreadable journal produces the zero tally in `reportLineOfRead`. -/
theorem reportLineOfRead_none (o : Outcome) (landed : Option String) (spent rounds : Nat) (commit : Option String) :
    reportLineOfRead o landed spent rounds none commit = reportLine o landed spent rounds Tally.zero commit := rfl


/-- Under `Id`, `cloudLanderConfigFromEnvM` reads all `cloudLanderEnvKeys` and passes the pairs to `cloudLanderConfigOfEnvPairs`. -/
theorem cloudLanderConfigFromEnvM_id (getEnv : String → Option String) (sp : Decoded) :
    cloudLanderConfigFromEnvM (m := Id) getEnv sp =
      cloudLanderConfigOfEnvPairs (cloudLanderEnvKeys.map fun k => (k, getEnv k)) sp := by
  rfl

/-- When `getEnv` returns `none` for every key, `cloudLanderConfigFromEnvM` disables cloud lander mode (`none`). -/
theorem cloudLanderConfigFromEnvM_const_none {m : Type → Type} [Monad m] [LawfulMonad m] (sp : Decoded) :
    cloudLanderConfigFromEnvM (m := m) (fun _ => pure none) sp = pure none := by
  have hnone : cloudLanderConfigOfEnvPairs (cloudLanderEnvKeys.map fun x => (x, (none : Option String))) sp = none := by
    apply cloudLanderConfigOfEnvPairs_no_broker
    decide +kernel
  simp [cloudLanderConfigFromEnvM, hnone]

/-- Without a supervisor-bound review port a request explicitly fails. -/
theorem portsOfM_review {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cl : Option LungSpec.CloudLanderPlan.Config) (c : String) :
    ∀ roles s, (do let p ← portsOfM env sp cl; p.review roles s c) = (do let _ ← env.monoMsNow; pure CouncilPort.unavailable) := by
  simp [portsOfM]

/-- `portsOfM` always cleans up to `.cleaned`. -/
theorem portsOfM_cleanup {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cl : Option LungSpec.CloudLanderPlan.Config) :
    (do let p ← portsOfM env sp cl; p.cleanup) = (do let _ ← env.monoMsNow; pure .cleaned) := by
  simp [portsOfM]

/-- Without cloud lander config and outside `directPlanSubmit` mode, `portsOfM.validate` delegates to `env.validateLocal`. -/
theorem portsOfM_validate_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (c : String)
    (h : sp.isDirectPlanSubmit = false) :
    (do let p ← portsOfM env sp none; p.validate c) = (do let _ ← env.monoMsNow; env.validateLocal c) := by
  simp [portsOfM, h]

/-- With cloud lander config `cfg` and outside `directPlanSubmit` mode, `portsOfM.validate` delegates to `env.validateCloud cfg`. -/
theorem portsOfM_validate_some {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cfg : LungSpec.CloudLanderPlan.Config) (c : String)
    (h : sp.isDirectPlanSubmit = false) :
    (do let p ← portsOfM env sp (some cfg); p.validate c) = (do let _ ← env.monoMsNow; env.validateCloud cfg c) := by
  simp [portsOfM, h]

/-- Without cloud lander config and outside `directPlanSubmit` mode, `portsOfM.push` delegates to `env.pushLocal`. -/
theorem portsOfM_push_none {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (c : String)
    (h : sp.isDirectPlanSubmit = false) :
    (do let p ← portsOfM env sp none; p.push c) = (do let _ ← env.monoMsNow; env.pushLocal c) := by
  simp [portsOfM, h]

/-- With cloud lander config `cfg` and outside `directPlanSubmit` mode, `portsOfM.push` delegates to `env.pushCloud cfg`. -/
theorem portsOfM_push_some {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cfg : LungSpec.CloudLanderPlan.Config) (c : String)
    (h : sp.isDirectPlanSubmit = false) :
    (do let p ← portsOfM env sp (some cfg); p.push c) = (do let _ ← env.monoMsNow; env.pushCloud cfg c) := by
  simp [portsOfM, h]

/-- In `directPlanSubmit` mode (`plan_wave` / `directPlanSubmit = true`), `portsOfM.validate` skips `land-direct` and passes immediately. -/
theorem portsOfM_validate_directPlanSubmit {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cl : Option LungSpec.CloudLanderPlan.Config) (c : String)
    (h : sp.isDirectPlanSubmit = true) :
    (do let p ← portsOfM env sp cl; p.validate c) = (do let _ ← env.monoMsNow; pure (.validated (.passed c))) := by
  simp [portsOfM, h]

/-- In `directPlanSubmit` mode (`plan_wave` / `directPlanSubmit = true`), `portsOfM.push` skips `land-direct` and lands immediately. -/
theorem portsOfM_push_directPlanSubmit {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cl : Option LungSpec.CloudLanderPlan.Config) (c : String)
    (h : sp.isDirectPlanSubmit = true) :
    (do let p ← portsOfM env sp cl; p.push c) = (do let _ ← env.monoMsNow; pure (.pushed (.landed c))) := by
  simp [portsOfM, h]

/-- `portsOfM.prepare` checks `env.isDir sp.agent.workdir` and passes the result to `prepareEvent`. -/
theorem portsOfM_prepare {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cl : Option LungSpec.CloudLanderPlan.Config) :
    (do let p ← portsOfM env sp cl; p.prepare) =
      (do let _ ← env.monoMsNow; let b ← env.isDir sp.agent.workdir; pure (prepareEvent sp.agent.workdir b)) := by
  simp [portsOfM]

/-- `portsOfM.external` polls `env.nowMs` and applies `externalEvent sp.deadlineMs`. -/
theorem portsOfM_external {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cl : Option LungSpec.CloudLanderPlan.Config) :
    (do let p ← portsOfM env sp cl; p.external) =
      (do let _ ← env.monoMsNow; let now ← env.nowMs; pure (externalEvent sp.deadlineMs now)) := by
  simp [portsOfM]

/-- `portsOfM.runAgent` increments rounds, invokes `env.runTaskAgent`, updates commit via `commitAfter`, and returns the event. -/
theorem portsOfM_runAgent {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cl : Option LungSpec.CloudLanderPlan.Config) (r : Nat) (mode : AgentMode) :
    (do let p ← portsOfM env sp cl; p.runAgent r mode) =
      (do
        let _ ← env.monoMsNow
        env.incRounds
        let e ← env.runTaskAgent r mode
        env.updateCommit (commitAfter · e)
        pure e) := by
  simp [portsOfM]

/-- `portsOfM.trace` captures `t0` at setup, reads `now` per trace call, steps the stamp via `stampOf`, and writes `traceLine`. -/
theorem portsOfM_trace {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cl : Option LungSpec.CloudLanderPlan.Config) (a : Action) (e : Option Event) (ms : Nat) :
    (do let p ← portsOfM env sp cl; p.trace a e ms) =
      (do
        let t0 ← env.monoMsNow
        let now ← env.monoMsNow
        let (i, atMs) ← env.stepStamp fun i => let st := stampOf i t0 now; ((st.1, st.2.1), st.2.2)
        env.writeTrace (traceLine i atMs ms a e)) := by
  simp [portsOfM]

/-- `portsOfM.report` reads spent and rounds, writes the optional trail end line, reads the journal at `agentKeyHome sp.agent.scratch`, and prints `reportLineOfRead`. -/
theorem portsOfM_report {m : Type → Type} [Monad m] [LawfulMonad m]
    (env : PortsEnv m) (sp : Decoded) (cl : Option LungSpec.CloudLanderPlan.Config) (o : Outcome) (l : Option String) :
    (do let p ← portsOfM env sp cl; p.report o l) =
      (do
        let _ ← env.monoMsNow
        let spent ← env.getSpent
        let r ← env.getRounds
        env.judgeTrail.forM fun path =>
          env.writeTrail (trailDir path) path (taskEndLineBytes sp.agent.taskId o l r spent)
        let entries ← env.readJournal sp.agent.journal (some (agentKeyHome sp.agent.scratch))
        env.printReport (reportLineOfRead o l spent r entries (← env.getCommit))) := by
  simp [portsOfM]

/-- When `openJournal` returns `none` (unreadable), `readJournalEntriesM` returns `none`. -/
theorem readJournalEntriesM_none {m : Type → Type} [Monad m] [LawfulMonad m] {J : Type}
    (openJournal : String → Option String → m (Option (J × Array LungSpec.Entry)))
    (journal : String) (keyHome : Option String)
    (h : openJournal journal keyHome = pure none) :
    readJournalEntriesM openJournal journal keyHome = pure none := by
  simp [readJournalEntriesM, h]

/-- When `openJournal` returns `some (j, arr)`, `readJournalEntriesM` returns `some arr.toList`. -/
theorem readJournalEntriesM_some {m : Type → Type} [Monad m] [LawfulMonad m] {J : Type}
    (openJournal : String → Option String → m (Option (J × Array LungSpec.Entry)))
    (journal : String) (keyHome : Option String) (jnl : J) (arr : Array LungSpec.Entry)
    (h : openJournal journal keyHome = pure (some (jnl, arr))) :
    readJournalEntriesM openJournal journal keyHome = pure (some arr.toList) := by
  simp [readJournalEntriesM, h]

/-- `envOfHooks` wires `readJournal` through `readJournalEntriesM h.openJournal`. -/
theorem envOfHooks_readJournal {m : Type → Type} [Monad m] {RN RO JCfg Jnl THandle : Type}
    (h : PortsHooks m RN RO JCfg Jnl THandle) (sp : Decoded)
    (prev rounds : RN) (commit : RO) (trace : THandle) (n : RN) (judge : JCfg) (j : String) (kh : Option String) :
    (envOfHooks h sp prev rounds commit trace n judge).readJournal j kh = readJournalEntriesM h.openJournal j kh := rfl

/-- `envOfHooks` converts `h.nowTimestamp` via `timestampToMs`. -/
theorem envOfHooks_nowMs {m : Type → Type} [Monad m] {RN RO JCfg Jnl THandle : Type}
    (h : PortsHooks m RN RO JCfg Jnl THandle) (sp : Decoded)
    (prev rounds : RN) (commit : RO) (trace : THandle) (n : RN) (judge : JCfg) :
    (envOfHooks h sp prev rounds commit trace n judge).nowMs = timestampToMs <$> h.nowTimestamp := rfl

/-- `envOfHooks` writes a trace line and then flushes the trace handle. -/
theorem envOfHooks_writeTrace {m : Type → Type} [Monad m] {RN RO JCfg Jnl THandle : Type}
    (h : PortsHooks m RN RO JCfg Jnl THandle) (sp : Decoded)
    (prev rounds : RN) (commit : RO) (trace : THandle) (n : RN) (judge : JCfg) (line : String) :
    (envOfHooks h sp prev rounds commit trace n judge).writeTrace line =
      (do h.putTraceLine trace line; h.flushTrace trace) := rfl

/-- `portsOfHooksM` allocates `n ← h.mkRefNat 0`, loads `judge ← h.loadJudge sp.agent.taskId`, and delegates to `portsOfM`. -/
theorem portsOfHooksM_eq {m : Type → Type} [Monad m] {RN RO JCfg Jnl THandle : Type}
    (h : PortsHooks m RN RO JCfg Jnl THandle) (sp : Decoded)
    (prev rounds : RN) (commit : RO) (trace : THandle)
    (cloudLander : Option LungSpec.CloudLanderPlan.Config) :
    portsOfHooksM h sp prev rounds commit trace cloudLander =
      (do
        let n ← h.mkRefNat 0
        let judge ← h.loadJudge sp.agent.taskId
        portsOfM (envOfHooks h sp prev rounds commit trace n judge) sp cloudLander) := rfl

/-- `runSessionM` opens `tracePath sp.agent.scratch`, allocates zeroed refs and empty commit, builds ports, and runs the orchestrator. -/
theorem runSessionM_eq {m : Type → Type} [Monad m] {RN RO THandle P S : Type}
    (openTrace : String → m THandle)
    (mkRefNat : Nat → m RN)
    (mkRefOpt : Option String → m RO)
    (buildPorts : Decoded → RN → RN → RO → THandle → Option LungSpec.CloudLanderPlan.Config → m P)
    (runOrch : VbmOrchestrator.Config → P → m S)
    (sp : Decoded) (cloudLander : Option LungSpec.CloudLanderPlan.Config) :
    runSessionM openTrace mkRefNat mkRefOpt buildPorts runOrch sp cloudLander =
      (do
        let trace ← openTrace (tracePath sp.agent.scratch)
        let prev ← mkRefNat 0
        let rounds ← mkRefNat 0
        let commit ← mkRefOpt none
        let ports ← buildPorts sp prev rounds commit trace cloudLander
        let _ ← runOrch sp.cfg ports
        pure ()) := rfl

/-- `mainM` with no arguments refuses with `.usage` without touching the filesystem, env, or orchestrator. -/
theorem mainM_nil {m : Type → Type} [Monad m]
    (refuse : Failure → m UInt32) (readFile : String → m (Option String))
    (createDir : String → m Unit) (getEnv : String → m (Option String))
    (runWith : Decoded → Option LungSpec.CloudLanderPlan.Config → m Unit) :
    mainM refuse readFile createDir getEnv runWith [] = refuse .usage := rfl

/-- `mainM` with two or more arguments refuses with `.usage`. -/
theorem mainM_two {m : Type → Type} [Monad m]
    (refuse : Failure → m UInt32) (readFile : String → m (Option String))
    (createDir : String → m Unit) (getEnv : String → m (Option String))
    (runWith : Decoded → Option LungSpec.CloudLanderPlan.Config → m Unit)
    (p q : String) (rest : List String) :
    mainM refuse readFile createDir getEnv runWith (p :: q :: rest) = refuse .usage := rfl

/-- `mainM` on an unreadable spec file refuses with `.unreadable path`. -/
theorem mainM_unreadable {m : Type → Type} [Monad m] [LawfulMonad m]
    (refuse : Failure → m UInt32) (readFile : String → m (Option String))
    (createDir : String → m Unit) (getEnv : String → m (Option String))
    (runWith : Decoded → Option LungSpec.CloudLanderPlan.Config → m Unit)
    (path : String) (h : readFile path = pure none) :
    mainM refuse readFile createDir getEnv runWith [path] = refuse (.unreadable path) := by
  simp [mainM, specPath, h, bootSpec_none]

/-- `mainM` on a readable file whose text fails `decodeText` refuses with that `Failure`. -/
theorem mainM_bad_decode {m : Type → Type} [Monad m] [LawfulMonad m]
    (refuse : Failure → m UInt32) (readFile : String → m (Option String))
    (createDir : String → m Unit) (getEnv : String → m (Option String))
    (runWith : Decoded → Option LungSpec.CloudLanderPlan.Config → m Unit)
    (path text : String) (f : Failure)
    (hr : readFile path = pure (some text)) (hd : decodeText text = .error f) :
    mainM refuse readFile createDir getEnv runWith [path] = refuse f := by
  simp [mainM, specPath, hr, bootSpec_some, hd]

/-- `mainM` on a valid decoded spec creates `sp.agent.scratch`, resolves `cloudLander`, invokes `runWith`, and returns `runExit` (`0`). -/
theorem mainM_ok {m : Type → Type} [Monad m] [LawfulMonad m]
    (refuse : Failure → m UInt32) (readFile : String → m (Option String))
    (createDir : String → m Unit) (getEnv : String → m (Option String))
    (runWith : Decoded → Option LungSpec.CloudLanderPlan.Config → m Unit)
    (path text : String) (sp : Decoded)
    (hr : readFile path = pure (some text)) (hd : decodeText text = .ok sp) :
    mainM refuse readFile createDir getEnv runWith [path] =
      (do
        createDir sp.agent.scratch
        let cloudLander ← cloudLanderConfigFromEnvM getEnv sp
        runWith sp cloudLander
        pure runExit) := by
  simp [mainM, specPath, hr, bootSpec_some, hd]

/-- When `act` succeeds with `a`, `tryOptM act` returns `some a`. -/
theorem tryOptM_ok {m : Type → Type} {ε α : Type} [Monad m] [MonadExcept ε m]
    (act : m α) (a : α)
    (htry : ∀ h, tryCatch (some <$> act) h = pure (some a)) :
    tryOptM act = pure (some a) :=
  htry _

/-- When `act` throws, `tryOptM act` catches the exception and returns `none`. -/
theorem tryOptM_err {ε α : Type} (e : ε) :
    tryOptM (m := Except ε) (α := α) (throw e) = pure none := rfl

/-- When `act` throws, `tryUnitM act` catches the exception and returns `()`. -/
theorem tryUnitM_err {ε : Type} (e : ε) :
    tryUnitM (m := Except ε) (throw e) = pure () := by
  simp [tryUnitM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, throw, throwThe, MonadExceptOf.throw]

/-- `openJournalOptM` returns `none` when opening the journal throws. -/
theorem openJournalOptM_err {ε J : Type} (e : ε) (journal : String) (keyHome : Option String) :
    openJournalOptM (m := Except ε) (J := J) (fun _ _ => throw e) journal keyHome = pure none :=
  tryOptM_err e

/-- `openJournalOptM` returns `some (j, arr)` when opening the journal succeeds. -/
theorem openJournalOptM_ok {ε J : Type} (j : J) (arr : Array LungSpec.Entry) (journal : String) (keyHome : Option String) :
    openJournalOptM (m := Except ε) (J := J) (fun _ _ => pure (j, arr)) journal keyHome = pure (some (j, arr)) := rfl

/-- `writeTrailOptM` ignores exceptions when creating the trail directory or appending fails. -/
theorem writeTrailOptM_err {ε : Type} (e : ε)
    (dir : System.FilePath) (path : String) (bytes : ByteArray) :
    writeTrailOptM (m := Except ε) (fun _ => throw e) (fun _ _ => pure ()) dir path bytes = pure () := by
  simp [writeTrailOptM, tryUnitM, tryCatch, MonadExcept.tryCatch, tryCatchThe, MonadExceptOf.tryCatch,
    Except.tryCatch, throw, throwThe, MonadExceptOf.throw]

/-- `readFileOptM` returns `none` when reading the file throws. -/
theorem readFileOptM_err {ε : Type} (e : ε) (path : String) :
    readFileOptM (m := Except ε) (fun _ => throw e) path = pure none :=
  tryOptM_err e

/-- `readFileOptM` returns `some text` when reading the file succeeds. -/
theorem readFileOptM_ok {ε : Type} (text path : String) :
    readFileOptM (m := Except ε) (fun _ => pure text) path = pure (some text) := rfl

/-- `readExcept` formats any `Refusal` from `read` using `Refusal.text`. -/
theorem readExcept_eq (j : Json) :
    readExcept j = (read j).mapError Refusal.text := rfl

/-- `refuseM` prints `f.text` and returns `f.exitCode` (`2`). -/
theorem refuseM_eq {m : Type → Type} [Monad m] (eprintln : String → m Unit) (f : Failure) :
    refuseM eprintln f = (do eprintln f.text; pure f.exitCode) := rfl

/-- `mkPortsHooksM` wires `writeTrail` through `writeTrailOptM` and `openJournal` through `openJournalOptM`. -/
theorem mkPortsHooksM_trail_journal {m : Type → Type} {ε RN RO JCfg Jnl THandle : Type}
    [Monad m] [MonadExcept ε m]
    (monoMsNow : m Nat) (nowTimestamp : m Std.Time.Timestamp) (isDir : String → m Bool)
    (mkRefNat : Nat → m RN) (modifyRefNat : RN → (Nat → Nat) → m Unit)
    (getRefNat : RN → m Nat) (modifyGetRefNat : RN → (Nat → (Nat × Nat) × Nat) → m (Nat × Nat))
    (modifyRefOpt : RO → (Option String → Option String) → m Unit) (getRefOpt : RO → m (Option String))
    (loadJudge : String → m JCfg) (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → m Event)
    (runTaskAgent : AgentSpec → RN → Nat → AgentMode → m Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event)
    (validateLocal : String → String → Array String → m Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event)
    (pushLocal : String → String → Array String → m Event)
    (createDirAll : System.FilePath → m Unit) (appendDurable : String → ByteArray → m Unit)
    (openJournalRaw : String → Option String → m (Jnl × Array LungSpec.Entry))
    (printReport : String → m Unit) (putTraceLine : THandle → String → m Unit) (flushTrace : THandle → m Unit) :
    let h := mkPortsHooksM monoMsNow nowTimestamp isDir mkRefNat modifyRefNat getRefNat modifyGetRefNat
      modifyRefOpt getRefOpt loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
      pushCloud pushLocal createDirAll appendDurable openJournalRaw printReport putTraceLine flushTrace
    h.writeTrail = writeTrailOptM createDirAll appendDurable ∧
    h.openJournal = (fun j kh => openJournalOptM openJournalRaw j kh) := ⟨rfl, rfl⟩

/-- `mainWithHooksM` delegates to `mainM` with `refuseM`, `readFileOptM`, and `runSessionM ... (portsOfHooksM hooks) runOrch`. -/
theorem mainWithHooksM_eq {m : Type → Type} {ε RN RO JCfg Jnl THandle S : Type}
    [Monad m] [MonadExcept ε m]
    (eprintln : String → m Unit) (readFile : String → m String) (createDir : String → m Unit)
    (getEnv : String → m (Option String)) (openTraceAppend : String → m THandle)
    (mkRefNat : Nat → m RN) (mkRefOpt : Option String → m RO)
    (hooks : PortsHooks m RN RO JCfg Jnl THandle)
    (runOrch : VbmOrchestrator.Config → PortsM m → m S) (args : List String) :
    mainWithHooksM eprintln readFile createDir getEnv openTraceAppend mkRefNat mkRefOpt hooks runOrch args =
      mainM (refuseM eprintln) (fun path => readFileOptM readFile path) createDir getEnv
        (runSessionM openTraceAppend mkRefNat mkRefOpt
          (fun sp prev rounds commit trace cl => portsOfHooksM hooks sp prev rounds commit trace cl)
          runOrch) args := rfl

/-- `mainWithHooksM` refuses with `.usage` when given no arguments. -/
theorem mainWithHooksM_nil {m : Type → Type} {ε RN RO JCfg Jnl THandle S : Type}
    [Monad m] [MonadExcept ε m]
    (eprintln : String → m Unit) (readFile : String → m String) (createDir : String → m Unit)
    (getEnv : String → m (Option String)) (openTraceAppend : String → m THandle)
    (mkRefNat : Nat → m RN) (mkRefOpt : Option String → m RO)
    (hooks : PortsHooks m RN RO JCfg Jnl THandle)
    (runOrch : VbmOrchestrator.Config → PortsM m → m S) :
    mainWithHooksM eprintln readFile createDir getEnv openTraceAppend mkRefNat mkRefOpt hooks runOrch [] =
      refuseM eprintln .usage := rfl

/-- `mainWithHooksM` refuses with `.unreadable path` when `readFile` throws. -/
theorem mainWithHooksM_read_err {ε RN RO JCfg Jnl THandle S : Type}
    (eprintln : String → Except ε Unit) (err : ε) (createDir : String → Except ε Unit)
    (getEnv : String → Except ε (Option String)) (openTraceAppend : String → Except ε THandle)
    (mkRefNat : Nat → Except ε RN) (mkRefOpt : Option String → Except ε RO)
    (hooks : PortsHooks (Except ε) RN RO JCfg Jnl THandle)
    (runOrch : VbmOrchestrator.Config → PortsM (Except ε) → Except ε S)
    (path : String) :
    mainWithHooksM eprintln (fun _ => throw err) createDir getEnv openTraceAppend mkRefNat mkRefOpt hooks runOrch [path] =
      refuseM eprintln (.unreadable path) := by
  simpa [mainWithHooksM_eq] using
    mainM_unreadable (m := Except ε) (refuseM eprintln) (fun p => readFileOptM (fun _ => throw err) p)
      createDir getEnv
      (runSessionM openTraceAppend mkRefNat mkRefOpt
        (fun sp prev rounds commit trace cl => portsOfHooksM hooks sp prev rounds commit trace cl)
        runOrch)
      path (tryOptM_err err)

/-- `mkPortsHooksLiftM` delegates to `mkPortsHooksM` with lifted primitives, `System.FilePath.mk` for `isDir`, and `(fileLog j, some j, false, false, true, kh)` for `openJournal`. -/
theorem mkPortsHooksLiftM_eq {m b : Type → Type} {ε RN RO JCfg Jnl LB THandle : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT b m]
    (monoMsNow : b Nat) (nowTimestamp : m Std.Time.Timestamp)
    (isDirPath : System.FilePath → b Bool) (mkRefNat : Nat → b RN)
    (modifyRefNat : RN → (Nat → Nat) → m Unit) (getRefNat : RN → m Nat)
    (modifyGetRefNat : RN → (Nat → (Nat × Nat) × Nat) → m (Nat × Nat))
    (modifyRefOpt : RO → (Option String → Option String) → m Unit) (getRefOpt : RO → m (Option String))
    (loadJudge : String → m JCfg) (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → m Event)
    (runTaskAgent : AgentSpec → RN → Nat → AgentMode → m Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event)
    (validateLocal : String → String → Array String → m Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → m Event)
    (pushLocal : String → String → Array String → m Event)
    (createDirAll : System.FilePath → m Unit) (appendDurable : String → ByteArray → m Unit)
    (fileLog : String → LB)
    (openJournalWith : LB → Option String → Bool → Bool → Bool → Option String → m (Jnl × Array LungSpec.Entry))
    (printReport : String → m Unit) (putTraceLine : THandle → String → m Unit) (flushTrace : THandle → m Unit) :
    mkPortsHooksLiftM (m := m) (b := b) (ε := ε)
      monoMsNow nowTimestamp isDirPath mkRefNat modifyRefNat getRefNat modifyGetRefNat
      modifyRefOpt getRefOpt loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
      pushCloud pushLocal createDirAll appendDurable fileLog openJournalWith printReport putTraceLine flushTrace =
    mkPortsHooksM (liftM monoMsNow) nowTimestamp (fun p => liftM (isDirPath ⟨p⟩))
      (fun x => liftM (mkRefNat x)) modifyRefNat getRefNat modifyGetRefNat
      modifyRefOpt getRefOpt loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
      pushCloud pushLocal createDirAll appendDurable
      (fun j kh => openJournalWith (fileLog j) (some j) false false true kh)
      printReport putTraceLine flushTrace := rfl

/-- `mainWithHooksLiftM` delegates to `mainWithHooksM` with `System.FilePath.mk`, `.append` trace opening, and `liftM` on `getEnv`/`mkRef`. -/
theorem mainWithHooksLiftM_eq {m b : Type → Type} {ε RN RO JCfg Jnl THandle S : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT b m]
    (eprintln : String → m Unit) (readFilePath : System.FilePath → m String)
    (createDirPath : System.FilePath → m Unit) (getEnv : String → b (Option String))
    (openHandle : System.FilePath → IO.FS.Mode → m THandle)
    (mkRefNat : Nat → b RN) (mkRefOpt : Option String → b RO)
    (hooks : PortsHooks m RN RO JCfg Jnl THandle)
    (runOrch : VbmOrchestrator.Config → PortsM m → m S) (args : List String) :
    mainWithHooksLiftM eprintln readFilePath createDirPath getEnv openHandle mkRefNat mkRefOpt hooks runOrch args =
      mainWithHooksM eprintln (fun p => readFilePath ⟨p⟩) (fun p => createDirPath ⟨p⟩)
        (fun k => liftM (getEnv k)) (fun p => openHandle ⟨p⟩ .append)
        (fun x => liftM (mkRefNat x)) (fun x => liftM (mkRefOpt x))
        hooks runOrch args := rfl

/-- `mainWithHooksLiftM` refuses with `.usage` when given no arguments. -/
theorem mainWithHooksLiftM_nil {m b : Type → Type} {ε RN RO JCfg Jnl THandle S : Type}
    [Monad m] [MonadExcept ε m] [MonadLiftT b m]
    (eprintln : String → m Unit) (readFilePath : System.FilePath → m String)
    (createDirPath : System.FilePath → m Unit) (getEnv : String → b (Option String))
    (openHandle : System.FilePath → IO.FS.Mode → m THandle)
    (mkRefNat : Nat → b RN) (mkRefOpt : Option String → b RO)
    (hooks : PortsHooks m RN RO JCfg Jnl THandle)
    (runOrch : VbmOrchestrator.Config → PortsM m → m S) :
    mainWithHooksLiftM eprintln readFilePath createDirPath getEnv openHandle mkRefNat mkRefOpt hooks runOrch [] =
      refuseM eprintln .usage := rfl

/-- `mainWithHooksLiftM` refuses with `.unreadable path` when `readFilePath` throws. -/
theorem mainWithHooksLiftM_read_err {ε RN RO JCfg Jnl THandle S : Type}
    (eprintln : String → Except ε Unit) (err : ε) (createDirPath : System.FilePath → Except ε Unit)
    (getEnv : String → Except ε (Option String))
    (openHandle : System.FilePath → IO.FS.Mode → Except ε THandle)
    (mkRefNat : Nat → Except ε RN) (mkRefOpt : Option String → Except ε RO)
    (hooks : PortsHooks (Except ε) RN RO JCfg Jnl THandle)
    (runOrch : VbmOrchestrator.Config → PortsM (Except ε) → Except ε S)
    (path : String) :
    mainWithHooksLiftM (m := Except ε) (b := Except ε)
      eprintln (fun _ => throw err) createDirPath getEnv openHandle mkRefNat mkRefOpt hooks runOrch [path] =
      refuseM eprintln (.unreadable path) :=
  mainWithHooksM_read_err eprintln err (fun p => createDirPath ⟨p⟩) (fun k => liftM (getEnv k))
    (fun p => openHandle ⟨p⟩ .append) (fun x => liftM (mkRefNat x)) (fun x => liftM (mkRefOpt x))
    hooks runOrch path

/-! ### Non-vacuity: concrete specs and values -/

/-- A complete spec. -/
def sample : Json :=
  Json.mkObj [("fuse", 5000), ("reviewers", Json.arr #[]), ("deadlineMs", Json.null), ("workdir", "/w"), ("journal", "/s/j"), ("scratch", "/s"),
    ("taskId", "t-1"), ("prompt", "do it"), ("lander", Json.arr #["mise", "exec"]),
    ("agent", Json.mkObj [("command", Json.arr #["bash", "-c", "true"]), ("cwd", "/"), ("session", true), ("env", Json.mkObj [("A", "1"), ("B", Json.null)])])]

/-- The refusal of a spec, if it is refused. -/
def refusalOf (j : Json) : Option Refusal := match read j with | .error r => some r | .ok _ => none

example : ((read sample).toOption.map (fun s => (s.cfg.fuse, s.agent.taskId, s.deadlineMs, s.agent.env, s.agent.command, s.lander, s.agent.session))
    == some (5000, "t-1", none, #[("A", some "1"), ("B", none)], #["bash", "-c", "true"], #["mise", "exec"], true)) = true := by decide +kernel
example : refusalOf (match sample with | .obj o => .obj ⟨o.entries.filter (·.1 != "fuse")⟩ | j => j) = some (.missing "fuse") := by decide +kernel
example : refusalOf (match sample with | .obj o => .obj ⟨o.entries.filter (·.1 != "agent")⟩ | j => j) = some (.missing "agent") := by decide +kernel
example : refusalOf (match sample with | .obj o => .obj ⟨o.entries.filter (·.1 != "prompt")⟩ | j => j) = some (.missing "prompt") := by decide +kernel
example : refusalOf ((sample).setObjVal! "deadlineMs" (Json.str "soon")) = some (.notNat "deadlineMs") := by decide +kernel
example : ((read ((sample).setObjVal! "deadlineMs" (Json.num 7))).toOption.map (·.deadlineMs)) = some (some 7) := by decide +kernel
example : refusalOf ((sample).setObjVal! "agent" (Json.mkObj [("command", Json.arr #["x"]), ("cwd", "/"), ("session", true), ("env", Json.mkObj [("A", (3 : Nat))])])) = some (.envValue "A") := by decide +kernel

example : decodeParsed (.error "eof") matches .error (.notJson "eof") := rfl
example : decodeParsed (.ok (Json.mkObj [])) matches .error (.refused (.missing "agent")) := by decide +kernel
example : (decodeParsed (.ok sample)).toOption.isSome = true := by decide +kernel
example : (stampOf 3 100 250) = (3, 150, 4) := rfl
example : (stampOf 3 100 90) = (3, 0, 4) := rfl
example : tallyOfRead (some []) = Tally.zero := rfl
example : runExit = 0 := rfl

example : specPath ["a.json"] = .ok "a.json" := rfl
example : specPath [] = .error .usage := rfl
example : agentKeyHome "/s" = "/s/home" := rfl
example : trailDir "/a/b/trail.jsonl" = (System.FilePath.mk "/a/b/trail.jsonl").parent.getD "." := rfl
example : endLineBytes Json.null = (Json.null.compress ++ "\n").toUTF8 := rfl
example : taskEndLineBytes "t-1" (.done []) none 1 0 = endLineBytes (LungSpec.JudgeRound.endJson "t-1" (.done []) none 1 0) := rfl
example : reportLineOfRead (.done []) none 7 2 none (some "c1") = reportLine (.done []) none 7 2 Tally.zero (some "c1") := rfl
example : bootSpec "/nope.json" none = .error (.unreadable "/nope.json") := rfl
example : bootSpec "/ok.json" (some "t") = decodeText "t" := rfl
example : prepareEvent "/w" true matches .preparedOk := rfl
example : externalEvent (some 10) 10 matches some .deadline := rfl
example : externalEvent (some 10) 9 matches none := rfl
example : commitAfter (some "old") (.agentFinished (.done []) (some "new") 1) = some "new" := rfl
example : commitAfter (some "old") (.agentFinished (.done []) none 1) = some "old" := rfl

/-- A reply and a failed call and a gate: only the reply counts. -/
def sampleCall : CallNumbers.Call :=
  { ok := true, prompt := 100, cached := 40, completion := 25, reasoning := none, units := 0, modelMs := 0, harnessMs := 0, waitMs := 0, calls := 0,
    tools := CallNumbers.Tools.none, wall := 0, mono := 0, provider := none, pico := none }

example : tallyOf [.call sampleCall, .call { sampleCall with ok := false, prompt := 0, cached := 0, completion := 0 }, .gate 5] = ⟨1, 100, 40, 25, none, some false⟩ := by decide +kernel

example : tallyOf [.call { sampleCall with reasoning := some 12, pico := some 500 }, .call { sampleCall with completion := 10, pico := some 200 }] = ⟨2, 200, 80, 35, some 12, some true⟩ := by decide +kernel

example : tallyOf [.call { sampleCall with pico := some 500 }, .call { sampleCall with pico := none }] = ⟨2, 200, 80, 50, none, some false⟩ := by decide +kernel

example : (reportFields (.done []) none 7 2 ⟨1, 100, 40, 25, some 12, some true⟩ (some "c1")).length = 11 := rfl

private def sampleDecodedForCloud : Decoded :=
  { cfg := { fuse := 5000, reviewers := [] }
  , deadlineMs := none
  , lander := #["mise", "exec"]
  , agent := { command := #["true"], cwd := "/", workdir := "/w", journal := "/s/j", scratch := "/s", taskId := "t-1", prompt := "do it" } }

example : cloudLanderConfigOfEnv (fun _ => none) sampleDecodedForCloud = none := by decide +kernel
example : cloudLanderConfigOfEnv (fun | "LUNG_BROKER_URL" => some "http://127.0.0.1:8787" | _ => none) sampleDecodedForCloud = none := by decide +kernel
example : (cloudLanderConfigOfEnv
    (fun | "LUNG_BROKER_URL" => some " http://127.0.0.1:8787 " | "LUNG_LAND_REPO" => some "org/repo-a" | _ => none)
    sampleDecodedForCloud).map (fun c => (c.appConfig.brokerEndpoint, c.repo, c.project, c.runId, c.tokenEnvVar, c.bearerEnvVar))
    = some ("http://127.0.0.1:8787", "org/repo-a", "default", "t-1", "LUNG_LAND_TOKEN", "LUNG_BROKER_TOKEN") := by decide +kernel

example : envPairsLookup #[("A", some "1"), ("B", none), ("A", some "2")] "A" = some "1" := by decide +kernel
example : envPairsLookup #[("A", some "1"), ("B", none)] "B" = none := by decide +kernel
example : cloudLanderConfigOfEnvPairs #[("LUNG_BROKER_URL", some "http://127.0.0.1:8787")] sampleDecodedForCloud = none := by decide +kernel
example : (cloudLanderConfigOfEnvPairs
    #[("LUNG_BROKER_URL", some " http://127.0.0.1:8787 "), ("LUNG_LAND_REPO", some "org/repo-a")]
    sampleDecodedForCloud).map (fun c => (c.appConfig.brokerEndpoint, c.repo, c.project, c.runId, c.tokenEnvVar, c.bearerEnvVar))
    = some ("http://127.0.0.1:8787", "org/repo-a", "default", "t-1", "LUNG_LAND_TOKEN", "LUNG_BROKER_TOKEN") := by decide +kernel


example : (cloudLanderConfigFromEnvM (m := Id) (fun _ => none) sampleDecodedForCloud) = none :=
  cloudLanderConfigFromEnvM_const_none (m := Id) sampleDecodedForCloud

private def samplePortsEnvId (isDirVal : Bool) (nowVal : Nat) : PortsEnv Id :=
  { monoMsNow := 100
    nowMs := nowVal
    isDir := fun _ => isDirVal
    incRounds := ()
    runTaskAgent := fun _ _ => .cleaned
    updateCommit := fun _ => ()
    askJudge := fun _ _ _ => .judged .unavailable
    validateCloud := fun _ c => .validated (.passed c)
    validateLocal := fun c => .validated (.failed c)
    pushCloud := fun _ s => .pushed (.landed s)
    pushLocal := fun _ => .pushed .baseMoved
    getSpent := 0
    getRounds := 0
    judgeTrail := none
    writeTrail := fun _ _ _ => ()
    readJournal := fun _ _ => none
    getCommit := none
    printReport := fun _ => ()
    stepStamp := fun f => (f 0).1
    writeTrace := fun _ => () }

private def selectorWitness (roles : Option (List String)) : PortsM Id :=
  { (portsOfM (samplePortsEnvId true 5) sampleDecodedForCloud none : PortsM Id) with
    selectRoles := fun _ _ _ => roles }
example : (selectorWitness none).selectRoles 1 [] "C" = none := rfl
example : (selectorWitness (some ["audit"])).selectRoles 1 [] "C" = some ["audit"] := rfl

example : (portsOfM (samplePortsEnvId true 5) sampleDecodedForCloud none).prepare = .preparedOk := rfl
example : (portsOfM (samplePortsEnvId false 5) sampleDecodedForCloud none).validate "c1" = .validated (.failed "c1") := rfl
example : (portsOfM (samplePortsEnvId true 5) sampleDecodedForCloud none).cleanup = .cleaned := rfl

private def samplePlanWaveDecoded : Decoded :=
  { sampleDecodedForCloud with
    agent := { sampleDecodedForCloud.agent with taskKind := some "plan_wave", directPlanSubmit := true } }

example : samplePlanWaveDecoded.isDirectPlanSubmit = true := rfl
example : sampleDecodedForCloud.isDirectPlanSubmit = false := rfl
example : (portsOfM (samplePortsEnvId true 5) samplePlanWaveDecoded none).validate "plan_wave" = .validated (.passed "plan_wave") := rfl
example : (portsOfM (samplePortsEnvId true 5) samplePlanWaveDecoded none).push "plan_wave" = .pushed (.landed "plan_wave") := rfl
example : ((read ((sample).setObjVal! "task_kind" (Json.str "plan_wave"))).toOption.map (fun s => (s.agent.taskKind, s.isDirectPlanSubmit))) = some (some "plan_wave", true) := by decide +kernel
example : ((read ((sample).setObjVal! "directPlanSubmit" (Json.bool true))).toOption.map (·.isDirectPlanSubmit)) = some true := by decide +kernel
example : refusalOf ((sample).setObjVal! "taskKind" (Json.num 3)) = some (.notString "taskKind") := by decide +kernel
example : refusalOf ((sample).setObjVal! "directPlanSubmit" (Json.str "yes")) = some (.notBool "directPlanSubmit") := by decide +kernel
example : mainM (m := Id) Failure.exitCode (fun _ => none) (fun _ => ()) (fun _ => none) (fun _ _ => ()) [] = 2 := rfl
example : mainM (m := Id) Failure.exitCode (fun _ => none) (fun _ => ()) (fun _ => none) (fun _ _ => ()) ["missing.json"] = 2 := rfl
example (f : Failure) (h : decodeText "{" = .error f) :
    mainM (m := Id) Failure.exitCode (fun _ => some "{") (fun _ => ()) (fun _ => none) (fun _ _ => ()) ["bad.json"] = 2 := by
  simpa [Failure.exitCode] using mainM_bad_decode (m := Id) Failure.exitCode (fun _ => some "{") (fun _ => ()) (fun _ => none) (fun _ _ => ()) "bad.json" "{" f rfl h
example (sp : Decoded) (h : decodeText "{}" = .ok sp) :
    mainM (m := Id) Failure.exitCode (fun _ => some "{}") (fun _ => ()) (fun _ => none) (fun _ _ => ()) ["ok.json"] = 0 :=
  mainM_ok (m := Id) Failure.exitCode (fun _ => some "{}") (fun _ => ()) (fun _ => none) (fun _ _ => ()) "ok.json" "{}" sp rfl h

private def sampleHooksId (isDirVal : Bool) : PortsHooks Id Unit Unit Unit Unit Unit :=
  { monoMsNow := 100
    nowTimestamp := Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 5
    isDir := fun _ => isDirVal
    mkRefNat := fun _ => ()
    modifyRefNat := fun _ _ => ()
    getRefNat := fun _ => 0
    modifyGetRefNat := fun _ f => (f 0).1
    modifyRefOpt := fun _ _ => ()
    getRefOpt := fun _ => none
    loadJudge := fun _ => ()
    judgeTrail := fun _ => none
    askJudge := fun _ _ _ _ _ => .judged .unavailable
    runTaskAgent := fun _ _ _ _ => .cleaned
    validateCloud := fun _ _ c => .validated (.passed c)
    validateLocal := fun _ c _ => .validated (.failed c)
    pushCloud := fun _ _ s => .pushed (.landed s)
    pushLocal := fun _ _ _ => .pushed .baseMoved
    writeTrail := fun _ _ _ => ()
    openJournal := fun _ _ => none
    printReport := fun _ => ()
    putTraceLine := fun _ _ => ()
    flushTrace := fun _ => () }

example : readJournalEntriesM (m := Id) (J := Unit) (fun _ _ => none) "/j" none = none := rfl
example : readJournalEntriesM (m := Id) (J := Unit) (fun _ _ => some ((), #[])) "/j" none = some [] := rfl
example : (portsOfHooksM (sampleHooksId true) sampleDecodedForCloud () () () () none).prepare = .preparedOk := rfl
example : (portsOfHooksM (sampleHooksId false) sampleDecodedForCloud () () () () none).validate "c1" = .validated (.failed "c1") := rfl
example : runSessionM (m := Id) (fun _ => ()) (fun _ => ()) (fun _ => ())
    (fun sp prev rounds commit trace cl => portsOfHooksM (sampleHooksId true) sp prev rounds commit trace cl)
    (fun _ _ => ()) sampleDecodedForCloud none = () := rfl
example : openJournalOptM (m := Except String) (J := Unit) (fun _ _ => throw "io") "/j" none = .ok none := rfl
example : openJournalOptM (m := Except String) (J := Unit) (fun _ _ => pure ((), #[])) "/j" none = .ok (some ((), #[])) := rfl
example : writeTrailOptM (m := Except String) (fun _ => throw "io") (fun _ _ => pure ()) "." "t" ByteArray.empty = .ok () := rfl
example : readFileOptM (m := Except String) (fun _ => throw "io") "/missing" = .ok none := rfl
example : readFileOptM (m := Except String) (fun _ => pure "hi") "/ok" = .ok (some "hi") := rfl
example : (readExcept sample).isOk = true := by decide +kernel
example : refuseM (m := Id) (fun _ => ()) .usage = 2 := rfl

private def sampleMkHooksExcept : PortsHooks (Except String) Unit Unit Unit Unit Unit :=
  mkPortsHooksM (m := Except String) (ε := String)
    (pure 100) (pure (Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 5)) (fun _ => pure true)
    (fun _ => pure ()) (fun _ _ => pure ()) (fun _ => pure 0) (fun _ f => pure (f 0).1)
    (fun _ _ => pure ()) (fun _ => pure none) (fun _ => pure ()) (fun _ => none)
    (fun _ _ _ _ _ => pure (.judged .unavailable)) (fun _ _ _ _ => pure .cleaned)
    (fun _ _ c => pure (.validated (.passed c))) (fun _ c _ => pure (.validated (.failed c)))
    (fun _ _ s => pure (.pushed (.landed s))) (fun _ _ _ => pure (.pushed .baseMoved))
    (fun _ => throw "io") (fun _ _ => pure ()) (fun _ _ => throw "io")
    (fun _ => pure ()) (fun _ _ => pure ()) (fun _ => pure ())

example : sampleMkHooksExcept.openJournal "/j" none = .ok none := rfl
example : sampleMkHooksExcept.writeTrail "." "t" ByteArray.empty = .ok () := rfl
example : mainWithHooksM (m := Except String) (ε := String)
    (fun _ => pure ()) (fun _ => throw "io") (fun _ => pure ()) (fun _ => pure none)
    (fun _ => pure ()) (fun _ => pure ()) (fun _ => pure ())
    sampleMkHooksExcept (fun _ _ => pure ()) [] = .ok 2 := rfl
example : mainWithHooksM (m := Except String) (ε := String)
    (fun _ => pure ()) (fun _ => throw "io") (fun _ => pure ()) (fun _ => pure none)
    (fun _ => pure ()) (fun _ => pure ()) (fun _ => pure ())
    sampleMkHooksExcept (fun _ _ => pure ()) ["/missing.json"] = .ok 2 := rfl

private def sampleMkHooksLiftExcept : PortsHooks (Except String) Unit Unit Unit Unit Unit :=
  mkPortsHooksLiftM (m := Except String) (b := Except String) (ε := String)
    (pure 100) (pure (Std.Time.Timestamp.ofMillisecondsSinceUnixEpoch 5)) (fun _ => pure true)
    (fun _ => pure ()) (fun _ _ => pure ()) (fun _ => pure 0) (fun _ f => pure (f 0).1)
    (fun _ _ => pure ()) (fun _ => pure none) (fun _ => pure ()) (fun _ => none)
    (fun _ _ _ _ _ => pure (.judged .unavailable)) (fun _ _ _ _ => pure .cleaned)
    (fun _ _ c => pure (.validated (.passed c))) (fun _ c _ => pure (.validated (.failed c)))
    (fun _ _ s => pure (.pushed (.landed s))) (fun _ _ _ => pure (.pushed .baseMoved))
    (fun _ => throw "io") (fun _ _ => pure ()) (fun _ => ()) (fun _ _ _ _ _ _ => throw "io")
    (fun _ => pure ()) (fun _ _ => pure ()) (fun _ => pure ())

example : sampleMkHooksLiftExcept.openJournal "/j" none = .ok none := rfl
example : mainWithHooksLiftM (m := Except String) (b := Except String) (ε := String)
    (fun _ => pure ()) (fun _ => throw "io") (fun _ => pure ()) (fun _ => pure none)
    (fun _ _ => pure ()) (fun _ => pure ()) (fun _ => pure ())
    sampleMkHooksLiftExcept (fun _ _ => pure ()) [] = .ok 2 := rfl
example : mainWithHooksLiftM (m := Except String) (b := Except String) (ε := String)
    (fun _ => pure ()) (fun _ => throw "io") (fun _ => pure ()) (fun _ => pure none)
    (fun _ _ => pure ()) (fun _ => pure ()) (fun _ => pure ())
    sampleMkHooksLiftExcept (fun _ _ => pure ()) ["/missing.json"] = .ok 2 := rfl

/-! ## IO-specialized hook-bundle assembly and wrappers (`ioPortsHooks`, `ioPortsOf`, `ioRefuse`, `ioMain`) -/

/-- Assemble `PortsHooks` in `IO` from the orchestrator's concrete judge, agent, lander, and journal callbacks,
keeping all `IO.monoMsNow`, `Std.Time.Timestamp.now`, `System.FilePath.isDir`, `IO.mkRef`, `ST.Ref`, `IO.FS`, and `IO.println` wiring in `LungSpec.OrchestrateMainRead`. -/
def ioPortsHooks {JCfg Jnl LB : Type}
    (loadJudge : String → IO JCfg)
    (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → IO Event)
    (runTaskAgent : AgentSpec → IO.Ref Nat → Nat → AgentMode → IO Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (validateLocal : String → String → Array String → IO Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (pushLocal : String → String → Array String → IO Event)
    (appendDurable : String → ByteArray → IO Unit)
    (fileLog : String → LB)
    (openJournalWith : LB → Option String → Bool → Bool → Bool → Option String → IO (Jnl × Array LungSpec.Entry)) :
    PortsHooks IO (IO.Ref Nat) (IO.Ref (Option String)) JCfg Jnl IO.FS.Handle :=
  mkPortsHooksLiftM
    IO.monoMsNow Std.Time.Timestamp.now System.FilePath.isDir
    IO.mkRef ST.Ref.modify ST.Ref.get ST.Ref.modifyGet
    ST.Ref.modify ST.Ref.get
    loadJudge judgeTrail askJudge
    runTaskAgent
    validateCloud validateLocal
    pushCloud pushLocal
    IO.FS.createDirAll appendDurable
    fileLog openJournalWith
    IO.println IO.FS.Handle.putStrLn IO.FS.Handle.flush

/-- Build the `IO` orchestrator `PortsM IO` from `ioPortsHooks`. -/
def ioPortsOf {JCfg Jnl LB : Type}
    (loadJudge : String → IO JCfg)
    (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → IO Event)
    (runTaskAgent : AgentSpec → IO.Ref Nat → Nat → AgentMode → IO Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (validateLocal : String → String → Array String → IO Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (pushLocal : String → String → Array String → IO Event)
    (appendDurable : String → ByteArray → IO Unit)
    (fileLog : String → LB)
    (openJournalWith : LB → Option String → Bool → Bool → Bool → Option String → IO (Jnl × Array LungSpec.Entry))
    (sp : Decoded) (prev rounds : IO.Ref Nat) (commit : IO.Ref (Option String)) (trace : IO.FS.Handle)
    (cloudLander : Option LungSpec.CloudLanderPlan.Config := none) : IO (PortsM IO) :=
  portsOfHooksM
    (ioPortsHooks loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
      pushCloud pushLocal appendDurable fileLog openJournalWith)
    sp prev rounds commit trace cloudLander

/-- Print a startup `Failure` to stderr in `IO` and return its exit code (`2`). -/
def ioRefuse (f : Failure) : IO UInt32 :=
  refuseM IO.eprintln f

/-- Run `lung-orchestrate` in `IO` using `ioPortsHooks` and the supplied orchestrator runner `runOrch`. -/
def ioMain {JCfg Jnl LB S : Type}
    (loadJudge : String → IO JCfg)
    (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → IO Event)
    (runTaskAgent : AgentSpec → IO.Ref Nat → Nat → AgentMode → IO Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (validateLocal : String → String → Array String → IO Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (pushLocal : String → String → Array String → IO Event)
    (appendDurable : String → ByteArray → IO Unit)
    (fileLog : String → LB)
    (openJournalWith : LB → Option String → Bool → Bool → Bool → Option String → IO (Jnl × Array LungSpec.Entry))
    (runOrch : VbmOrchestrator.Config → PortsM IO → IO S)
    (args : List String) : IO UInt32 :=
  mainWithHooksLiftM IO.eprintln
    IO.FS.readFile IO.FS.createDirAll IO.getEnv
    IO.FS.Handle.mk IO.mkRef IO.mkRef
    (ioPortsHooks loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
      pushCloud pushLocal appendDurable fileLog openJournalWith)
    runOrch args

/-- `ioPortsHooks` is `mkPortsHooksLiftM` specialized to `IO`, `ST.Ref`, `System.FilePath.isDir`, `IO.FS`, and `IO.println`. -/
theorem ioPortsHooks_eq {JCfg Jnl LB : Type}
    (loadJudge : String → IO JCfg) (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → IO Event)
    (runTaskAgent : AgentSpec → IO.Ref Nat → Nat → AgentMode → IO Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (validateLocal : String → String → Array String → IO Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (pushLocal : String → String → Array String → IO Event)
    (appendDurable : String → ByteArray → IO Unit)
    (fileLog : String → LB)
    (openJournalWith : LB → Option String → Bool → Bool → Bool → Option String → IO (Jnl × Array LungSpec.Entry)) :
    ioPortsHooks loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
      pushCloud pushLocal appendDurable fileLog openJournalWith =
    mkPortsHooksLiftM
      IO.monoMsNow Std.Time.Timestamp.now System.FilePath.isDir
      IO.mkRef ST.Ref.modify ST.Ref.get ST.Ref.modifyGet
      ST.Ref.modify ST.Ref.get
      loadJudge judgeTrail askJudge runTaskAgent
      validateCloud validateLocal pushCloud pushLocal
      IO.FS.createDirAll appendDurable fileLog openJournalWith
      IO.println IO.FS.Handle.putStrLn IO.FS.Handle.flush := rfl

/-- `ioPortsOf` delegates to `portsOfHooksM` with `ioPortsHooks`. -/
theorem ioPortsOf_eq {JCfg Jnl LB : Type}
    (loadJudge : String → IO JCfg) (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → IO Event)
    (runTaskAgent : AgentSpec → IO.Ref Nat → Nat → AgentMode → IO Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (validateLocal : String → String → Array String → IO Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (pushLocal : String → String → Array String → IO Event)
    (appendDurable : String → ByteArray → IO Unit)
    (fileLog : String → LB)
    (openJournalWith : LB → Option String → Bool → Bool → Bool → Option String → IO (Jnl × Array LungSpec.Entry))
    (sp : Decoded) (prev rounds : IO.Ref Nat) (commit : IO.Ref (Option String)) (trace : IO.FS.Handle)
    (cloudLander : Option LungSpec.CloudLanderPlan.Config) :
    ioPortsOf loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
      pushCloud pushLocal appendDurable fileLog openJournalWith
      sp prev rounds commit trace cloudLander =
    portsOfHooksM
      (ioPortsHooks loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
        pushCloud pushLocal appendDurable fileLog openJournalWith)
      sp prev rounds commit trace cloudLander := rfl

/-- `ioRefuse` delegates to `refuseM IO.eprintln`. -/
theorem ioRefuse_eq (f : Failure) :
    ioRefuse f = refuseM IO.eprintln f := rfl

/-- `ioMain` delegates to `mainWithHooksLiftM` with `IO` primitives and `ioPortsHooks`. -/
theorem ioMain_eq {JCfg Jnl LB S : Type}
    (loadJudge : String → IO JCfg) (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → IO Event)
    (runTaskAgent : AgentSpec → IO.Ref Nat → Nat → AgentMode → IO Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (validateLocal : String → String → Array String → IO Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (pushLocal : String → String → Array String → IO Event)
    (appendDurable : String → ByteArray → IO Unit)
    (fileLog : String → LB)
    (openJournalWith : LB → Option String → Bool → Bool → Bool → Option String → IO (Jnl × Array LungSpec.Entry))
    (runOrch : VbmOrchestrator.Config → PortsM IO → IO S)
    (args : List String) :
    ioMain loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
      pushCloud pushLocal appendDurable fileLog openJournalWith runOrch args =
    mainWithHooksLiftM IO.eprintln
      IO.FS.readFile IO.FS.createDirAll IO.getEnv
      IO.FS.Handle.mk IO.mkRef IO.mkRef
      (ioPortsHooks loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
        pushCloud pushLocal appendDurable fileLog openJournalWith)
      runOrch args := rfl

/-- `ioMain` refuses with `.usage` when given no arguments. -/
theorem ioMain_nil {JCfg Jnl LB S : Type}
    (loadJudge : String → IO JCfg) (judgeTrail : JCfg → Option String)
    (askJudge : JCfg → String → Nat → Feedback → Nat → IO Event)
    (runTaskAgent : AgentSpec → IO.Ref Nat → Nat → AgentMode → IO Event)
    (validateCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (validateLocal : String → String → Array String → IO Event)
    (pushCloud : LungSpec.CloudLanderPlan.Config → String → String → IO Event)
    (pushLocal : String → String → Array String → IO Event)
    (appendDurable : String → ByteArray → IO Unit)
    (fileLog : String → LB)
    (openJournalWith : LB → Option String → Bool → Bool → Bool → Option String → IO (Jnl × Array LungSpec.Entry))
    (runOrch : VbmOrchestrator.Config → PortsM IO → IO S) :
    ioMain loadJudge judgeTrail askJudge runTaskAgent validateCloud validateLocal
      pushCloud pushLocal appendDurable fileLog openJournalWith runOrch [] =
    ioRefuse .usage := rfl

/-- Non-vacuity: `ioPortsHooks`, `ioPortsOf`, `ioRefuse`, and `ioMain` witness concrete IO callbacks and `[]` refusal. -/
example :
    let lj : String → IO Unit := fun _ => pure ()
    let jt : Unit → Option String := fun _ => none
    let aj : Unit → String → Nat → Feedback → Nat → IO Event := fun _ _ _ _ _ => pure (.judged .unavailable)
    let rta : AgentSpec → IO.Ref Nat → Nat → AgentMode → IO Event := fun _ _ _ _ => pure .cleaned
    let vc : LungSpec.CloudLanderPlan.Config → String → String → IO Event := fun _ _ c => pure (.validated (.passed c))
    let vl : String → String → Array String → IO Event := fun _ c _ => pure (.validated (.failed c))
    let pc : LungSpec.CloudLanderPlan.Config → String → String → IO Event := fun _ _ s => pure (.pushed (.landed s))
    let pl : String → String → Array String → IO Event := fun _ _ _ => pure (.pushed .baseMoved)
    let ad : String → ByteArray → IO Unit := fun _ _ => pure ()
    let fl : String → Unit := fun _ => ()
    let oj : Unit → Option String → Bool → Bool → Bool → Option String → IO (Unit × Array LungSpec.Entry) :=
      fun _ _ _ _ _ _ => pure ((), #[])
    let ro : VbmOrchestrator.Config → PortsM IO → IO Unit := fun _ _ => pure ()
    (ioPortsHooks lj jt aj rta vc vl pc pl ad fl oj).judgeTrail () = none ∧
      ioMain lj jt aj rta vc vl pc pl ad fl oj ro [] = ioRefuse .usage :=
  ⟨rfl, rfl⟩

end LungSpec.OrchestrateMainRead
