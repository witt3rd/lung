import LeanJson.Compat
import LungSpec.CliPlan
import LungSpec.JudgeRead
import LungSpec.JudgeRun
import LungSpec.Questions
import Lung.Http
import Lung.Durable
import Lung.Breaker
/-! `lung-agent judge SET STATEFILE`: the decision model asked one set of typed questions (decision 0026), over the one
HTTP request this repository has (`Lung.httpPost`, `substrate/http.c`: no new C).

What is the spec's, and not this file's: the set of questions a name selects (`LungSpec.Questions.set`), the request's body
(`LungSpec.JudgeWire.Request.toJson`), the reading of the reply (`JudgeWire.decode`, `judgmentOf`), the judgments of a whole
set (`LungSpec.JudgeRun.judgmentsOf`), the usage and the audit record (`JudgeRun.usageOf`, `JudgeRun.record`) and the line
(`JudgeRun.judgeLine`). This file only moves bytes and files: it reads the state file, sends the request, and appends the
record. **Nothing here reads the reply's text**: the only reading of a reply is `JudgeWire.decode`.

**It never throws.** A missing key, no network, a non-200 answer, a timeout, a reply that does not decode, an unreadable
state file — each of them gives `failed` for **every** question of the set (the spec's fail-closed rule); the record keeps
what the call did report and nothing else (`usage` is `none` when the call never happened, and the record's `cost_pico`,
`input_tokens` and `output_tokens` are then JSON `null`, never `0`: `LungSpec.JudgeRun.record_cost_absent`,
`record_tokens_absent` — decision 0032's "an unpriceable call is never zero" is kept in the record too). A call that could
not be made exits 0 and says so in its line, never non-zero with no line to read. Its two refusals are the grammar's and
print the usage on stderr with exit 2: a set name the table does not hold, and a **bound the substrate cannot be given**
(`LUNG_JUDGE_TIMEOUT_MS` above 2^32 - 1 ms), because a wrapped bound would silently replace the one the operator set
(`LungSpec.JudgeRun.deadlineOf_none`).

The environment names this file reads, and nothing else:
* `LUNG_JUDGE_URL` — the endpoint (default the measured one, below).
* `OPENROUTER_API_KEY` — the bearer. A call with no key fails closed and calls nothing.
* `LUNG_JUDGE_MODEL` — the model (default `typesafe/jev-1.14`).
* `LUNG_JUDGE_TIMEOUT_MS` — the **silence** deadline of one call (`substrate/http.c`: every byte received restarts it, and in
  an event stream only a `data:` event does), and the only number in this file (a hung connection; named in
  `docs/limits.md`). A call takes about 0.3 s. A value that does not fit the substrate's 32-bit word is refused with the
  usage on stderr and exit 2 (`LungSpec.JudgeRun.deadlineOf`): never wrapped into some other bound, never replaced by the
  substrate's 120 s default.
* `LUNG_HOME` — where `judgments.jsonl` (the audit trail) is appended. -/
open LeanJson.Compat LungSpec

namespace Lung.Judge

/-- The state file's text, or `none` when it cannot be read at all. -/
def readText? (path : String) : IO (Option String) := do
  try return some (← IO.FS.readFile path) catch _ => return none

/-- The one call: the set's request as `judge`'s bytes, posted to the endpoint with the bearer. `Except` on a transport
failure, a TLS refusal or a non-2xx status (`Lung.httpPost`'s contract; the substrate's message). The only `httpPost` in a
`try` of the judge's closure. -/
def post (url key body : String) (timeoutMs : UInt32) : IO (Except String String) := do
  try return .ok (← Lung.httpPost url key body timeoutMs) catch e => return .error (toString e)

/-- **The one judge call, for every caller** (`lung-agent judge`, the router, the money step, the orchestrator's port): the body
the spec chose to send (`JudgeRead.requestFor`, `none` when no call is made) posted through `post`, and the reply as the spec
reads it (`JudgeRead.replyOf`: a transport failure and a body that is not JSON are the same thing, no reply). -/
def send (url key : String) (bound : UInt32) (body : Option String) : IO (Option Json) := do
  let sent ← body.mapM fun b => post url key b bound
  pure (sent.bind JudgeRead.replyOf)

/-- **The judge's configuration from the environment**: the four words (`LUNG_JUDGE_MODEL`, `LUNG_JUDGE_URL`,
`OPENROUTER_API_KEY`, `LUNG_JUDGE_TIMEOUT_MS`) read once, and every default is the spec's (`JudgeRead.configOf`). -/
def config : IO JudgeRead.Config := do
  let cfg := JudgeRead.configOfEnv (← JudgeRead.envNames.mapM fun n => (IO.getEnv n : IO (Option String)))
  let fileText ← match ← IO.getEnv "LUNG_CREDENTIAL_FILE" with
    | some p => readText? p
    | none => pure none
  pure (JudgeRead.withFileKey cfg fileText)

/-- Where the audit trail lives: `$LUNG_HOME/judgments.jsonl`, else `~/.lung/judgments.jsonl` (the directory is made
first; a trail that cannot be written is not a reason to fail a judgment, so a failed append is ignored). -/
def trailPath : IO String := do
  pure (JudgeRead.trailOf (← IO.getEnv "LUNG_HOME") (← IO.getEnv "HOME"))

/-- **Append one record to the audit trail**, durably (`Lung.appendDurable`: write, fsync, fsync of the directory). A
failure to append is ignored: the judgment the caller asked for is the line on stdout, and a read-only home must not turn a
good judgment into a failed one. -/
def appendRecord (path : String) (j : Json) : IO Unit := do
  try
    IO.FS.createDirAll ((System.FilePath.mk path).parent.getD ".")
    Lung.appendDurable path (j.compress ++ "\n").toUTF8
  catch _ => pure ()

/-- The hash of the state's text: what the audit record keeps instead of the state (the state itself can be large and can
hold what should not be duplicated; the hash is enough to tell two calls' states apart). -/
def stateHash (text : String) : String := Lung.sha256Hex text

/-- **What was read of the state file**, as the spec's report: the text and the hash of exactly that text when the file could
be read (`LungSpec.JudgeRun.stateReport_ofText`), and no text and no hash when it could not (`stateReport_absent_hash`). A
file that could not be read is an absence, never the empty string: the two hash differently. -/
def readState (path : String) : IO JudgeRun.StateReport := do
  match ← readText? path with
  | some text => return .ofText text stateHash
  | none => return .absent


/-- What a command printed and the exit code it ends with: the spec's words (`LungSpec.CliPlan.Output`) on stdout and
stderr, in that order. It is `CoreMain.emit`'s one line (`CoreMain` imports this module, so the other direction is a
cycle); the plan's wording is the spec's, this is only the printing. -/
def emit (o : LungSpec.CliPlan.Output) : IO UInt32 := do
  o.err.forM IO.eprintln
  o.out.forM IO.println
  pure o.exit.toUInt32

/-- **`lung-agent judge SET STATEFILE`**: the set's questions, asked once, and the line. Every failure is `failed` for the
whole set (never an exception, never a guess), and one typed record of the call is appended to `$LUNG_HOME/judgments.jsonl`.
The words are the spec's (`LungSpec.CliPlan.judgeSay`): the line on stdout, exit 0 whatever the judgments say, so a caller
reads the answers as it reads `outcome` and `review`. A set the table does not name, and a `LUNG_JUDGE_TIMEOUT_MS` that
does not fit the substrate's word, each print the usage on stderr and exit 2 (`LungSpec.CliPlan.usageSay`) with nothing
asked and no record written. -/
def run (setName stateFile : String) : IO UInt32 := do
  let some qs := LungSpec.Questions.set setName
    | return ← emit (LungSpec.CliPlan.usageSay .judge)
  -- A bound the substrate cannot be given is refused here, before anything is read or sent: never wrapped, never
  -- replaced by the substrate's default (`LungSpec.JudgeRun.deadlineOf_none`).
  let cfg ← config
  let some bound := cfg.deadline
    | return ← emit (LungSpec.CliPlan.usageSay .judge)
  let trail ← trailPath
  let report ← readState stateFile
  let reply ← send cfg.url cfg.key bound (JudgeRead.requestFor cfg.model cfg.key (JudgeRead.stateOfText report.text) qs)
  let (js, usage) := JudgeRead.settleReply cfg.model qs reply
  appendRecord trail (JudgeRun.record setName report.hash js usage)
  emit (LungSpec.CliPlan.judgeSay setName js)

end Lung.Judge
