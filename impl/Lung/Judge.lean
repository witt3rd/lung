import Lean.Data.Json
import LungSpec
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
open Lean LungSpec

namespace Lung.Judge

/-- The endpoint, measured (decision 0026): the alpha decisions endpoint, not the chat-completions one. -/
def defaultUrl : String := "https://openrouter.ai/api/alpha/decisions"

/-- The model, measured (decision 0026): a System One decisions model. -/
def defaultModel : String := "typesafe/jev-1.14"

/-- The **silence** bound of one call in milliseconds (every byte received restarts it: `substrate/http.c`): about 0.3 s is a
call, so this is ~300 times a call, and it ends a connection that stops answering. `docs/limits.md` names the harm (a hung
connection) and says it is a silence deadline, which is what the substrate enforces. -/
def defaultTimeoutMs : Nat := 100000

/-- The audit trail: one typed record per call, so thresholds can be calibrated later (the model gives no explanation). -/
def journalName : String := "judgments.jsonl"

/-- The state file's object, or `none` when it is not JSON or is not a JSON object (a list, a number, a broken file). -/
def stateOfFile (text : String) : Option Json :=
  match Json.parse text with
  | .ok j => match j with
    | .obj _ => some j
    | _ => none
  | .error _ => none

/-- The state file's text, or `none` when it cannot be read at all. -/
def readText? (path : String) : IO (Option String) := do
  try return some (← IO.FS.readFile path) catch _ => return none

/-- The one call: the set's request as `judge`'s bytes, posted to the endpoint with the bearer. `Except` on a transport
failure, a TLS refusal or a non-2xx status (`Lung.httpPost`'s contract; the substrate's message). -/
def post (url key body : String) (timeoutMs : UInt32) : IO (Except String String) := do
  try return .ok (← Lung.httpPost url key body timeoutMs) catch e => return .error (toString e)

/-- **Every question `failed`**: the answers of a call that could not be made or read — no key, no network, a non-200, a
timeout, a reply that does not decode. It is the spec's `JudgeRun.judgmentsOf` on a reply with no `answers` object, which
the spec proves is `failed` for the whole set (`JudgeRun.set_judgments_failed_witness`): the same function a good reply
goes through, so there is one path and not two. -/
def allFailed (qs : List (String × JudgeWire.Question)) : List (String × Judge.Judgment) :=
  JudgeRun.judgmentsOf "" (Json.mkObj []) qs

/-- **A call that could not be made renders every question `failed`**, whatever the set: that is the spec's fail-closed
rule applied by the one function, not a second one beside it. -/
theorem allFailed_is_judgmentsOf (qs : List (String × JudgeWire.Question)) :
    allFailed qs = JudgeRun.judgmentsOf "" (Json.mkObj []) qs := rfl

/-- Where the audit trail lives: `$LUNG_HOME/judgments.jsonl`, else `~/.lung/judgments.jsonl` (the directory is made
first; a trail that cannot be written is not a reason to fail a judgment, so a failed append is ignored). -/
def trailPath : IO String := do
  let home := (← IO.getEnv "LUNG_HOME").getD (((← IO.getEnv "HOME").getD ".") ++ "/.lung")
  pure (home ++ "/" ++ journalName)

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


/-- The timeout from the environment (`LUNG_JUDGE_TIMEOUT_MS`), read as a natural number (`LungSpec.RoleGuard.parseNat`:
unset or not a decimal is the default). A decimal too large for `Nat` reads as the default too (the toolchain's reader
gives `none`), which is the same rule every other bound in this repository follows; a value that *is* a number but does not
fit the substrate's word is refused below, not defaulted. -/
def timeoutMs : IO Nat := do
  pure (LungSpec.RoleGuard.parseNat (← IO.getEnv "LUNG_JUDGE_TIMEOUT_MS") defaultTimeoutMs)

/-- **The substrate's deadline, or the refusal**: the bound the operator set when it fits the substrate's `UInt32`
(`LungSpec.JudgeRun.deadlineOf_ok`: the same number), and `none` when it does not (`deadlineOf_none`) — the caller then
prints the usage and exits 2 rather than hand the substrate a wrapped number. -/
def deadline (n : Nat) : Option UInt32 := JudgeRun.deadlineOf n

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
  let some bound := deadline (← timeoutMs)
    | return ← emit (LungSpec.CliPlan.usageSay .judge)
  let trail ← trailPath
  let model := (← IO.getEnv "LUNG_JUDGE_MODEL").getD defaultModel
  let url := (← IO.getEnv "LUNG_JUDGE_URL").getD defaultUrl
  let key := (← IO.getEnv "OPENROUTER_API_KEY").getD ""
  let report ← readState stateFile
  let state := report.text.bind stateOfFile
  let (js, reply) ← match state with
    | none => pure (allFailed qs, none)
    | some st =>
      let r : JudgeWire.Request := JudgeRun.requestOf model st qs
      if key.isEmpty then pure (allFailed qs, none)
      else
        match ← post url key (JudgeRun.requestBody r) bound with
        | .error _ => pure (allFailed qs, none)
        | .ok body =>
          match Json.parse body with
          | .ok reply => pure (JudgeRun.judgmentsOf model reply qs, some reply)
          | .error _ => pure (allFailed qs, none)
  let usage := reply.map JudgeRun.usageOf |>.getD {}
  appendRecord trail (JudgeRun.record setName report.hash js usage)
  emit (LungSpec.CliPlan.judgeSay setName js)

end Lung.Judge
