import LungSpec.Outcome
import LungSpec.SessionRound
import LungSpec.DispatchRunRead
/-! # PoolSession: a task's repair rounds as ONE session (decision 0030, the pool's step 2)

A task runs in rounds: the worker's round, then — when the lander refuses, the finish check fails or the change conflicts with
main — a repair round. This module STATES the rules of the session path, so that they are written once, in typed data, instead
of only in the orchestrator or shell. **Nothing here is a proof about a shell**; it is the statement of the session shape, and
the docstrings say which half is which.

* **A round of a session EXTENDS the session** (`sessionRequest`, `session_extend`, `sessionRequest_sys`,
  `sessionRequest_wake`): the continuation's request carries the whole context the journal replayed as a prefix, or a higher
  epoch (an elision), which is `LungSpec.SessionRound.continue_extends`'s own statement about the machine. The structure here
  is the SHAPE of that request, and the bytes at the provider's boundary are checked, not proved, by
  `scripts/test_session.sh`.
* **The failure goes back WHOLE** (`feedHeaderOf`, `wholeFailure`, `witness_whole`): the message is a short typed header — the
  kind of round and the lander's exit code, both of them the harness's own values, never a word read out of a log — followed
  by the lander's output, byte for byte. This module states the message's shape; that the harness puts the lander's COMPLETE
  output in it (and hands it over by `--message-file`, so a command line's length or a shell's quoting cannot change a byte) is
  the wiring (`scripts/task`'s `--continue` entry carries it).
* **The journal is ONE file for the task, and the run's end is closed once** (`journalName`, `closeJson`): rounds are not
  renamed `.rN`, and the run's end is asked for once, at the terminal state, from `lung-agent close`.

What is **not** proved here: that `scripts/task` continues the session in the same work tree and writes its journal at
`journalName` (`scripts/test_task.sh` pins that name); nor the bytes of `Outcome.toJson` (`Outcome.decode_toJson` is the
journal's own round trip). -/
namespace LungSpec
namespace PoolSession

open LungSpec

/-! ## The failure, whole -/

/-- The kinds of round a task repairs on: Tier 1 failed at the lander (`tier1`, exit 13), the change conflicts with main
(`conflict`, 11), the project's own check before landing failed (`check`), and a reviewer that ANSWERED blocked the landing
(`review`, exit 12 with a blocked verdict, only where the host enforces review). Each kind is the harness's own word for a
decision it made from typed data, never something read out of the lander's log. -/
def roundKinds : List String := ["tier1", "conflict", "check", "review"]

theorem mem_roundKinds (k : String) : k ∈ roundKinds ↔ (k = "tier1" ∨ k = "conflict" ∨ k = "check" ∨ k = "review") := by
  simp [roundKinds]

/-- **The typed header of a failure**: the kind of round and the exit code of the lander that refused, both of them the harness's
own values, then the failure's text. `0` is a round the harness decided without a lander exit of its own (a rebase that
conflicted while the lander had exited 0): the number written is the one the harness had. -/
def feedHeaderOf (kind : String) (exitCode : Nat) : String :=
  "*** REPAIR ROUND: the kind of round is " ++ kind ++ "; the lander exited " ++ toString exitCode ++ ". ***\n\n"

/-- **The whole failure as the message of a repair round**: the typed header, then the lander's output, concatenated and never
filtered. That the output a harness puts here is the lander's COMPLETE output is the harness's, not this function's. -/
def wholeFailure (kind : String) (exitCode : Nat) (output : String) : String :=
  feedHeaderOf kind exitCode ++ output

/-- **A failure's message IS the header and the output**: `wholeFailure` is that concatenation and nothing else, so nothing of the
output can be missing from it (a reader that wants the output back drops the header's own bytes). -/
theorem wholeFailure_eq (kind : String) (exitCode : Nat) (output : String) :
    wholeFailure kind exitCode output = feedHeaderOf kind exitCode ++ output := rfl

/-! ## The journal, and the run's end -/

/-- **The journal of the task**: one file, `task-<id>.journal` — the same name every round writes, so the hibernation image is
one journal and nothing is renamed `.rN`. `scripts/test_task.sh` pins this name against `scripts/task`. -/
def journalName (dir id : String) : String := dir ++ "/task-" ++ id ++ ".journal"

/-- **The run end's JSON, from the item's typed outcome**: `Outcome.toJson` itself, so what `close` writes decodes back to the
same outcome (`Outcome.decode_toJson`, `SessionRound.closeVerdict_closed`). -/
def closeJson (o : VbmWork.Outcome) : String := o.toJson.compress

/-- **The JSON handed to `close` is the outcome's own**, `Outcome.toJson`'s compressed form and nothing else: no sentence of the
harness's is ever the run end's data. -/
theorem closeJson_eq (o : VbmWork.Outcome) : closeJson o = o.toJson.compress := rfl

/-- `pool/README.md`, session rounds: “when the item reaches its terminal state the harness
writes the run's end ONCE”. Use the final dispatcher report, not the last agent round or
an inference from a commit. The dispatcher carries `citations`, the journal `evidence`.
Only a session awaiting closure may accept this record. This is not recipient acceptance. -/
def terminalRecord (log : List Entry) (report : Option LeanJson.Compat.Json) : Option Entry := do
  let r ← (DispatchRunRead.reportOf (← report)).toOption
  guard (r.outcome.ok && Session.phase log == .roundEnded && (Outcome.outcomeOf log).isNone)
  return Outcome.record r.outcome

/-- A write always carries exactly the reported outcome, including citations. A missing
report, ongoing round or previously closed journal cannot produce a write. -/
theorem terminalRecord_origin (es : List Entry) (j : Option LeanJson.Compat.Json) (e : Entry)
    (h : terminalRecord es j = some e) :
    ∃ r, (j.bind fun raw => (DispatchRunRead.reportOf raw).toOption) = some r ∧
      Session.phase es = .roundEnded ∧ Outcome.outcomeOf es = none ∧ e = Outcome.record r.outcome := by
  cases j with
  | none => simp [terminalRecord] at h
  | some raw =>
    cases hr : (DispatchRunRead.reportOf raw).toOption with
    | none => simp [terminalRecord, hr] at h
    | some r =>
      refine ⟨r, hr, ?_⟩
      simp [terminalRecord, hr, Option.bind_eq_some_iff, guard] at h
      grind

private def finishedRound := [Session.roundRecord (.done [])]
private def refused := VbmWork.Outcome.blocked .runFailed "validation failed" [⟨"call", "span"⟩]
private def refusedReport := some (DispatchRunRead.reportJson ⟨refused, none⟩)
example : terminalRecord finishedRound refusedReport = some (Outcome.record refused) := by rfl
example : terminalRecord [] refusedReport = none := by rfl
example : terminalRecord finishedRound none = none := rfl

/-! ## One session's rounds -/

/-- **A continuation round of a task**: `--continue` on the task's one journal, with the whole failure as the message. -/
structure Continuation where
  journal : String
  message : String
  deriving DecidableEq, Repr

/-- **The continuation round a task runs**: a continuation of the task's one journal whose message is the whole failure. -/
def continuationOf (journal : String) (kind : String) (exitCode : Nat) (output : String) : Continuation :=
  ⟨journal, wholeFailure kind exitCode output⟩

/-- **A continuation round carries the task's journal and the whole failure as its message.** -/
theorem continuationOf_eq (journal : String) (kind : String) (exitCode : Nat) (output : String) :
    continuationOf journal kind exitCode output = ⟨journal, wholeFailure kind exitCode output⟩ := rfl

/-- The request a round's agent sends, abstractly: a context, an epoch, the system text and the tools. -/
structure Request where
  context : List String
  epoch : Nat
  sys : String
  tools : List String
  deriving DecidableEq, Repr

/-- **A continuation's request**, from the context the journal replayed and the message the harness wrote: the message is
APPENDED to the context (the one new block `SessionRound.continue_extends` fits in). -/
def sessionRequest (sent : Request) (message : String) : Request :=
  { sent with context := sent.context ++ [message] }

/-- **A session's next request EXTENDS the one before it**: the previous request's context is a prefix of the next one's. Nothing
the worker was shown is dropped (the message is the one block added), so the worker keeps what it tried. Whether the provider
serves that prefix from its cache is MEASURED, not proved (decision 0002; `scripts/test_session.sh` runs the real binary). -/
theorem session_extend (sent : Request) (message : String) :
    sent.context <+: (sessionRequest sent message).context := by
  simp [sessionRequest]

/-- **The shape keeps what the session was spawned with**: a continuation leaves the system text and the tools of the request it
extends as they were (the same profile; 0030's stated limitation is that the profile comes from the continuation's spawn, not
from the journal). -/
theorem sessionRequest_sys (sent : Request) (message : String) :
    (sessionRequest sent message).sys = sent.sys ∧ (sessionRequest sent message).tools = sent.tools :=
  ⟨rfl, rfl⟩

/-- **A continuation's first request extends the context the journal replayed**: stated as the machine's own disjunction is
(`SessionRound.continue_extends`: a prefix, or a higher epoch on an elision) on this module's abstract request. The machine's
statement is about a delivered message; this is its shape, and the handler that performs it (`CoreMain.continueSession`) is
wiring, not proof. -/
theorem sessionRequest_wake (sent : Request) (message : String) :
    sent.context <+: (sessionRequest sent message).context ∨ sent.epoch < (sessionRequest sent message).epoch :=
  Or.inl (session_extend sent message)

/-! ## Not vacuous: the values a claim can hold

Below: a task's continuation round on concrete values — the data the shape statements above are about exists. -/

/-- A failure output of three lines and the journal name a task's one journal would have. -/
def witnessOutput : String := "FAIL: tier1: two warnings\nscripts/tier1.sh: exit 13\nthe lander's whole output"

def witnessJournal : String := journalName "/scratch/runs" "item-7"

/-- **A repair round on concrete values**: the SAME journal continued with the typed header and the whole output — the data
`continuationOf_eq` is about exists. -/
theorem witness_continuation :
    continuationOf witnessJournal "tier1" 13 witnessOutput
      = ⟨witnessJournal, feedHeaderOf "tier1" 13 ++ witnessOutput⟩ := rfl

/-- **The two rounds' requests, on concrete values**: the continuation's context is the first request's context with round 2's
whole failure appended, so the first is a prefix of it — the case `session_extend` is about, with the system text and the
tools kept. -/
theorem witness_extend :
    let first : Request := ⟨["the brief", "the system prompt"], 0, "sys", ["python", "finish"]⟩
    let second := sessionRequest first (wholeFailure "tier1" 13 witnessOutput)
    first.context <+: second.context ∧ second.sys = first.sys ∧ second.tools = first.tools ∧
      second.context = first.context ++ [wholeFailure "tier1" 13 witnessOutput] := by
  intro first second
  refine ⟨session_extend first _, (sessionRequest_sys first _).1, (sessionRequest_sys first _).2, rfl⟩

/-- **A failure's output is in the message with nothing of it missing**: the message is the typed header followed by the output
byte for byte, and its length is the two lengths added — on a concrete failure (`tier1`, exit 13). -/
theorem witness_whole (kind : String) (exitCode : Nat) (out : String) :
    wholeFailure kind exitCode out = feedHeaderOf kind exitCode ++ out ∧
      (wholeFailure kind exitCode out).length = (feedHeaderOf kind exitCode).length + out.length := by
  refine ⟨rfl, ?_⟩
  simp [wholeFailure, String.length_append]



end PoolSession
end LungSpec
