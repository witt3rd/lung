import LungSpec.ClaimPlan
import LungSpec.Outcome
import LungSpec.SessionRound
/-! # PoolSession: a task's repair rounds as ONE session (decision 0030, the pool's step 2)

`pool/claim` runs a task in rounds: the worker's round, then — when the lander refuses, the finish check fails or the change
conflicts with main — a repair round, up to the host profile's `repair_rounds`. This module STATES the rules of the session
path behind the host profile key `sessions` (default off), so that they are written once, in typed data, instead of only in
the shell. **The bash does not call it** (a shell cannot call a Lean module), and nothing here is a proof about the shell:
it is the statement the shell is the boundary check of (`scripts/test_pool_claim.sh`), and the docstrings say which half is
which.

* **The switch is a host profile key, and off means off** (`sessions`, `sessions_iff`): absent, `0`, or any other text is off,
  and only `1` is on. This module decides that value; what `pool/claim` does with the off answer (its launcher and its prompt
  are the ones it always built) is the shell's, and nothing here computes it.
* **A round of a session EXTENDS the session** (`sessionRequest`, `session_extend`, `sessionRequest_sys`,
  `sessionRequest_wake`): the continuation's request carries the whole context the journal replayed as a prefix, or a higher
  epoch (an elision), which is `LungSpec.SessionRound.continue_extends`'s own statement about the machine. The structure here
  is the SHAPE of that request, and the bytes at the provider's boundary are checked, not proved, by
  `scripts/test_pool_claim.sh` (the mock sees the first request's messages as a prefix of the continuation's).
* **The failure goes back WHOLE** (`feedHeaderOf`, `wholeFailure`, `witness_whole`): the message is a short typed header — the
  kind of round and the lander's exit code, both of them the harness's own values, never a word read out of a log — followed
  by the lander's output, byte for byte. This module states the message's shape; that the harness puts the lander's COMPLETE
  output in it (and hands it over by `--message-file`, so a command line's length or a shell's quoting cannot change a byte) is
  the wiring: `pool/claim` writes the file from its own `land.log` with `cat`, and `scripts/task`'s `--continue` entry carries it.
* **The journal is ONE file for the task, and the run's end is the harness's** (`journalName`, `closeJson`, `closeAt`): rounds
  are not renamed `.rN`, and the run's end is asked for once, at the terminal state, from `lung-agent close`.

What is **not** proved here: that `pool/claim` passes `--message-file` and `close`, and that `scripts/task` continues the
session in the same work tree — the wiring, whose boundary check is `scripts/test_pool_claim.sh`; that `scripts/task` writes
its journal at `journalName` (`scripts/test_task.sh` pins that name); nor the bytes of `Outcome.toJson` (`Outcome.decode_toJson`
is the journal's own round trip). -/
namespace LungSpec
namespace PoolSession

open Lean LungSpec

/-! ## The switch -/

/-- **Does this host profile make a task one session?** Exactly the value `1` turns it on (the shape `ClaimPlan.RouteKey.on`
has); every other value, and an absent key, is off. -/
def sessions (key : Option String) : Bool :=
  match key with
  | some "1" => true
  | _ => false

/-- **An absent key is OFF**: `sessions` answers `false` for it, the value that means "the flag-off path" everywhere in this
module (that `pool/claim` then runs its old path byte for byte is the boundary check's business, not this theorem's). -/
theorem sessions_absent : sessions none = false := rfl

/-- **`0` is OFF.** -/
theorem sessions_zero : sessions (some "0") = false := rfl

/-- **`1` is ON**: the one value `sessions` answers `true` for. -/
theorem sessions_one : sessions (some "1") = true := rfl

/-- **Only `1` turns the session on**, for every value a profile can hold. -/
theorem sessions_iff (v : Option String) : sessions v = true ↔ v = some "1" := by
  cases v with
  | none => simp [sessions]
  | some s => by_cases h : s = "1" <;> simp [sessions, h]

/-! ## The failure, whole -/

/-- The kinds of round `pool/claim` repairs on: Tier 1 failed at the lander (`tier1`, exit 13), the change conflicts with main
(`conflict`, 11), the project's own check before landing failed (`check`), and a reviewer that ANSWERED blocked the landing
(`review`, exit 12 with a blocked verdict, only where the host enforces review). Each kind is the harness's own word for a
decision it made from typed data (`pool/claim`'s `repair`), never something read out of the lander's log. -/
def roundKinds : List String := ["tier1", "conflict", "check", "review"]

theorem mem_roundKinds (k : String) : k ∈ roundKinds ↔ (k = "tier1" ∨ k = "conflict" ∨ k = "check" ∨ k = "review") := by
  simp [roundKinds]

/-- **The typed header of a failure**: the kind of round and the exit code of the lander that refused, both of them the harness's
own values, then the failure's text. `0` is a round the harness decided without a lander exit of its own (a rebase that
conflicted while the lander had exited 0): the number written is the one the harness had. -/
def feedHeaderOf (kind : String) (exitCode : Nat) : String :=
  "*** REPAIR ROUND: the kind of round is " ++ kind ++ "; the lander exited " ++ toString exitCode ++ ". ***\n\n"

/-- **The whole failure as the message of a repair round**: the typed header, then the lander's output, concatenated and never
filtered. That the output a harness puts here is the lander's COMPLETE output is the harness's (`pool/claim` writes the file
from its own `land.log` with `cat`), not this function's. -/
def wholeFailure (kind : String) (exitCode : Nat) (output : String) : String :=
  feedHeaderOf kind exitCode ++ output

/-- **A failure's message IS the header and the output**: `wholeFailure` is that concatenation and nothing else, so nothing of the
output can be missing from it (a reader that wants the output back drops the header's own bytes). -/
theorem wholeFailure_eq (kind : String) (exitCode : Nat) (output : String) :
    wholeFailure kind exitCode output = feedHeaderOf kind exitCode ++ output := rfl

/-! ## The journal, and the run's end -/

/-- **The journal of the task**: one file, `task-<id>.journal` — the same name every round writes, so the hibernation image is
one journal and nothing is renamed `.rN`. The shell computes this path inline (under `LUNG_TASK_JOURNALS`, the directory
`pool/claim` hands it) and `scripts/test_task.sh` pins the name against `scripts/task`; off, `pool/claim` renames each
finished round's journal `.rN.journal`, and that is the path this one replaces. -/
def journalName (dir id : String) : String := dir ++ "/task-" ++ id ++ ".journal"

/-- **The run end's JSON, from the item's typed outcome**: `Outcome.toJson` itself, so what `close` writes decodes back to the
same outcome (`Outcome.decode_toJson`, `SessionRound.closeVerdict_closed`). The spec's kinds are not the pool's own words
(`landRefused`, `noChange`, ...), so `pool/claim` maps the item's outcome onto one of `Outcome.Kind.all` before it hands the
JSON over; a word `Kind.ofName` does not know would not decode, and `close` would refuse it (`closeVerdict_bad`) — which is
why the shell maps rather than passes a pool kind through. -/
def closeJson (o : LungSpec.Outcome.Outcome) : String := o.toJson.compress

/-- **The JSON handed to `close` is the outcome's own**, `Outcome.toJson`'s compressed form and nothing else: no sentence of the
harness's is ever the run end's data. -/
theorem closeJson_eq (o : LungSpec.Outcome.Outcome) : closeJson o = o.toJson.compress := rfl

/-- **The run's end is asked for exactly when the session is on**: the journal and the JSON to close it with, or nothing. What
then happens is `close`'s own decision (`SessionRound.closeVerdict`: a journal at a round end is closed, one that already
ended is refused and named, one not at a round end has no round to close). With the switch off nothing is asked for: the
agent's own run already wrote the run's end (`System.endReport`), as today. -/
def closeAt (on : Bool) (journal json : String) : Option (String × String) :=
  if on then some (journal, json) else none

theorem closeAt_on (journal json : String) : closeAt true journal json = some (journal, json) := rfl

/-- **Off, the harness closes nothing.** -/
theorem closeAt_off (journal json : String) : closeAt false journal json = none := rfl

/-! ## One session's rounds -/

/-- **What a round of a task IS**, by the switch: a new agent instance given a prompt (off), or one more round of the SAME
session, given the task's journal and a message. Which of the two a run takes is `roundOf`'s. -/
inductive Round where
  /-- Off: a new agent instance, given the prompt the harness built. -/
  | fresh (prompt : String)
  /-- One session: `--continue` on the task's one journal, the whole failure as the message. -/
  | continued (journal : String) (message : String)
  deriving DecidableEq, Repr

/-- **The round a task runs**, from the switch: off, a NEW instance on the prompt the shell built itself (this module does not
touch that text); on, a continuation of the task's one journal whose message is the whole failure. -/
def roundOf (on : Bool) (journal : String) (freshPrompt : String) (kind : String) (exitCode : Nat) (output : String) : Round :=
  if on then .continued journal (wholeFailure kind exitCode output)
  else .fresh freshPrompt

/-- **Off, a round is a new instance with the prompt the shell built**, unchanged by this module. -/
theorem roundOf_off (journal : String) (freshPrompt : String) (kind : String) (exitCode : Nat) (output : String) :
    roundOf false journal freshPrompt kind exitCode output = .fresh freshPrompt := rfl

/-- **On, a round is the SAME session's continuation**, with the whole failure as its message. -/
theorem roundOf_on (journal : String) (freshPrompt : String) (kind : String) (exitCode : Nat) (output : String) :
    roundOf true journal freshPrompt kind exitCode output = .continued journal (wholeFailure kind exitCode output) := rfl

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
serves that prefix from its cache is MEASURED, not proved (decision 0002; `scripts/test_pool_claim.sh` checks the bytes the
mock was shown). -/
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

The switch's witnesses are `sessions_one`/`sessions_absent` above. Below: a task's two rounds, a fresh one and a continued
one, on concrete values — the data a shape statement above is about exists. -/

/-- A brief of two lines, a failure output of three lines, and the journal name a task's one journal would have. -/
def witnessBrief : String := "intent: add the outline tool\ndone-when: it is in the pool"

def witnessOutput : String := "FAIL: tier1: two warnings\nscripts/tier1.sh: exit 13\nthe lander's whole output"

def witnessJournal : String := journalName "/scratch/runs" "item-7"

/-- **The rounds of a task under the switch, on concrete values**: a round with the flag off is a new instance on the prompt
the shell built, and a repair round with the flag on is the SAME journal continued with the typed header and the whole output
— the data `roundOf_off`/`roundOf_on` are about exists. -/
theorem witness_rounds :
    roundOf false witnessJournal witnessBrief "tier1" 13 witnessOutput = .fresh witnessBrief ∧
      roundOf true witnessJournal witnessBrief "tier1" 13 witnessOutput
        = .continued witnessJournal (feedHeaderOf "tier1" 13 ++ witnessOutput) :=
  ⟨rfl, rfl⟩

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

/-- The concrete run end of the witness: the outcome JSON of `done`, written as `Outcome.toJson` writes it (`done` carries its
`evidence` list, empty here). -/
def witnessCloseJson : String := "{\"evidence\":[],\"outcome\":\"done\"}"

/-- **The run's end is asked for on the switch and for nothing else** (`closeAt`'s two cases, on the concrete journal and JSON). -/
theorem witness_close :
    closeAt true witnessJournal witnessCloseJson = some (witnessJournal, witnessCloseJson) ∧
      closeAt false witnessJournal witnessCloseJson = none :=
  ⟨rfl, rfl⟩

end PoolSession
end LungSpec
