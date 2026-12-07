import LungSpec.MemoryRun
import LungSpec.MemoryWiring
import LungSpec.MemoryTools
import LungSpec.MemoryObs
import LungSpec.MemoryRecallJudge
import LungSpec.MemoryPromote
import Lung.Http
import Lung.Ports
/-! `Lung.Memory`: the memory provider (`lung-memory/1`, `LungSpec.MemoryWire`) reached through the one HTTP request this repository has (`Lung.httpPost`, `substrate/http.c`): no new C, no new extern.
Wired by `CoreMain` (the recall and the retain, slices 7 and 8) and `Roles.buildEnv` (the two tools, slice 9).

What is the spec's, and not this file's: every decision (`LungSpec.MemoryRun`): which requests may be sent (`askPlan`, `retainPlan`), what a failed call is (`reasonOfError`), what a reply is (`recallReplyOf`, `retainReplyOf`),
what survives (`askOutcome`: ZDR, scope, the merge) and the host profile's keys (`settingsOf`). This file only moves bytes: it reads the bearer from the environment variable the profile NAMES, posts, and hands the result to the spec.
**It never throws and never prints**: a failure is a typed `unavailable` outcome; the bearer goes to the transport and to nothing else (the spec's programs have no bearer among their inputs, so no outcome can hold it).

**Trusted** (the trust-ledger entry, `module:Lung.Memory`, lands with the wiring slice: the gate derives its required keys from what `lung-agent` reaches, and an unwired module is not reached, so an entry now would be padding and fail): H1-H5 of the C
client (docs/trust-boundary.md), that the provider reports a record's bank truthfully (the scope check compares the bank it SAYS), and that it tells the truth about retention (the zero-data-retention attestation is its claim). Not assumed for safety: that it ranks
well, that its records are true, that it answers at all, or that its text is harmless (a fenced quotation, `MemoryWire.fence_unforgeable`; it cannot prompt, `memory_cannot_prompt`). The provider's URL is data in the host profile, never a literal here.

The only number is the silence deadline (`memory_timeout_ms` in the host profile: the transport's, every byte received restarts it; the harm it prevents is a hung connection holding the run's start; `docs/limits.md`). -/
open LungSpec

namespace Lung.Memory

/-- One POST: the url, the bearer, the body, the silence deadline in ms (`Lung.httpPost`'s shape). The seam the conformance suite replaces with an in-process provider. -/
abbrev Transport := MemoryRun.TransportM IO

/-- The real transport: the substrate's HTTP request. -/
def http : Transport := fun url bearer body ms => Lung.httpPost url bearer body ms

/-- One call as the spec's programs take it: the body in, the result out; a failure is the error text, never an exception. -/
abbrev Post := MemoryRun.PostM IO

private abbrev ioHooks :
    MemoryRun.MemoryIOHooks MemoryWiring.Wiring Entry Payload Lung.Ports.ToolPort :=
  MemoryRun.mkMemoryIOHooks
    MemoryObs.obsEntryOfCall
    (fun w => w.config)
    (fun w => w.settings)
    (fun conn c append say' => MemoryTools.searchPortM conn c append say')
    (fun conn c runId nextCount incCount store append say' hook =>
      MemoryTools.retainPortM conn c runId nextCount incCount store append say' hook)
    (fun w s r => MemoryTools.toolsOf w s r)

/-- The call with a bearer in hand: a transport failure is the error text; no bearer sends nothing (`MemoryRun.noBearerText`). -/
abbrev poster : Transport → MemoryRun.Settings → Option String → String → IO (Except String String) :=
  MemoryRun.ioPoster

/-- **The connection**: the bearer is read from the environment variable the profile NAMES, now, and held by the returned call alone. -/
abbrev connect : Transport → MemoryRun.Settings → IO Post :=
  MemoryRun.ioConnect ioHooks

/-- Wrap a `Post` call with monotonic timing (`IO.monoMsNow`) and `MemoryObs` journal accounting (`memory.call`). -/
abbrev observePost : Bool → List String → (Entry → IO Unit) → Post → Post :=
  MemoryRun.ioObservePost ioHooks

/-- **The connection, with `memory.call` accounting**: reads the bearer, times each POST, and appends a `MemoryObs` record to the journal. -/
abbrev connectObserved : Transport → Bool → List String → (Entry → IO Unit) → MemoryRun.Settings → IO Post :=
  MemoryRun.ioConnectObserved ioHooks

/-- **The connection for an optional wiring**: records `memory.call` when `w` is present, otherwise plain `connect`. -/
abbrev connectFor : Transport → Option MemoryWiring.Wiring → (Entry → IO Unit) → MemoryRun.Settings → IO Post :=
  MemoryRun.ioConnectFor ioHooks

/-- **Recall for the task**: one lookup per attached bank (`MemoryPlan.lookups`), the outcome the spec settles. -/
abbrev recallTask : Post → MemoryPlan.Config → String → IO MemoryWire.Outcome :=
  MemoryRun.ioRecallTask

/-- **Search** the attached banks for a query. -/
abbrev searchBanks : Post → MemoryPlan.Config → String → IO MemoryWire.Outcome :=
  MemoryRun.ioSearchBanks

/-- **Retain** a note (`MemoryPlan.Run.note`): the key makes a retry write nothing twice. -/
abbrev retainNote : Post → MemoryPlan.Config → MemoryPlan.Note → IO MemoryWire.RetainOutcome :=
  MemoryRun.ioRetainNote

/-- **Filter revoked recall candidates** (`MemoryPromote.filterRevoked`). -/
abbrev filterRevoked : List MemoryPromote.RevokedEntry → List MemoryWire.Record → List MemoryWire.Record :=
  MemoryPromote.filterRevoked

/-- **Filter judged recall candidates** (`MemoryWiring.judgedRecallFilter`): removes revoked notes then applies `MemoryRecallJudge.injectedSet`. -/
abbrev judgedFilter : MemoryWiring.JudgedRecallConfig → List MemoryWire.Record → List MemoryRecallJudge.CandidateAnswer → List MemoryWire.Record :=
  MemoryWiring.judgedRecallFilter

/-- **Render judged recall output** (`MemoryWiring.judgedRecallOutcome`): `none` when nothing survives, else admitted block. -/
abbrev judgedOutcome : MemoryWiring.JudgedRecallConfig → Nat → List MemoryWire.Record → List MemoryRecallJudge.CandidateAnswer → Option String :=
  MemoryWiring.judgedRecallOutcome

/-- **Decode recall-judge answers** (`MemoryRecallJudge.answersOfReply`). -/
abbrev judgedAnswers : String → List MemoryWire.Record → LeanJson.Compat.Json → List MemoryRecallJudge.CandidateAnswer :=
  MemoryRecallJudge.answersOfReply

/-! ## The two tools (slice 9, `LungSpec.MemoryTools`)

Ordinary tool ports (`Lung.Ports.ToolPort`): the machine decides whether a call may run (known, valid, granted, not a repeat: the doom-loop guard and the call breaker apply as for any tool) and the port only runs it. What each one asks, what it answers and what the journal holds
is the spec's (`MemoryTools.search`, `retainCall`); the port reads the bearer, posts, stores a text and appends a record. A call that fails is loud: one `memory.tool_unavailable` record and one `[memory] <tool> failed: ...` line (`MemoryTools.toolFailure`), while the model's result stays the fixed line. A failure of the handler itself (a store or a journal that threw) is the spec's one fixed line, never an exception. -/

/-- **`memory_search`**: the attached banks asked for the query (`MemoryTools.search`), the outcome the spec settles, rendered in the recall's fence. `conn` makes the call (`connect`: the bearer read when the tool runs, never before). -/
abbrev searchPort : IO Post → MemoryPlan.Config → (Entry → IO Unit) → Lung.Ports.ToolPort :=
  MemoryRun.ioSearchPort ioHooks

/-- **`memory_retain`**: one note into the write bank (`MemoryTools.retainCall`). `count` is the number of notes this run holds (the next note's `n`; the hook that follows each intent moves it, so a note that was never intended never takes a number), `store` and `append` are
the run's own (the text stored, the journal's records), `hook` is the interpreter's (the simulated death after an intent, the test's). -/
abbrev retainPort : IO Post → MemoryPlan.Config → String → IO.Ref Nat → (String → IO Payload) →
    (Entry → IO Unit) → IO Unit → Lung.Ports.ToolPort :=
  MemoryRun.ioRetainPort ioHooks

/-- **The memory tools of a run** (`MemoryTools.toolsOf`): none with the switch off; each call records `memory.call`. -/
abbrev portsOf : Transport → Option MemoryWiring.Wiring → String → IO.Ref Nat → (String → IO Payload) →
    (Entry → IO Unit) → IO Unit → Array Lung.Ports.ToolPort :=
  MemoryRun.ioPortsOf ioHooks

end Lung.Memory
