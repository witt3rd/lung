import LungSpec.MemoryRun
import LungSpec.MemoryWiring
import LungSpec.MemoryTools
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
abbrev Transport := String → String → String → UInt32 → IO String

/-- The real transport: the substrate's HTTP request. -/
def http : Transport := fun url bearer body ms => Lung.httpPost url bearer body ms

/-- One call as the spec's programs take it: the body in, the result out; a failure is the error text, never an exception. -/
abbrev Post := String → IO (Except String String)

/-- The call with a bearer in hand: a transport failure is the error text; no bearer sends nothing (`MemoryRun.noBearerText`). -/
def poster (tr : Transport) (s : MemoryRun.Settings) (token : Option String) (body : String) : IO (Except String String) :=
  match token with
  | none => pure (.error (MemoryRun.noBearerText s.tokenEnv))
  | some t => do try return .ok (← tr s.url t body s.timeoutMs.toUInt32) catch e => return .error (toString e)

/-- **The connection**: the bearer is read from the environment variable the profile NAMES, now, and held by the returned call alone. -/
def connect (tr : Transport) (s : MemoryRun.Settings) : IO Post := do
  pure (poster tr s (MemoryRun.bearerOf (← IO.getEnv s.tokenEnv)))

/-- **Recall for the task**: one lookup per attached bank (`MemoryPlan.lookups`), the outcome the spec settles. -/
def recallTask (p : Post) (c : MemoryPlan.Config) (msg : String) : IO MemoryWire.Outcome := MemoryRun.ask p c (MemoryPlan.lookups c msg)

/-- **Search** the attached banks for a query. -/
def searchBanks (p : Post) (c : MemoryPlan.Config) (query : String) : IO MemoryWire.Outcome := MemoryRun.ask p c (MemoryRun.searches c query)

/-- **Retain** a note (`MemoryPlan.Run.note`): the key makes a retry write nothing twice. -/
def retainNote (p : Post) (c : MemoryPlan.Config) (n : MemoryPlan.Note) : IO MemoryWire.RetainOutcome := MemoryRun.retain p c n

/-! ## The two tools (slice 9, `LungSpec.MemoryTools`)

Ordinary tool ports (`Lung.Ports.ToolPort`): the machine decides whether a call may run (known, valid, granted, not a repeat: the doom-loop guard and the call breaker apply as for any tool) and the port only runs it. What each one asks, what it answers and what the journal holds
is the spec's (`MemoryTools.search`, `retainCall`); the port reads the bearer, posts, stores a text and appends a record. A call that fails is loud: one `memory.tool_unavailable` record and one `[memory] <tool> failed: ...` line (`MemoryTools.toolFailure`), while the model's result stays the fixed line. A failure of the handler itself (a store or a journal that threw) is the spec's one fixed line, never an exception. -/

/-- **`memory_search`**: the attached banks asked for the query (`MemoryTools.search`), the outcome the spec settles, rendered in the recall's fence. `conn` makes the call (`connect`: the bearer read when the tool runs, never before). -/
def searchPort (conn : IO Post) (c : MemoryPlan.Config) (append : Entry → IO Unit) : Lung.Ports.ToolPort where
  name := MemoryTools.searchName
  schema := LungSpec.JsonBridge.toLean MemoryTools.searchSchema
  valid j := MemoryTools.searchValid (LungSpec.JsonBridge.ofLean j)
  run args := do
    try MemoryTools.search (← conn) append IO.eprintln c args
    catch _ => pure (false, MemoryTools.failedLine)

/-- **`memory_retain`**: one note into the write bank (`MemoryTools.retainCall`). `count` is the number of notes this run holds (the next note's `n`; the hook that follows each intent moves it, so a note that was never intended never takes a number), `store` and `append` are
the run's own (the text stored, the journal's records), `hook` is the interpreter's (the simulated death after an intent, the test's). -/
def retainPort (conn : IO Post) (c : MemoryPlan.Config) (runId : String) (count : IO.Ref Nat) (store : String → IO Payload)
    (append : Entry → IO Unit) (hook : IO Unit) : Lung.Ports.ToolPort where
  name := MemoryTools.retainName
  schema := LungSpec.JsonBridge.toLean MemoryTools.retainSchema
  valid j := MemoryTools.retainValid (LungSpec.JsonBridge.ofLean j)
  run args := do
    try MemoryTools.retainCall store append (do count.modify (· + 1); hook) (← conn) IO.eprintln c runId (← count.get) args
    catch _ => pure (false, MemoryTools.failedLine)

/-- **The memory tools of a run** (`MemoryTools.toolsOf`): none with the switch off. -/
def portsOf (tr : Transport) (w : Option MemoryWiring.Wiring) (runId : String) (count : IO.Ref Nat) (store : String → IO Payload)
    (append : Entry → IO Unit) (hook : IO Unit) : Array Lung.Ports.ToolPort :=
  (MemoryTools.toolsOf w (fun x => searchPort (connect tr x.settings) x.config append) (fun x => retainPort (connect tr x.settings) x.config runId count store append hook)).toArray

end Lung.Memory
