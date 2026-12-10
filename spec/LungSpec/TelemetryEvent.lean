import LeanJson.Compat
/-! # LungSpec.TelemetryEvent: the typed event every part of the harness emits, with its encoding and proofs (decision 0070 V1, V2, V9; 0054 principle 1)

One event is an **envelope** (who, where, when: tenant, run, item, instance, image digest, lung commit, a 1-based `seq` within the run, an epoch-millisecond `at`) and one **kind** from a CLOSED list (a state change, a tool call, a model call, a gate step, a lease event, a resource
sample, an infrastructure failure with its typed reason, a landing, a block, a verbatim log line, and the COUNTED-LOSS event). The module also states the one JSON object an event is written as, the **fail-closed decoder** that reads it back, and the proofs that tie them.
The specification names no vendor, no cloud, no storage product, no machine and no person: the consumers are PORTS (an `analytical sink`, an `object store`, a `queue`).
Every number that is a design choice (a sampling interval, a batch size, a retention) is a field or a parameter the caller supplies; the only constant is the format's own `currentVersion`. Time is an INPUT (`Nat`, epoch milliseconds); no clock, no float, no randomness, no model.

## What is proved (every theorem has a witness below it)

* **Round trip** (`decode_encode`): `decode (encode e) = .ok e` for every WELL FORMED event (`Event.ok`: the known version, a non-empty tenant, a positive `seq`, a decimal cost). It is proved over all eighteen kinds and the five infrastructure reasons (by cases), and `roundtrip_witnesses`
  names one event per kind with its well-formedness shown by `decide`. `encode_injective`: two well formed events with the same encoding are equal.
* **Fail closed** (`decode`): the decoder reads the fields in the documented order and stops at the FIRST fault with a distinct constructor of `Refusal`, naming the path: `notObject`, `missing`, `wrongType`, `unknownVersion`, `emptyTenant`, `seqZero`, `unknownKind`, `unknownReason`,
  `unknownStream`, `badDecimal`. Nothing is defaulted: an absent optional cost is the explicit `null`, an unpriced call is never a zero, and `unknown` (the infrastructure reason) is a value that must be written, never what a missing field turns into.
  Witnesses refuse an unknown kind, a zero `seq`, an empty tenant, an unknown version, a missing field, a wrong type and a non-object.
* **Key order** (`Event.keys`, `keys_envelope_prefix`): `encode` writes the keys in ONE fixed order (`version tenant run item instance image commit seq at kind`, then the kind's fields: see `Kind.fields`); `Event.line` is the text in that order (a Lean `Json` object sorts its own keys,
  as `ChatTrace.toJson` notes, so the text is built). Witnesses: the `Event.keys` examples under Key order (that the toolchain's `Json.compress` renders a member as given is not checked here).
* **Dedupe** (`dedupeKey`, `conflicts`, `resolve`): events are delivered at least once; two events with the same `(run, seq)` are the SAME event or a `Conflict` (`same_or_conflict`), never two facts (`resolve_same`, `resolve_conflict`, `resolve_distinct` with a witness for each case).

Not proved: that `Json.compress` and `Json.parse` are inverse on text (the toolchain, as in every codec here); that a sink delivers each event or that an emitter numbers its run without gaps (a gap is what a `loss` event and a metric over `seq` report, a later item); that the fields hold what their names say (a
`commit` is any string; the sink's conformance suite checks the digest's shape, if the operator wants it: a grammar, never prose). A decimal cost is checked as digits only; its canonical form (no leading zero) is the emitter's.

## The key names are a format WE define and the wire contract of the telemetry

Keys: `version tenant run item instance image commit seq at kind`, then by kind: `claimed`: `lease`; `prepared`: `seconds`; `roundStarted`: `n`; `roundEnded`: `n outcome`; `toolCall`: `name millis exitCode resultBytes`;
`modelCall`: `model promptTokens cachedTokens outputTokens costPico millis` (`costPico` is a decimal STRING or `null`); `gateStep`: `name millis exitCode summary`; `reaped`: `scope`; `resourceSample`: `memoryBytes cpuMillis diskBytes group`;
`infraFailure`: `reason` and, for `exited`, `status`; `landed`: `sha`; `blocked`: `blockKind` (the constructor's `kind` field: `kind` is the discriminator); `log`: `stream n text`; `loss`: `count lossKind`; `memoryCall`: `memOp scope memOutcome` (and `memReason` when `memOutcome` is `unavailable`) `memRetention count resultBytes millis costPico`. `enqueued`, `leaseBeat` and `leaseLapsed` have no fields.

## Decision 0070's visibility requirements and what carries each

| requirement | carried by | what this type CANNOT carry |
|---|---|---|
| **V1** flight record per run, reconstructable from storage alone: enqueue, claim, prepare, rounds, gate steps, land or outcome, with times, instance id and image digest | `enqueued`, `claimed`, `prepared`, `roundStarted`, `roundEnded`, `gateStep`, `landed`, `blocked`; the envelope's `at`, `instance`, `image`, `seq` | Completeness: an event cannot say that no other event exists. A missing event shows as a gap in `seq` or a `loss` count (the reader's metric, a later item). An `enqueued` event is written before a worker exists: its `run` is the id the enqueuer assigns, its `instance` the enqueuer's own |
| **V2** typed events for every state change, tool call (name, duration, exit, result size), model call (model, tokens, cache, priced cost, latency), gate step, lease event (claim, beat, lapse, reap), resource sample, infrastructure failure with its reason | all the kinds: `toolCall`, `modelCall` (`cachedTokens`, `costPico`, `millis`), `gateStep`, `claimed`/`leaseBeat`/`leaseLapsed`/`reaped`, `resourceSample`, `infraFailure (reason : InfraReason)` | The gate step's `summary` is CARRIED TEXT, not a typed summary: a typed summary is the gate's own typed record, kept by reference; no code decides on it. The sampling INTERVAL is the profile's (data), not an event field: a sample is one event. A provider's reason that is none of the four named ones is `unknown`, an explicit value |
| **V3** the whole journal is kept, hash chain checked, readable by the supervisor only | not carried, on purpose (0054 principle 7: prompts are not telemetry; the journal is evidence by reference) | The type has no prompt, no journal body and no chain: the hash chain is the journal's (`vbm-journal`, used by the evidence port); a telemetry event is at-least-once with a dedupe key, so no chain is derived here. Access control is the store's |
| **V4** verbatim stdout and stderr per run, never parsed | `log (stream : LogStream) (n : Nat) (text : String)`: the text is carried whole, `n` is the position in that stream | The complete text per run in the object store (evidence); only what the sink was given is here. A line the sink could not take is a `loss` |
| **V5** typed answers by proved functions in `spec/` | the INPUTS of them: `blocked (kind)` (stuck and why), `modelCall` (cost per item and hour, cache hit rate), `enqueued` and `claimed` with `at` (queue depth, enqueue-to-claim latency), `gateStep.millis`, `prepared` and the first `modelCall`'s `at` (start-to-first-model-call), `infraFailure` (failure taxonomy), `landed` | The functions themselves: they are a later module over lists of `Event`. "What is running now" needs the set of workers that have no end event: a metric, not a field |
| **V6** a live tail of a run and of the fleet | the order within a run (`seq`, `at`) and the dedupe key | The tail itself (a stream, a subscription): a sink port |
| **V7** alerts are a function of typed metrics plus a delivery port | the inputs of those metrics (`blocked`, `infraFailure`, `loss`, `leaseLapsed`) | The alert and its delivery |
| **V8** no failure silent, none needs a host | `infraFailure (reason)`, `leaseLapsed`, `reaped (scope)`, `loss (count) (kind)` | A worker that dies cannot write its own event: the reaper or the supervisor writes it, naming the dead `instance`. That the reaper stops what it started is the lease machine's property, not this type's |
| **V9** every change attributable: image digest and lung commit in every event | `Envelope.image`, `Envelope.commit` (required fields of every event: `decode` refuses an event that lacks one, `missing`) | That the strings ARE a digest and a commit: they are carried, not checked |

incubating: none (specific to lung's telemetry; the `vbm-*` family has no event type of this shape). -/
open LeanJson.Compat

namespace LungSpec.TelemetryEvent

/-! ## The types -/

/-- The version of this format. The only constant: a decoder refuses a version it does not know. -/
def currentVersion : Nat := 1

/-- Who, where and when. `seq` is 1-based within a run (a zero is refused); `at` is epoch milliseconds, an input. -/
structure Envelope where
  /-- The format's version. -/
  version : Nat
  /-- The owning organisation or operator (data; never empty). -/
  tenant : String
  /-- The run id. -/
  run : String
  /-- The queue item id. -/
  item : String
  /-- The worker instance. -/
  «instance» : String
  /-- The digest of the image the instance runs. -/
  image : String
  /-- The lung commit. -/
  commit : String
  /-- Position in the run, 1-based. -/
  seq : Nat
  /-- Epoch milliseconds. -/
  «at» : Nat
  deriving DecidableEq, Repr

/-- Why an infrastructure failure happened, as the provider reported it. `unknown` is allowed only as an explicit value, never a default. -/
inductive InfraReason where
  | outOfMemory
  | timedOut
  | evicted
  | exited (status : Int)
  | unknown
  deriving DecidableEq, Repr

/-- The two verbatim streams. -/
inductive LogStream where
  | stdout
  | stderr
  deriving DecidableEq, Repr

/-- A memory provider operation. -/
inductive MemOp where
  | recall | search | retain
  deriving DecidableEq, Repr

/-- The settled outcome of a memory provider call. -/
inductive MemOutcome where
  | found | empty | unavailable | retained
  deriving DecidableEq, Repr

/-- Why a memory provider call was unavailable (matching `MemoryWire.Reason.Kind`). -/
inductive MemReason where
  | transport | timeout | malformed | scope | cost | provider | retention | conflict
  deriving DecidableEq, Repr

/-- Whether the memory provider attested zero data retention (`none` when no reply was read). -/
inductive MemRetention where
  | attested | unattested | none
  deriving DecidableEq, Repr

/-- What the event says: a CLOSED list. -/
inductive Kind where
  | enqueued
  | claimed (lease : Nat)
  | prepared (seconds : Nat)
  | roundStarted (n : Nat)
  /-- `outcome` is carried text: no code decides on it. -/
  | roundEnded (n : Nat) (outcome : String)
  | toolCall (name : String) (millis : Nat) (exitCode : Int) (resultBytes : Nat)
  /-- `costPico` is a decimal STRING (integers beyond 2^53), `none` when unpriced: never zero. -/
  | modelCall (model : String) (promptTokens cachedTokens outputTokens : Nat) (costPico : Option String) (millis : Nat)
  /-- `summary` is carried text. -/
  | gateStep (name : String) (millis : Nat) (exitCode : Int) (summary : String)
  | leaseBeat
  | leaseLapsed
  | reaped (scope : String)
  | resourceSample (memoryBytes cpuMillis diskBytes : Nat) (group : String)
  | infraFailure (reason : InfraReason)
  | landed (sha : String)
  | blocked (kind : String)
  /-- A verbatim line of a stream; `n` is its position in that stream. -/
  | log (stream : LogStream) (n : Nat) (text : String)
  /-- The COUNTED-LOSS event: `count` events of a kind that could not be delivered. Never a silent drop. -/
  | loss (count : Nat) (kind : String)
  /-- A memory provider call (one per request): `costPico` is a decimal STRING, `none` when unreported: never zero. -/
  | memoryCall (op : MemOp) (bank : String) (outcome : MemOutcome) (reason : Option MemReason) (retention : MemRetention) (records bytes millis : Nat) (costPico : Option String)
  deriving DecidableEq, Repr

/-- One telemetry event. -/
structure Event where
  env : Envelope
  kind : Kind
  deriving DecidableEq, Repr

/-! ## Well formed events -/

/-- A decimal string: non-empty, digits only (a grammar, not prose). -/
def isDecimal (s : String) : Bool := !s.toList.isEmpty && s.toList.all Char.isDigit

/-- The cost field is well formed: absent (`none`: unpriced) or a decimal; for `memoryCall`, `reason` is `some _` iff `outcome = .unavailable`. -/
def Kind.costOk : Kind → Bool
  | .modelCall _ _ _ _ (some c) _ => isDecimal c
  | .memoryCall _ _ o r _ _ _ _ cost =>
    (match o, r with | .unavailable, some _ => true | .unavailable, none => false | _, some _ => false | _, none => true) &&
    (match cost with | some c => isDecimal c | none => true)
  | _ => true

/-- **Well formed**: the version this module knows, a non-empty tenant, a positive `seq`, and a decimal cost where there is one. These are exactly the faults `decode` refuses before it reads a value, so what is well formed is what survives the round trip. -/
def Event.ok (e : Event) : Bool :=
  e.env.version == currentVersion && !e.env.tenant.isEmpty && e.env.seq != 0 && e.kind.costOk

/-! ## The refusal -/

/-- Why a value is not an event: the FIRST fault, each its own constructor, naming the path (the key; `reason.status` is the key `status` read for the reason `exited`). -/
inductive Refusal where
  /-- The value is not a JSON object. -/
  | notObject
  /-- A required key is absent. -/
  | missing (path : String)
  /-- A key holds a value of the wrong JSON type (or a number of the wrong kind). -/
  | wrongType (path : String)
  /-- The `version` is not one this module knows. -/
  | unknownVersion (version : Nat)
  /-- The tenant is empty. -/
  | emptyTenant
  /-- The `seq` is zero (it is 1-based). -/
  | seqZero
  /-- The `kind` names no kind. -/
  | unknownKind (name : String)
  /-- The infrastructure `reason` names no reason. -/
  | unknownReason (name : String)
  /-- The log `stream` is neither `stdout` nor `stderr`. -/
  | unknownStream (name : String)
  /-- A memory call field (`memOp`, `memOutcome`, `memReason`, `memRetention`) names no known value. -/
  | unknownMem (path name : String)
  /-- A cost is a string that is not a decimal. -/
  | badDecimal (path : String)
  deriving DecidableEq, Repr

/-! ## The encoding -/

/-- A key list in the documented order is a list of members. -/
abbrev Members := List (String × Json)

def LogStream.name : LogStream → String
  | .stdout => "stdout" | .stderr => "stderr"

def InfraReason.name : InfraReason → String
  | .outOfMemory => "outOfMemory" | .timedOut => "timedOut" | .evicted => "evicted" | .exited _ => "exited" | .unknown => "unknown"

def MemOp.name : MemOp → String
  | .recall => "recall" | .search => "search" | .retain => "retain"

def MemOp.ofName : String → Option MemOp
  | "recall" => some .recall | "search" => some .search | "retain" => some .retain | _ => none

def MemOutcome.name : MemOutcome → String
  | .found => "found" | .empty => "empty" | .unavailable => "unavailable" | .retained => "retained"

def MemOutcome.ofName : String → Option MemOutcome
  | "found" => some .found | "empty" => some .empty | "unavailable" => some .unavailable | "retained" => some .retained | _ => none

def MemReason.name : MemReason → String
  | .transport => "transport" | .timeout => "timeout" | .malformed => "malformed"
  | .scope => "scope" | .cost => "cost" | .provider => "provider" | .retention => "retention"
  | .conflict => "conflict"

def MemReason.ofName : String → Option MemReason
  | "transport" => some .transport | "timeout" => some .timeout | "malformed" => some .malformed
  | "scope" => some .scope | "cost" => some .cost | "provider" => some .provider | "retention" => some .retention
  | "conflict" => some .conflict | _ => none

def MemRetention.name : MemRetention → String
  | .attested => "attested" | .unattested => "unattested" | .none => "none"

def MemRetention.ofName : String → Option MemRetention
  | "attested" => some .attested | "unattested" => some .unattested | "none" => some .none | _ => none

def Kind.name : Kind → String
  | .enqueued => "enqueued" | .claimed _ => "claimed" | .prepared _ => "prepared" | .roundStarted _ => "roundStarted"
  | .roundEnded .. => "roundEnded" | .toolCall .. => "toolCall" | .modelCall .. => "modelCall" | .gateStep .. => "gateStep"
  | .leaseBeat => "leaseBeat" | .leaseLapsed => "leaseLapsed" | .reaped _ => "reaped" | .resourceSample .. => "resourceSample"
  | .infraFailure _ => "infraFailure" | .landed _ => "landed" | .blocked _ => "blocked" | .log .. => "log" | .loss .. => "loss"
  | .memoryCall .. => "memoryCall"

/-- The reason's members: its name, and for `exited` the status. -/
def InfraReason.fields : InfraReason → Members
  | .exited s => [("reason", Json.str "exited"), ("status", (s : Json))]
  | r => [("reason", Json.str r.name)]

/-- The members of a kind after `kind`, in the documented order. -/
def Kind.fields : Kind → Members
  | .enqueued => []
  | .claimed l => [("lease", (l : Json))]
  | .prepared s => [("seconds", (s : Json))]
  | .roundStarted n => [("n", (n : Json))]
  | .roundEnded n o => [("n", (n : Json)), ("outcome", Json.str o)]
  | .toolCall nm ms ex rb => [("name", Json.str nm), ("millis", (ms : Json)), ("exitCode", (ex : Json)), ("resultBytes", (rb : Json))]
  | .modelCall m p c o cost ms =>
    [("model", Json.str m), ("promptTokens", (p : Json)), ("cachedTokens", (c : Json)), ("outputTokens", (o : Json)),
     ("costPico", match cost with | some s => Json.str s | none => Json.null), ("millis", (ms : Json))]
  | .gateStep nm ms ex s => [("name", Json.str nm), ("millis", (ms : Json)), ("exitCode", (ex : Json)), ("summary", Json.str s)]
  | .leaseBeat => []
  | .leaseLapsed => []
  | .reaped sc => [("scope", Json.str sc)]
  | .resourceSample m c d g => [("memoryBytes", (m : Json)), ("cpuMillis", (c : Json)), ("diskBytes", (d : Json)), ("group", Json.str g)]
  | .infraFailure r => r.fields
  | .landed sha => [("sha", Json.str sha)]
  | .blocked k => [("blockKind", Json.str k)]
  | .log s n t => [("stream", Json.str s.name), ("n", (n : Json)), ("text", Json.str t)]
  | .loss c k => [("count", (c : Json)), ("lossKind", Json.str k)]
  | .memoryCall op bank out rsn ret recs bytes ms cost =>
    [("memOp", Json.str op.name), ("scope", Json.str bank), ("memOutcome", Json.str out.name)] ++
    (match rsn with | some r => [("memReason", Json.str r.name)] | none => []) ++
    [("memRetention", Json.str ret.name), ("count", (recs : Json)), ("resultBytes", (bytes : Json)), ("millis", (ms : Json)),
     ("costPico", match cost with | some s => Json.str s | none => Json.null)]

/-- The envelope's members, in the documented order. -/
def Envelope.fields (v : Envelope) : Members :=
  [("version", (v.version : Json)), ("tenant", Json.str v.tenant), ("run", Json.str v.run), ("item", Json.str v.item),
   ("instance", Json.str v.«instance»), ("image", Json.str v.image), ("commit", Json.str v.commit), ("seq", (v.seq : Json)), ("at", (v.«at» : Json))]

/-- **The members of an event, in the documented order**: the envelope, `kind`, then the kind's own. -/
def Event.fields (e : Event) : Members :=
  e.env.fields ++ ("kind", Json.str e.kind.name) :: e.kind.fields

/-- The keys, in order. -/
def Event.keys (e : Event) : List String := e.fields.map Prod.fst

/-- **The event as a JSON object** (the value the decoder reads; `Json.mkObj` keeps no order). -/
def encode (e : Event) : Json := Json.mkObj e.fields

/-- **The event as its line**: the members in the documented order, as text (a `Json` object sorts its keys, so the text is built). -/
def Event.line (e : Event) : String :=
  "{" ++ ",".intercalate (e.fields.map fun m => (Json.str m.1).compress ++ ":" ++ m.2.compress) ++ "}"

/-! ## The decoder -/

/-- A required string. -/
def reqStr (g : String → Option Json) (p : String) : Except Refusal String :=
  match g p with
  | none => .error (.missing p)
  | some (Json.str s) => .ok s
  | some _ => .error (.wrongType p)

/-- A required natural number. -/
def reqNat (g : String → Option Json) (p : String) : Except Refusal Nat :=
  match g p with
  | none => .error (.missing p)
  | some j => match j.getNat? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType p)

/-- A required integer. -/
def reqInt (g : String → Option Json) (p : String) : Except Refusal Int :=
  match g p with
  | none => .error (.missing p)
  | some j => match j.getInt? with
    | .ok n => .ok n
    | .error _ => .error (.wrongType p)

/-- The cost: required, `null` (unpriced) or a decimal string. -/
def reqCost (g : String → Option Json) (p : String) : Except Refusal (Option String) :=
  match g p with
  | none => .error (.missing p)
  | some Json.null => .ok none
  | some (Json.str s) => if isDecimal s then .ok (some s) else .error (.badDecimal p)
  | some _ => .error (.wrongType p)

/-- The infrastructure reason. -/
def decodeReason (g : String → Option Json) : Except Refusal InfraReason := do
  let r ← reqStr g "reason"
  match r with
  | "outOfMemory" => pure .outOfMemory
  | "timedOut" => pure .timedOut
  | "evicted" => pure .evicted
  | "exited" => do let s ← reqInt g "status"; pure (.exited s)
  | "unknown" => pure .unknown
  | _ => throw (.unknownReason r)

/-- The log stream. -/
def decodeStream (g : String → Option Json) : Except Refusal LogStream := do
  let s ← reqStr g "stream"
  match s with
  | "stdout" => pure .stdout
  | "stderr" => pure .stderr
  | _ => throw (.unknownStream s)

/-- Read a closed word via `ofName`, failing closed with `unknownMem`. -/
def reqMem {α : Type} (g : String → Option Json) (p : String) (f : String → Option α) : Except Refusal α := do
  let s ← reqStr g p
  match f s with
  | some v => pure v
  | none => throw (.unknownMem p s)

/-- The memory reason: required iff `memOutcome` is `unavailable`; absent otherwise (present on non-`unavailable` is `wrongType`). -/
def decodeMemReason (g : String → Option Json) : MemOutcome → Except Refusal (Option MemReason)
  | .unavailable => do pure (some (← reqMem g "memReason" MemReason.ofName))
  | _ => match g "memReason" with
    | none => pure none
    | some _ => throw (.wrongType "memReason")

/-- The kind named `kn`, read from the members. -/
def decodeKind (g : String → Option Json) (kn : String) : Except Refusal Kind :=
  match kn with
  | "enqueued" => pure .enqueued
  | "claimed" => do pure (.claimed (← reqNat g "lease"))
  | "prepared" => do pure (.prepared (← reqNat g "seconds"))
  | "roundStarted" => do pure (.roundStarted (← reqNat g "n"))
  | "roundEnded" => do
    let n ← reqNat g "n"
    let o ← reqStr g "outcome"
    pure (.roundEnded n o)
  | "toolCall" => do
    let nm ← reqStr g "name"
    let ms ← reqNat g "millis"
    let ex ← reqInt g "exitCode"
    let rb ← reqNat g "resultBytes"
    pure (.toolCall nm ms ex rb)
  | "modelCall" => do
    let m ← reqStr g "model"
    let p ← reqNat g "promptTokens"
    let c ← reqNat g "cachedTokens"
    let o ← reqNat g "outputTokens"
    let cost ← reqCost g "costPico"
    let ms ← reqNat g "millis"
    pure (.modelCall m p c o cost ms)
  | "gateStep" => do
    let nm ← reqStr g "name"
    let ms ← reqNat g "millis"
    let ex ← reqInt g "exitCode"
    let s ← reqStr g "summary"
    pure (.gateStep nm ms ex s)
  | "leaseBeat" => pure .leaseBeat
  | "leaseLapsed" => pure .leaseLapsed
  | "reaped" => do pure (.reaped (← reqStr g "scope"))
  | "resourceSample" => do
    let m ← reqNat g "memoryBytes"
    let c ← reqNat g "cpuMillis"
    let d ← reqNat g "diskBytes"
    let gr ← reqStr g "group"
    pure (.resourceSample m c d gr)
  | "infraFailure" => do pure (.infraFailure (← decodeReason g))
  | "landed" => do pure (.landed (← reqStr g "sha"))
  | "blocked" => do pure (.blocked (← reqStr g "blockKind"))
  | "log" => do
    let s ← decodeStream g
    let n ← reqNat g "n"
    let t ← reqStr g "text"
    pure (.log s n t)
  | "loss" => do
    let c ← reqNat g "count"
    let k ← reqStr g "lossKind"
    pure (.loss c k)
  | "memoryCall" => do
    let op ← reqMem g "memOp" MemOp.ofName
    let bank ← reqStr g "scope"
    let out ← reqMem g "memOutcome" MemOutcome.ofName
    let rsn ← decodeMemReason g out
    let ret ← reqMem g "memRetention" MemRetention.ofName
    let recs ← reqNat g "count"
    let bytes ← reqNat g "resultBytes"
    let ms ← reqNat g "millis"
    let cost ← reqCost g "costPico"
    pure (.memoryCall op bank out rsn ret recs bytes ms cost)
  | _ => throw (.unknownKind kn)

/-- The event from a way to look a member up. The envelope is read in the documented order, then the kind: the first fault is the one reported. -/
def decodeWith (g : String → Option Json) : Except Refusal Event := do
  let version ← reqNat g "version"
  if version != currentVersion then throw (.unknownVersion version)
  let tenant ← reqStr g "tenant"
  if tenant.isEmpty then throw .emptyTenant
  let run ← reqStr g "run"
  let item ← reqStr g "item"
  let inst ← reqStr g "instance"
  let image ← reqStr g "image"
  let commit ← reqStr g "commit"
  let seq ← reqNat g "seq"
  if seq == 0 then throw .seqZero
  let ts ← reqNat g "at"
  let kn ← reqStr g "kind"
  let kind ← decodeKind g kn
  pure ⟨⟨version, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩

/-- The member of a JSON object, or none. -/
def raw (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

/-- **The fail-closed decoder**: a JSON value to an event, or the first fault. -/
def decode (j : Json) : Except Refusal Event :=
  match j with
  | Json.obj _ => decodeWith (raw j)
  | _ => .error .notObject

/-! ## The round trip -/

theorem lookup_mem : ∀ (l : Members) (k : String) (v : Json), l.lookup k = some v → (k, v) ∈ l
  | [], k, v, h => by simp [List.lookup] at h
  | (k0, v0) :: t, k, v, h => by
    simp only [List.lookup] at h
    by_cases hk : (k == k0) = true
    · simp [hk] at h
      have : k = k0 := by simpa using hk
      subst this; subst h; simp
    · simp [hk] at h
      exact List.mem_cons_of_mem _ (lookup_mem t k v h)

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', _) :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem foldl_insert_get?_of_ne {α : Type} (k : String) :
    ∀ (rest : List (String × α)) (m : SMap α), (∀ p ∈ rest, p.1 ≠ k) →
    (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k
  | [], m, _ => rfl
  | p :: t, m, hne => by
    rw [List.foldl_cons, foldl_insert_get?_of_ne k t _ (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
    exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries

private theorem get?_ofList_of_nodup {α : Type} (l : List (String × α)) (k : String) (v : α)
    (hnd : (l.map Prod.fst).Nodup) (hm : (k, v) ∈ l) : (SMap.ofList l).get? k = some v := by
  have go : ∀ (m : SMap α) (rest : List (String × α)),
      (rest.map Prod.fst).Nodup → (k, v) ∈ rest →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v := by
    intro m rest hnd' hm'
    induction rest generalizing m with
    | nil => simp at hm'
    | cons p t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.1 hm' with rfl | ht
      · rw [List.foldl_cons, foldl_insert_get?_of_ne k t _ (fun q hq hqk => hnd'.1 (List.mem_map.2 ⟨q, hq, hqk⟩))]
        exact SMap.get?_insert m k v
      · exact ih _ hnd'.2 ht
  exact go SMap.empty l hnd hm

theorem lookup_none_ne : ∀ (l : Members) (k : String), l.lookup k = none → ∀ p ∈ l, p.1 ≠ k
  | [], k, _, p, hp => by simp at hp
  | (k0, v0) :: t, k, h, p, hp => by
    simp only [List.lookup] at h
    by_cases hk : (k == k0) = true
    · simp [hk] at h
    · simp only [hk] at h
      rcases List.mem_cons.1 hp with rfl | ht
      · simp at hk; exact Ne.symm hk
      · exact lookup_none_ne t k (by simpa using h) p ht

/-- Reading an object made by `Json.mkObj` from a list of distinct keys is looking the key up in the list. -/
theorem raw_mkObj (l : Members) (hnd : (l.map Prod.fst).Nodup) (k : String) : raw (Json.mkObj l) k = l.lookup k := by
  cases h : l.lookup k with
  | some v =>
    have hm := lookup_mem l k v h
    simp [raw, Json.mkObj, Json.getObjVal?, get?_ofList_of_nodup l k v hnd hm, pure, Except.pure, Except.toOption]
  | none =>
    have hne := lookup_none_ne l k h
    have hg : (SMap.ofList l).get? k = none := by
      unfold SMap.ofList
      rw [foldl_insert_get?_of_ne k l SMap.empty hne]
      rfl
    simp [raw, Json.mkObj, Json.getObjVal?, hg, throw, throwThe, MonadExceptOf.throw, Except.toOption]

/-- The decoder over an object made of distinct keys reads the list. -/
theorem decode_mkObj (l : Members) (hnd : (l.map Prod.fst).Nodup) : decode (Json.mkObj l) = decodeWith (fun k => l.lookup k) := by
  have h : raw (Json.mkObj l) = fun k => l.lookup k := funext (raw_mkObj l hnd)
  show decodeWith (raw (Json.mkObj l)) = _
  rw [h]

theorem getInt_coe (i : Int) : (i : Json).getInt? = .ok i := rfl


/-- The keys of an event: the envelope's and `kind`, then the kind's own. -/
theorem keys_eq (e : Event) :
    e.keys = ["version", "tenant", "run", "item", "instance", "image", "commit", "seq", "at", "kind"] ++ e.kind.fields.map Prod.fst := by
  simp [Event.keys, Event.fields, Envelope.fields]

/-- The keys of every event are distinct (so `mkObj` loses no member). -/
theorem keys_nodup (e : Event) : e.keys.Nodup := by
  rw [keys_eq]
  cases hk : e.kind with
  | infraFailure r => cases r <;> simp [Kind.fields, InfraReason.fields]
  | memoryCall _ _ _ rsn _ _ _ _ _ => cases rsn <;> simp [Kind.fields]
  | _ => simp [Kind.fields]

/-- **The documented order starts with the envelope**: `version tenant run item instance image commit seq at kind`. -/
theorem keys_envelope_prefix (e : Event) :
    e.keys.take 10 = ["version", "tenant", "run", "item", "instance", "image", "commit", "seq", "at", "kind"] := by
  simp [keys_eq]

theorem getNat_coe' (n : Nat) : (n : Json).getNat? = .ok n := Json.getNat?_nat n

/-- The members of an event: its envelope's, then the kind's. -/
theorem MemOp.ofName_name (x : MemOp) : MemOp.ofName x.name = some x := by cases x <;> rfl
theorem MemOutcome.ofName_name (x : MemOutcome) : MemOutcome.ofName x.name = some x := by cases x <;> rfl
theorem MemReason.ofName_name (x : MemReason) : MemReason.ofName x.name = some x := by cases x <;> rfl
theorem MemRetention.ofName_name (x : MemRetention) : MemRetention.ofName x.name = some x := by cases x <;> rfl

theorem decodeKind_fields (env : Envelope) (k : Kind) (h : k.costOk = true) :
    decodeKind (fun key => (Event.fields ⟨env, k⟩).lookup key) k.name = .ok k := by
  cases k with
  | infraFailure r => cases r <;> simp [List.lookup, decodeKind, decodeReason, Kind.name, InfraReason.name, Event.fields, Envelope.fields, Kind.fields, InfraReason.fields, reqStr, reqInt, getInt_coe] <;> rfl
  | log s n t => cases s <;> simp [List.lookup, decodeKind, decodeStream, Kind.name, LogStream.name, Event.fields, Envelope.fields, Kind.fields, reqStr, reqNat, getNat_coe'] <;> rfl
  | modelCall m p c o cost ms =>
    cases cost <;> simp_all [List.lookup, decodeKind, Kind.name, Event.fields, Envelope.fields, Kind.fields, Kind.costOk, reqStr, reqNat, reqCost, getNat_coe'] <;> rfl
  | memoryCall op bank out rsn ret recs bytes ms cost =>
    cases out <;> cases rsn <;> cases cost <;>
      simp_all [Kind.costOk, List.lookup, decodeKind, decodeMemReason, reqMem,
        Kind.name, Event.fields, Envelope.fields, Kind.fields, reqStr, reqNat, reqCost, getNat_coe',
        bind, Except.bind, pure, Except.pure]
    all_goals (try (cases op <;> simp [MemOp.name, MemOp.ofName]))
    all_goals (try (cases ret <;> simp [MemRetention.name, MemRetention.ofName]))
    all_goals (try simp [MemOutcome.name, MemOutcome.ofName])
    all_goals (try (rename_i r _ ; cases r <;> simp [MemReason.name, MemReason.ofName]))
    all_goals (try (rename_i r; cases r <;> simp [MemReason.name, MemReason.ofName]))
  | _ => simp [List.lookup, decodeKind, Kind.name, Event.fields, Envelope.fields, Kind.fields, reqStr, reqNat, reqInt, getNat_coe', getInt_coe] <;> rfl


theorem reqStr_of {g : String → Option Json} {p s : String} (h : g p = some (Json.str s)) : reqStr g p = .ok s := by simp [reqStr, h]

theorem reqNat_of {g : String → Option Json} {p : String} {n : Nat} (h : g p = some (n : Json)) : reqNat g p = .ok n := by
  simp [reqNat, h, getNat_coe']

/-- **Round trip, over the members**: a well formed event's members decode to it. -/
theorem decodeWith_fields (e : Event) (h : e.ok = true) : decodeWith (fun k => e.fields.lookup k) = .ok e := by
  obtain ⟨⟨version, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩ := e
  simp only [Event.ok, currentVersion, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hv, ht⟩, hs⟩, hc⟩ := h
  have hk := decodeKind_fields ⟨version, tenant, run, item, inst, image, commit, seq, ts⟩ kind hc
  subst hv
  have ht' : tenant ≠ "" := fun h => by simp [h] at ht
  have e1 : reqNat (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "version" = .ok 1 := reqNat_of (by simp [Event.fields, Envelope.fields])
  have e2 : reqStr (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "tenant" = .ok tenant := reqStr_of (by simp [Event.fields, Envelope.fields, List.lookup])
  have e3 : reqStr (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "run" = .ok run := reqStr_of (by simp [Event.fields, Envelope.fields, List.lookup])
  have e4 : reqStr (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "item" = .ok item := reqStr_of (by simp [Event.fields, Envelope.fields, List.lookup])
  have e5 : reqStr (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "instance" = .ok inst := reqStr_of (by simp [Event.fields, Envelope.fields, List.lookup])
  have e6 : reqStr (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "image" = .ok image := reqStr_of (by simp [Event.fields, Envelope.fields, List.lookup])
  have e7 : reqStr (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "commit" = .ok commit := reqStr_of (by simp [Event.fields, Envelope.fields, List.lookup])
  have e8 : reqNat (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "seq" = .ok seq := reqNat_of (by simp [Event.fields, Envelope.fields, List.lookup])
  have e9 : reqNat (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "at" = .ok ts := reqNat_of (by simp [Event.fields, Envelope.fields, List.lookup])
  have e10 : reqStr (fun k => (Event.fields ⟨⟨1, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩).lookup k) "kind" = .ok kind.name := reqStr_of (by simp [Event.fields, Envelope.fields, List.lookup])
  unfold decodeWith
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9, e10]
  simp only [bind, Except.bind, pure, Except.pure, currentVersion, bne_iff_ne, ne_eq]
  simp [ht', hs, hk]


/-- **Round trip**: a well formed event is decoded back from its encoding, for every kind. -/
theorem decode_encode (e : Event) (h : e.ok = true) : decode (encode e) = .ok e := by
  unfold encode
  rw [decode_mkObj e.fields (keys_nodup e)]
  exact decodeWith_fields e h

/-- **The encoding is injective** on well formed events (a consequence of the round trip). -/
theorem encode_injective (a b : Event) (ha : a.ok = true) (hb : b.ok = true) (h : encode a = encode b) : a = b := by
  have h1 := decode_encode a ha
  rw [h, decode_encode b hb] at h1
  exact (Except.ok.inj h1).symm

/-! ## Witnesses: one event per kind, each well formed, each read back -/

/-- A well formed envelope (the data are illustrative strings, not a tenant, an image or a commit of anyone). -/
def env0 : Envelope := ⟨1, "t0", "r0", "i0", "w0", "sha256:d0", "c0", 1, 1000⟩

/-- One event of every kind (eighteen), the infrastructure reasons, memory call variants and both streams included, a priced and an unpriced call. -/
def samples : List Event :=
  [.enqueued, .claimed 30, .prepared 4, .roundStarted 1, .roundEnded 1 "done", .toolCall "read" 12 0 340,
   .modelCall "m0" 1000 600 80 (some "12345678901234567890") 900, .modelCall "m0" 10 0 5 none 40,
   .gateStep "build" 5000 (-1) "ok", .leaseBeat, .leaseLapsed, .reaped "scope0", .resourceSample 1048576 250 4096 "g0",
   .infraFailure .outOfMemory, .infraFailure .timedOut, .infraFailure .evicted, .infraFailure (.exited (-9)), .infraFailure .unknown,
   .landed "abc1234", .blocked "gate", .log .stdout 1 "line", .log .stderr 2 "", .loss 3 "toolCall",
   .memoryCall .recall "b0" .found none .attested 2 512 45 (some "50000"),
   .memoryCall .search "b0" .empty none .unattested 0 12 20 none,
   .memoryCall .retain "b0" .unavailable (some .timeout) .none 0 0 30000 none,
   .memoryCall .retain "b0" .unavailable (some .conflict) .attested 0 32 15 none,
   .memoryCall .retain "b0" .retained none .attested 0 64 18 (some "12345")].map fun k => ⟨env0, k⟩

/-- Non-vacuity of `decode_encode`: every sample is well formed. -/
theorem samples_ok : ∀ e ∈ samples, e.ok = true := by decide

/-- **Witnesses of the round trip**: every kind, by the theorem. -/
theorem roundtrip_witnesses : ∀ e ∈ samples, decode (encode e) = .ok e := fun e he => decode_encode e (samples_ok e he)

/-- The samples cover all eighteen kind names, each once or more. -/
example : (samples.map (·.kind.name)).eraseDups.length = 18 := by decide

/-- Cost well-formedness for `memoryCall`: absent or decimal, and `reason` iff `unavailable`. -/
theorem memoryCall_costOk (op : MemOp) (bank : String) (out : MemOutcome) (rsn : Option MemReason)
    (ret : MemRetention) (recs bytes ms : Nat) (cost : Option String) :
    (Kind.memoryCall op bank out rsn ret recs bytes ms cost).costOk = true ↔
    ((out = .unavailable ↔ rsn.isSome) ∧ ∀ c, cost = some c → isDecimal c = true) := by
  cases out <;> cases rsn <;> cases cost <;> simp [Kind.costOk]

/-- Two memory calls differing only in `outcome` encode differently (with `encode_injective`). -/
example : encode ⟨env0, .memoryCall .recall "b0" .found none .attested 0 10 5 none⟩ ≠
    encode ⟨env0, .memoryCall .recall "b0" .empty none .attested 0 10 5 none⟩ := fun h =>
  absurd (encode_injective _ _ (by decide) (by decide) h) (by decide)

/-- A concrete read back, evaluated: a priced model call. -/
example : decode (encode ⟨env0, .modelCall "m0" 1000 600 80 (some "12345678901234567890") 900⟩) = .ok ⟨env0, .modelCall "m0" 1000 600 80 (some "12345678901234567890") 900⟩ :=
  decode_encode _ (by decide)

/-- An unpriced call stays unpriced: `null` is `none`, never a zero. -/
example : decode (encode ⟨env0, .modelCall "m0" 10 0 5 none 40⟩) = .ok ⟨env0, .modelCall "m0" 10 0 5 none 40⟩ := decode_encode _ (by decide)

/-- The two costs differ in the encoding (an unpriced call is not a free one). -/
example : encode ⟨env0, .modelCall "m" 1 0 1 none 1⟩ ≠ encode ⟨env0, .modelCall "m" 1 0 1 (some "0") 1⟩ := fun h =>
  absurd (encode_injective _ _ (by decide) (by decide) h) (by decide)

/-- Non-vacuity of injectivity: two events of different kinds are different in the encoding. -/
example : encode ⟨env0, .leaseBeat⟩ ≠ encode ⟨env0, .leaseLapsed⟩ := fun h =>
  absurd (encode_injective _ _ (by decide) (by decide) h) (by decide)

/-! ## Witnesses: refusals, each its own constructor -/

/-- An unknown kind. -/
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "teleport")])) = .error (.unknownKind "teleport") := rfl

/-- A `seq` of zero. -/
example : decode (encode ⟨{ env0 with seq := 0 }, .enqueued⟩) = .error .seqZero := rfl

/-- An empty tenant. -/
example : decode (encode ⟨{ env0 with tenant := "" }, .enqueued⟩) = .error .emptyTenant := rfl

/-- A version the module does not know. -/
example : decode (encode ⟨{ env0 with version := 2 }, .enqueued⟩) = .error (.unknownVersion 2) := rfl

/-- A missing field names its path: the envelope's, and a kind's. -/
example : decode (Json.mkObj []) = .error (.missing "version") := rfl
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "claimed")])) = .error (.missing "lease") := rfl

/-- A wrong type names its path. -/
example : decode (Json.mkObj [("version", Json.str "1")]) = .error (.wrongType "version") := rfl
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "claimed"), ("lease", Json.str "30")])) = .error (.wrongType "lease") := rfl

/-- Not an object. -/
example : decode (Json.arr #[]) = .error .notObject := rfl

/-- A cost that is a string but no decimal; an infrastructure reason, stream and memory fields that name nothing known. `unknown` is never the default of a missing reason. -/
example : decode (encode ⟨env0, .modelCall "m" 1 0 1 (some "1.5") 1⟩) = .error (.badDecimal "costPico") := rfl
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "infraFailure"), ("reason", Json.str "gremlins")])) = .error (.unknownReason "gremlins") := rfl
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "infraFailure")])) = .error (.missing "reason") := rfl
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "log"), ("stream", Json.str "stdin")])) = .error (.unknownStream "stdin") := rfl
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "infraFailure"), ("reason", Json.str "exited")])) = .error (.missing "status") := rfl
example : decode (encode ⟨env0, .memoryCall .recall "b0" .found none .attested 0 0 1 (some "1.5")⟩) = .error (.badDecimal "costPico") := rfl
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "memoryCall"), ("memOp", Json.str "bogus")])) = .error (.unknownMem "memOp" "bogus") := rfl
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "memoryCall"), ("memOp", Json.str "recall"), ("scope", Json.str "b0"), ("memOutcome", Json.str "unavailable")])) = .error (.missing "memReason") := rfl
example : decode (Json.mkObj (env0.fields ++ [("kind", Json.str "memoryCall"), ("memOp", Json.str "recall"), ("scope", Json.str "b0"), ("memOutcome", Json.str "found"), ("memReason", Json.str "timeout")])) = .error (.wrongType "memReason") := rfl

/-- **The refusals are fail-closed over the envelope**: an event whose `seq` is zero, whose version is known and whose tenant is not empty is refused as `seqZero`, whatever its kind. -/
theorem decode_seqZero (e : Event) (hv : e.env.version = currentVersion) (ht : e.env.tenant.isEmpty = false) (hs : e.env.seq = 0) :
    decode (encode e) = .error .seqZero := by
  obtain ⟨⟨version, tenant, run, item, inst, image, commit, seq, ts⟩, kind⟩ := e
  simp only at hv ht hs
  subst hv hs
  have ht' : tenant ≠ "" := fun h => by simp [h] at ht
  unfold encode
  rw [decode_mkObj _ (keys_nodup _)]
  simp [decodeWith, Event.fields, Envelope.fields, List.lookup, reqStr, reqNat, getNat_coe', currentVersion, ht', bind, Except.bind]
  rfl

/-- Its witness: the hypotheses hold. -/
example : decode (encode ⟨{ env0 with seq := 0 }, .landed "x"⟩) = .error .seqZero :=
  decode_seqZero _ (by decide) (by decide) rfl

/-! ## Key order -/

/-- **The documented order, for a witness**: the envelope, `kind`, then the kind's own keys. -/
example : (Event.keys ⟨env0, .toolCall "read" 12 0 340⟩) =
    ["version", "tenant", "run", "item", "instance", "image", "commit", "seq", "at", "kind", "name", "millis", "exitCode", "resultBytes"] := by decide

example : (Event.keys ⟨env0, .infraFailure (.exited (-9))⟩) =
    ["version", "tenant", "run", "item", "instance", "image", "commit", "seq", "at", "kind", "reason", "status"] := by decide

example : (Event.keys ⟨env0, .modelCall "m" 1 0 1 none 1⟩).drop 10 = ["model", "promptTokens", "cachedTokens", "outputTokens", "costPico", "millis"] := by decide

example : (Event.keys ⟨env0, .memoryCall .recall "b0" .unavailable (some .timeout) .none 0 0 30000 none⟩).drop 10 =
    ["memOp", "scope", "memOutcome", "memReason", "memRetention", "count", "resultBytes", "millis", "costPico"] := by decide

/-! ## Dedupe: delivery is at least once -/

/-- The identity of an event within a store: its run and its position in the run. -/
def dedupeKey (e : Event) : String × Nat := (e.env.run, e.env.seq)

/-- Two events with the same key that are not the same event: the emitter is wrong or a store is corrupt; neither is kept silently. -/
def conflicts (a b : Event) : Prop := dedupeKey a = dedupeKey b ∧ a ≠ b

instance (a b : Event) : Decidable (conflicts a b) := by unfold conflicts; infer_instance

/-- What a store does with an event it already holds a twin of. -/
inductive Merge where
  /-- Different keys: both are kept. -/
  | distinct
  /-- The same event delivered again: one is kept. -/
  | same
  /-- The same key, different events: a `Conflict` to be reported. -/
  | conflict
  deriving DecidableEq, Repr

/-- The decision, from the two events. -/
def resolve (a b : Event) : Merge :=
  if dedupeKey a = dedupeKey b then (if a = b then .same else .conflict) else .distinct

/-- **Same key: the same event or a conflict, never a third thing.** -/
theorem same_or_conflict (a b : Event) (h : dedupeKey a = dedupeKey b) : a = b ∨ conflicts a b := by
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr ⟨h, hab⟩

theorem conflicts_symm {a b : Event} (h : conflicts a b) : conflicts b a := ⟨h.1.symm, fun e => h.2 e.symm⟩

theorem not_conflicts_self (a : Event) : ¬ conflicts a a := fun h => h.2 rfl

theorem resolve_same {a b : Event} (h : a = b) : resolve a b = .same := by subst h; simp [resolve]

theorem resolve_conflict {a b : Event} (h : conflicts a b) : resolve a b = .conflict := by simp [resolve, h.1, h.2]

theorem resolve_distinct {a b : Event} (h : dedupeKey a ≠ dedupeKey b) : resolve a b = .distinct := by simp [resolve, h]

/-- Witnesses for each case: a redelivery, a conflict (the same run and `seq`, another fact), two different positions. -/
example : resolve ⟨env0, .leaseBeat⟩ ⟨env0, .leaseBeat⟩ = .same := resolve_same rfl
example : conflicts ⟨env0, .leaseBeat⟩ ⟨env0, .leaseLapsed⟩ := by decide
example : resolve ⟨env0, .leaseBeat⟩ ⟨env0, .leaseLapsed⟩ = .conflict := resolve_conflict (by decide)
example : resolve ⟨env0, .leaseBeat⟩ ⟨{ env0 with seq := 2 }, .leaseBeat⟩ = .distinct := resolve_distinct (by decide)
/-- The same `seq` in another run is another event; the same event at another time or instance is a conflict. -/
example : resolve ⟨env0, .leaseBeat⟩ ⟨{ env0 with run := "r1" }, .leaseBeat⟩ = .distinct := resolve_distinct (by decide)
example : conflicts ⟨env0, .leaseBeat⟩ ⟨{ env0 with «at» := 2000 }, .leaseBeat⟩ := by decide

end LungSpec.TelemetryEvent
