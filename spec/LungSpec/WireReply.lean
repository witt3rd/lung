import VbmLlm.OpenAI.Render
import LungSpec.Policy
import LungSpec.Stored
/-! # What lung takes from a provider's reply: the pinned library's typed reply, and the policy on top of it (lane R3)

A chat-completions reply arrives as one JSON text or as a stream of server-sent events. The **wire contract** (which fields, of which types, how the pieces of a stream merge, which finish
words there are) is the pinned library `vbm-llm` (decision 0015): `OpenAI.decode` reads one reply, `OpenAI.foldEvents` folds a stream into the very same `Response`. What is left is lung's own and
is here, as functions with theorems, so that the handler (`Lung.Native`, `Lung.ModelCall`) only moves bytes:

* **The stream is split into events here** (`events`) until the library's event splitter (`vbm-sse`) is pinned: a line is ended by LF (a CR before it is dropped), a line that starts with a colon is
  a comment, `data` lines of one event are joined with LF, a blank line dispatches an event that has data (`events_blank`, `events_comment`), and an event the buffer ends inside is dropped, as the
  standard says. A lone CR is not a line end (a provider that ends lines with a bare CR is read as one long line, which the fold refuses; none does).
* **A reply is the first choice's text and calls, its cost and the three facts the handler reports** (`read`): the served model, the finish reason as the provider wrote it (`length` means cut off,
  `LungSpec.Reply.cutOff`) and the prompt and cached tokens (cache coherence). A reply with neither text nor calls is a failed call (`read_empty`); **a tool call with no arguments, or only
  white space, is called with `{}`** (`args_empty`: a tool with no parameters is called with `""` by some providers); everything else the model wrote is kept as it wrote it.
* **The route and the reasoning text** are the library's fields of the same reply (`provider`, `reasoning`; `read_route`, `read_reasoning`): the backend OpenRouter names, and the model's reasoning verbatim, an empty one being none. A call whose reply is refused (empty, unfinished) has no route.
* **The cost** is `Policy.weightedCost` of the prompt, the cached and the completion tokens when the provider reports both, else its `total_tokens`, else 0 (`cost_none`, `cost_split`, `cost_total`).
  A reply that sums its prompt and completion into a total has weighed nothing but their raw count, so a weight read off it would be the sum's:
  `LungSpec.RunLimits.limitsCost` recovers prompt and completion from that total (the cache the provider did report, or none) and weighs them with the run's weights.
* **A stream is a reply only when it ended as one** (`ofOutcome`): a complete stream, or one that ended without the sentinel after a finish reason (`ofOutcome_truncated_unfinished`: no finish reason
  means the connection broke mid-reply, and a reply that may be half of what the model said is never taken); an `error` chunk is the provider's refusal and what was received is dropped
  (`ofOutcome_error`: the library hands the partial reply over, discarding it is lung's call).
* **A tool-call fragment or a choice with no `index` is read as index 0** (`policy`), as lung always read it; the library refuses it by default.

What is **not** proved: that `Lung.Native.decodeReply` feeds `read` the parse of the provider's text and `events` its bytes (two calls: `LeanJson.parseFast`, then the library's decode or fold);
`impl/Lung/WireReplyCheck.lean` pins the whole against the `Lean.Json` code it replaced (`Native.normalize`, `parseReply`, `servedModel`, `finishReason`, `Llm.parseCache`) and the library's recorded replies.
The differences from that code are deliberate: a tool call with no id or name is refused (it was dropped), a call's name is the first one seen (it was concatenated), a stream with no sentinel and
no finish reason is refused (it was taken), a usage count that is not a natural refuses the reply (it read as absent), and the pinned parser is strict (RFC 8259) where `Lean.Json.parse` was lenient.
Every conditional theorem has a concrete non-vacuity witness at the bottom of the file. -/
namespace LungSpec.WireReply
open VbmLlm VbmLlm.OpenAI LungSpec.Stored

/-! ### The events of a stream -/

/-- Dispatch what has been read when a line is blank: an event with data; type, data and id are reset either way. -/
def dispatch (ty data : String) (has : Bool) (id : Option String) (acc : List VbmLlm.Event) : List VbmLlm.Event :=
  if has then VbmLlm.Event.mk ty data id :: acc else acc

/-- The value of a field line whose name is `nameLen` bytes long: the text after the colon, without one leading space. -/
def value (l : String) (nameLen : Nat) : String :=
  let k := if String.Pos.Raw.get l ⟨nameLen + 1⟩ == ' ' then nameLen + 2 else nameLen + 1
  String.Pos.Raw.extract l ⟨k⟩ l.rawEndPos

/-- One more `data` line joins the data read so far with LF. -/
def joined (data : String) (has : Bool) (v : String) : String := if has then data ++ "\n" ++ v else v

/-- Read the lines of a buffer, carrying the type, the data (`has`: there is some, even if empty) and the id of the event being read. The first character picks the field (no allocation for a line that is none). -/
def lines : List String → String → String → Bool → Option String → List VbmLlm.Event → List VbmLlm.Event
  | [], _, _, _, _, acc => acc.reverse
  | l :: rest, ty, data, has, id, acc =>
    let l := if l.endsWith "\r" then String.Pos.Raw.extract l ⟨0⟩ ⟨l.utf8ByteSize - 1⟩ else l
    if l.isEmpty then lines rest "" "" false none (dispatch ty data has id acc)
    else
      let c := String.Pos.Raw.get l ⟨0⟩
      if c == ':' then lines rest ty data has id acc
      else if c == 'd' && l.startsWith "data:" then lines rest ty (joined data has (value l 4)) true id acc
      else if c == 'e' && l.startsWith "event:" then lines rest (value l 5) data has id acc
      else if c == 'i' && l.startsWith "id:" then lines rest ty data has (some (value l 2)) acc
      else if l == "data" then lines rest ty (joined data has "") true id acc
      else if l == "event" then lines rest "" data has id acc
      else if l == "id" then lines rest ty data has (some "") acc
      else lines rest ty data has id acc

/-- The events of a whole buffer (the last element of the split is what follows the final line end: an event not ended by a blank line is dropped). -/
def events (text : String) : List VbmLlm.Event := lines (text.splitOn "\n").dropLast "" "" false none []

theorem events_nil (ty data : String) (has : Bool) (id : Option String) (acc : List VbmLlm.Event) : lines [] ty data has id acc = acc.reverse := rfl

/-- A line that starts with a colon is a comment: it changes nothing. -/
theorem events_comment (l : String) (rest : List String) (ty data : String) (has : Bool) (id : Option String) (acc : List VbmLlm.Event)
    (hc : String.Pos.Raw.get l 0 = ':') (hn : l.endsWith "\r" = false) (he : l.isEmpty = false) :
    lines (l :: rest) ty data has id acc = lines rest ty data has id acc := by
  simp [lines, hn, he, hc]

/-- A blank line dispatches the event being read when it has data, and starts a new one. -/
theorem events_blank (rest : List String) (ty data : String) (has : Bool) (id : Option String) (acc : List VbmLlm.Event) :
    lines ("" :: rest) ty data has id acc = lines rest "" "" false none (dispatch ty data has id acc) := by
  have h1 : "".endsWith "\r" = false := by decide
  simp [lines, h1]

theorem dispatch_none (ty data : String) (id : Option String) (acc : List VbmLlm.Event) : dispatch ty data false id acc = acc := rfl

theorem dispatch_some (ty data : String) (id : Option String) (acc : List VbmLlm.Event) : dispatch ty data true id acc = VbmLlm.Event.mk ty data id :: acc := rfl

/-- Data lines join with LF, the first one stands alone. -/
theorem joined_first (data v : String) : joined data false v = v := rfl

theorem joined_next (data v : String) : joined data true v = data ++ "\n" ++ v := rfl

/-! ### The reply -/

/-- What the handler takes from a reply. -/
structure Reply where
  content : String
  calls : Array Call
  /-- the reply has no cost of its own: the weights are the run's, so the numbers of the call (`LungSpec.CallNumbers`, `LungSpec.RunLimits.limitsCost`) carry it, `Lung.Native.weigh` -/
  cost : Nat
  /-- the model the provider says served the call (drift) -/
  served : Option String
  /-- the provider's finish reason, as it wrote it -/
  finish : Option String
  /-- the prompt tokens and the cached ones, when the provider reports a prompt count (cache coherence) -/
  cache : Option (Nat × Nat)
  /-- the provider's whole usage report (completion and reasoning tokens too): the per-call numbers (`LungSpec.CallNumbers`) -/
  usage : Option Usage
  /-- the upstream backend that served the call, where the router names it (OpenRouter does, in every chunk): the library's `provider`, an opaque word; empty is none -/
  provider : Option String
  /-- the model's reasoning text of the first choice, verbatim (the library's `reasoning`: the pieces of a stream in order); empty is none -/
  reasoning : Option String
  /-- **the cost the provider reported for this call** (`usage.cost`), as the number it wrote, when it reported one: the
  accounting decision 0032 sums (`LungSpec.Money.ofAmount` reads it exactly into picodollars). `none` is no report,
  never zero. -/
  reportedCost : Option VbmLlm.Amount := none

/-- Arguments that are empty or white space mean no arguments: `{}`. -/
def args (a : String) : String := if a.trimAscii.isEmpty then "{}" else a

theorem args_empty (a : String) (h : a.trimAscii.isEmpty = true) : args a = "{}" := by simp [args, h]

theorem args_ne (a : String) (h : a.trimAscii.isEmpty = false) : args a = a := by simp [args, h]

def callOf (c : ToolCall) : Call := ⟨c.id, c.name, args c.arguments⟩

/-- The cost of a call: the prompt and cached tokens the provider reported, the completion tokens it reported or the ones its total leaves,
weighed with `w` and `o` (`LungSpec.RunLimits.limitsCost`), else its `total_tokens`, else 0. `refold` is that recovery of the two counts. -/
def cost (refold : Option Usage → Option Nat → Option Nat × Option Nat) (w o : Nat) : Option Usage → Nat
  | none => 0
  | some u =>
    match u.promptTokens, u.completionTokens with
    | some p, some c => LungSpec.Policy.weightedCost w o p (u.cachedTokens.getD 0) c
    | _, _ =>
      match refold (some u) u.completionTokens with
      | (some p, some c) => LungSpec.Policy.weightedCost w o p (u.cachedTokens.getD 0) c
      | (_, _) => u.totalTokens.getD 0

theorem cost_none (refold : Option Usage → Option Nat → Option Nat × Option Nat) (w o : Nat) : cost refold w o none = 0 := rfl

theorem cost_split (refold : Option Usage → Option Nat → Option Nat × Option Nat) (w o : Nat) (u : Usage) (p c : Nat)
    (hp : u.promptTokens = some p) (hc : u.completionTokens = some c) :
    cost refold w o (some u) = LungSpec.Policy.weightedCost w o p (u.cachedTokens.getD 0) c := by
  simp [cost, hp, hc]

/-- **A report whose counts are missing, and which `refold` cannot complete, costs its bare total** (its total, else 0). -/
theorem cost_total (refold : Option Usage → Option Nat → Option Nat × Option Nat) (w o : Nat) (u : Usage)
    (h : u.promptTokens = none ∨ u.completionTokens = none) (hr : refold (some u) u.completionTokens = (u.promptTokens, u.completionTokens)) :
    cost refold w o (some u) = u.totalTokens.getD 0 := by
  cases hc : u.completionTokens with
  | none =>
    have hr' : refold (some u) none = (u.promptTokens, none) := by rw [← hc]; exact hr
    rw [cost, hc, hr']
    cases hp : u.promptTokens with
    | none => rfl
    | some p => rfl
  | some c =>
    have hr' : refold (some u) (some c) = (u.promptTokens, some c) := by rw [← hc]; exact hr
    have hp : u.promptTokens = none := by rcases h with h | h <;> simp_all
    simp only [cost, hp, hc, hr']

/-- The prompt and cached tokens of a report that has a prompt count. -/
def cache : Option Usage → Option (Nat × Nat)
  | none => none
  | some u => u.promptTokens.map fun p => (p, u.cachedTokens.getD 0)

/-- A word the library read, with the empty one as none. -/
def nonEmpty : Option String → Option String
  | some "" => none
  | o => o

theorem nonEmpty_ne (o : Option String) (s : String) (h : nonEmpty o = some s) : s ≠ "" := by
  unfold nonEmpty at h
  split at h <;> simp_all

/-- The first choice of a reply is the answer; one with neither text nor calls is a failed call. -/
def read (r : Response) : Except String Reply :=
  match r.choices with
  | [] => .error "no choice in the reply"
  | c :: _ =>
    let content := c.message.content.getD ""
    let calls := (c.message.toolCalls.map callOf).toArray
    if calls.isEmpty && content.trimAscii.isEmpty then .error "empty reply"
    else .ok ⟨content, calls, 0, r.model, c.finishReason, cache r.usage, r.usage, nonEmpty r.provider,
      nonEmpty c.message.reasoning, r.usage.bind (fun x => x.cost)⟩

theorem read_empty (r : Response) (c : Choice) (cs : List Choice) (h : r.choices = c :: cs) (hc : (c.message.content.getD "").trimAscii.isEmpty = true)
    (ht : c.message.toolCalls = []) : read r = .error "empty reply" := by
  simp [read, h, hc, ht]

theorem read_first (r : Response) (c : Choice) (cs : List Choice) (h : r.choices = c :: cs) (rep : Reply) (hr : read r = .ok rep) :
    rep.content = c.message.content.getD "" ∧ rep.finish = c.finishReason ∧ rep.served = r.model := by
  unfold read at hr
  simp only [h] at hr
  split at hr
  · simp at hr
  · simp at hr; subst hr; simp

/-- **The reported cost is the provider's own number, carried whole**: a reply's `reportedCost` is the `usage.cost` the
pinned library read off the answer, or `none` when it reported none — never a zero standing in for an absence
(decision 0032). -/
theorem read_reportedCost (r : Response) (rep : Reply) (hr : read r = .ok rep) :
    rep.reportedCost = r.usage.bind (fun x => x.cost) := by
  obtain ⟨id, model, choices, usage, provider⟩ := r
  cases choices with
  | nil => simp [read] at hr
  | cons c cs =>
    simp only [read] at hr
    split at hr
    · simp at hr
    · simp only [Except.ok.injEq] at hr
      rw [← hr]

theorem read_usage (r : Response) (rep : Reply) (hr : read r = .ok rep) : rep.usage = r.usage := by
  unfold read at hr
  split at hr
  · simp at hr
  · simp at hr
    split at hr
    · simp at hr
    · simp at hr; subst hr; rfl

/-- Missing indexes are read as 0 (the library refuses them by default). -/
def policy : Policy := { missingIndexIsZero := true }

/-- The words an unfinished stream is refused with. -/
def unfinished : String := "the stream ended before its end"

/-- A folded stream as a reply: see the header. -/
def ofOutcome : Except StreamFault Outcome → Except String Reply
  | .error f => .error f.render
  | .ok (.complete r) => read r
  | .ok (.truncated r) =>
    match r.choices with
    | c :: _ => if c.finishReason.isSome then read r else .error unfinished
    | [] => .error unfinished
  | .ok (.errorChunk m _) => .error ("stream error: " ++ m.getD "(no message)")

theorem ofOutcome_error (m : Option String) (r : Response) : ofOutcome (.ok (.errorChunk m r)) = .error ("stream error: " ++ m.getD "(no message)") := rfl

theorem ofOutcome_truncated_unfinished (r : Response) (c : Choice) (cs : List Choice) (h : r.choices = c :: cs) (hf : c.finishReason = none) :
    ofOutcome (.ok (.truncated r)) = .error unfinished := by
  simp [ofOutcome, h, hf]

theorem ofOutcome_complete (r : Response) : ofOutcome (.ok (.complete r)) = read r := rfl

/-- A stream, as it arrives: split, then folded by the library with the lung policy on a missing index. `parse` is the pinned parser's `LeanJson.parseFast` on the data's bytes. -/
def ofStream (parse : String → Option LeanJson.Value) (text : String) : Except String Reply :=
  ofOutcome (foldEvents policy parse (events text))

/-- The words a plain answer that is not JSON is refused with. -/
def notJson : String := "the answer is not JSON"

/-- A plain answer: parsed by `parse` (the pinned parser's `LeanJson.parseFast` on the bytes), decoded by the library, read. -/
def ofPlain (parse : String → Option LeanJson.Value) (raw : String) : Except String Reply :=
  match parse raw with
  | none => .error notJson
  | some v =>
    match OpenAI.decode v with
    | .ok r => read r
    | .error f => .error f.render

theorem ofPlain_notJson (parse : String → Option LeanJson.Value) (raw : String) (h : parse raw = none) : ofPlain parse raw = .error notJson := by
  simp [ofPlain, h]

/-- A plain JSON answer starts with `{` (after white space); anything else is a stream of events. -/
def isJson (raw : String) : Bool := raw.trimAscii.startsWith "{"

/-- The answer of a call, read by the reader of its kind: a plain JSON answer by `plain`, a stream by `stream`. -/
def decode (plain stream : String → Except String Reply) (raw : String) : Except String Reply :=
  if isJson raw then plain raw else stream raw

theorem decode_json (plain stream : String → Except String Reply) (raw : String) (h : isJson raw = true) : decode plain stream raw = plain raw := by
  simp [decode, h]

theorem decode_stream (plain stream : String → Except String Reply) (raw : String) (h : isJson raw = false) : decode plain stream raw = stream raw := by
  simp [decode, h]

/-- **The route and the reasoning of a call are the library's, read from the one reply** (no second parse, no scan of the bytes): what the machine acts on and what the logs keep come from the same `Response`. -/
theorem read_route (r : Response) (rep : Reply) (hr : read r = .ok rep) : rep.provider = nonEmpty r.provider := by
  unfold read at hr
  split at hr
  · simp at hr
  · simp at hr
    split at hr
    · simp at hr
    · simp at hr; subst hr; rfl

theorem read_reasoning (r : Response) (c : Choice) (cs : List Choice) (h : r.choices = c :: cs) (rep : Reply) (hr : read r = .ok rep) :
    rep.reasoning = nonEmpty c.message.reasoning := by
  unfold read at hr
  simp only [h] at hr
  split at hr
  · simp at hr
  · simp at hr; subst hr; rfl

/-! ### Non-vacuity witnesses -/

private def sampleChoiceOk : Choice :=
  { index := some 0
  , message := { content := some "hello", refusal := none, reasoning := some "thought", toolCalls := [] }
  , finishReason := some "stop" }

private def sampleChoiceEmpty : Choice :=
  { index := some 0
  , message := { content := some "   ", refusal := none, reasoning := none, toolCalls := [] }
  , finishReason := none }

private def sampleUsageSplit : Usage :=
  { promptTokens := some 100
  , completionTokens := some 20
  , totalTokens := some 120
  , cachedTokens := some 40
  , reasoningTokens := none
  , cost := none }

private def sampleUsageBare : Usage :=
  { promptTokens := none
  , completionTokens := none
  , totalTokens := some 55
  , cachedTokens := none
  , reasoningTokens := none
  , cost := none }

private def sampleResponseOk : Response :=
  { id := "resp-1", model := some "deepseek-chat", choices := [sampleChoiceOk], usage := some sampleUsageSplit, provider := some "openrouter" }

private def sampleResponseEmpty : Response :=
  { id := "resp-2", model := some "deepseek-chat", choices := [sampleChoiceEmpty], usage := none, provider := none }

/- Non-vacuity for `events_comment`, `args_empty`, `args_ne`, `decode_json`, and `decode_stream`
   (`String.endsWith` and `String.trimAscii` do not reduce in the kernel, so `#guard` runs the compiled path):
   a `:ping` comment line, whitespace vs non-empty args, and `{...}` vs SSE stream dispatch. -/
#guard String.Pos.Raw.get ":ping" 0 == ':'
#guard (":ping" : String).endsWith "
" == false
#guard (":ping" : String).isEmpty == false
#guard args "   " == "{}"
#guard args "{\"x\":1}" == "{\"x\":1}"
#guard isJson " {\"id\":\"1\"}" == true
#guard isJson "data: {}" == false

/-- Non-vacuity for `cost_split` and `cost_total`: split counts weigh via `weightedCost`, and bare total falls back to `totalTokens`. -/
example : cost (fun _ _ => (none, none)) 100 4000 (some sampleUsageSplit) =
      LungSpec.Policy.weightedCost 100 4000 100 40 20 ∧
    cost (fun _ c => (none, c)) 100 4000 (some sampleUsageBare) = 55 := ⟨rfl, rfl⟩

/-- Non-vacuity for `nonEmpty_ne`: `nonEmpty (some "openrouter") = some "openrouter"` and `"openrouter" ≠ ""`. -/
example : nonEmpty (some "openrouter") = some "openrouter" ∧ ("openrouter" : String) ≠ "" :=
  ⟨rfl, by decide⟩

/-- Non-vacuity for `ofOutcome_truncated_unfinished` and `ofPlain_notJson`:
    a truncated stream without `finishReason` returns `unfinished`, and unparsed plain text returns `notJson`. -/
example : ofOutcome (.ok (.truncated sampleResponseEmpty)) = .error unfinished ∧
    ofPlain (fun _ => none) "not-json" = .error notJson := ⟨rfl, rfl⟩

/- Non-vacuity for `read_empty`, `read_first`, `read_reportedCost`, `read_usage`, `read_route`, and `read_reasoning`:
   `sampleResponseEmpty` fails with `"empty reply"`, while `sampleResponseOk` succeeds and preserves all reply fields. -/
#guard match read sampleResponseEmpty with | .error "empty reply" => true | _ => false
#guard match read sampleResponseOk with
  | .ok rep =>
    rep.content == "hello" &&
    rep.finish == some "stop" &&
    rep.served == some "deepseek-chat" &&
    rep.provider == some "openrouter" &&
    rep.reasoning == some "thought" &&
    rep.reportedCost.isNone
  | .error _ => false

end LungSpec.WireReply
