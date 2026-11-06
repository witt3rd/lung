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
* **The cost** is `Policy.weightedCost` of the prompt, the cached and the completion tokens when the provider reports both, else its `total_tokens`, else 0 (`cost_none`, `cost_split`, `cost_total`).
* **A stream is a reply only when it ended as one** (`ofOutcome`): a complete stream, or one that ended without the sentinel after a finish reason (`ofOutcome_truncated_unfinished`: no finish reason
  means the connection broke mid-reply, and a reply that may be half of what the model said is never taken); an `error` chunk is the provider's refusal and what was received is dropped
  (`ofOutcome_error`: the library hands the partial reply over, discarding it is lung's call).
* **A tool-call fragment or a choice with no `index` is read as index 0** (`policy`), as lung always read it; the library refuses it by default.

What is **not** proved: that `Lung.Native.decodeReply` feeds `read` the parse of the provider's text and `events` its bytes (two calls: `LeanJson.parseFast`, then the library's decode or fold);
`impl/Lung/WireReplyCheck.lean` pins the whole against the `Lean.Json` code it replaced (`Native.normalize`, `parseReply`, `servedModel`, `finishReason`, `Llm.parseCache`) and the library's recorded replies.
The differences from that code are deliberate: a tool call with no id or name is refused (it was dropped), a call's name is the first one seen (it was concatenated), a stream with no sentinel and
no finish reason is refused (it was taken), a usage count that is not a natural refuses the reply (it read as absent), and the pinned parser is strict (RFC 8259) where `Lean.Json.parse` was lenient. -/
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
  cost : Nat
  /-- the model the provider says served the call (drift) -/
  served : Option String
  /-- the provider's finish reason, as it wrote it -/
  finish : Option String
  /-- the prompt tokens and the cached ones, when the provider reports a prompt count (cache coherence) -/
  cache : Option (Nat × Nat)
  /-- the provider's whole usage report (completion and reasoning tokens too): the per-call numbers (`LungSpec.CallNumbers`) -/
  usage : Option Usage

/-- Arguments that are empty or white space mean no arguments: `{}`. -/
def args (a : String) : String := if a.trimAscii.isEmpty then "{}" else a

theorem args_empty (a : String) (h : a.trimAscii.isEmpty = true) : args a = "{}" := by simp [args, h]

theorem args_ne (a : String) (h : a.trimAscii.isEmpty = false) : args a = a := by simp [args, h]

def callOf (c : ToolCall) : Call := ⟨c.id, c.name, args c.arguments⟩

/-- The cost of a call: weighed prompt, cached and completion tokens when both counts are reported, else the provider's total, else 0. -/
def cost : Option Usage → Nat
  | none => 0
  | some u =>
    match u.promptTokens, u.completionTokens with
    | some p, some c => LungSpec.Policy.weightedCost p (u.cachedTokens.getD 0) c
    | _, _ => u.totalTokens.getD 0

theorem cost_none : cost none = 0 := rfl

theorem cost_split (u : Usage) (p c : Nat) (hp : u.promptTokens = some p) (hc : u.completionTokens = some c) :
    cost (some u) = LungSpec.Policy.weightedCost p (u.cachedTokens.getD 0) c := by
  simp [cost, hp, hc]

theorem cost_total (u : Usage) (h : u.promptTokens = none ∨ u.completionTokens = none) : cost (some u) = u.totalTokens.getD 0 := by
  rcases h with h | h <;> simp [cost, h]

/-- The prompt and cached tokens of a report that has a prompt count. -/
def cache : Option Usage → Option (Nat × Nat)
  | none => none
  | some u => u.promptTokens.map fun p => (p, u.cachedTokens.getD 0)

/-- The first choice of a reply is the answer; one with neither text nor calls is a failed call. -/
def read (r : Response) : Except String Reply :=
  match r.choices with
  | [] => .error "no choice in the reply"
  | c :: _ =>
    let content := c.message.content.getD ""
    let calls := (c.message.toolCalls.map callOf).toArray
    if calls.isEmpty && content.trimAscii.isEmpty then .error "empty reply"
    else .ok ⟨content, calls, cost r.usage, r.model, c.finishReason, cache r.usage, r.usage⟩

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

/-- **The report is kept whole**: a reply carries exactly the usage the provider reported, so the numbers of a call are its counts and nothing is lost on the way. -/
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

/-! ### The route that served a call (OpenRouter names its backend in every chunk) -/

/-- The key a provider names its backend under, with its closing quote and colon: an unescaped quote is a JSON key, never text (text has its quotes escaped, so `\"provider\":` inside a string does not match). -/
def providerKey : String := "\"provider\":"

def quote : Char := Char.ofNat 34

/-- The word of a quoted value at the head of `cs` (white space may come first): up to the next quote. An empty word, or one with an escape in it, is none. -/
def quotedWord (cs : List Char) : Option String :=
  match cs.dropWhile Char.isWhitespace with
  | q :: rest =>
    if q = quote then
      let p := String.ofList (rest.takeWhile (· != quote))
      if p.isEmpty || p.toList.contains (Char.ofNat 92) then none else some p
    else none
  | [] => none

/-- The backend that served a call, read from the head of the answer (the first chunk of a stream, or a plain answer's top level): the quoted word after the first `"provider":`.
No such key, or a value that is not a clean word, is none. The library's `Response` does not carry it. -/
def providerOf (head : String) : Option String :=
  match head.splitOn providerKey with
  | _ :: piece :: _ => quotedWord piece.toList
  | _ => none

/-- How much of the answer is read for the route: the first chunk carries it. -/
def providerWindow : Nat := 2048

/-- The route of a whole answer: read from its head. -/
def routeOf (raw : String) : Option String := providerOf (raw.take providerWindow).toString

theorem takeWhile_ne_quote (l : List Char) : ∀ c ∈ l.takeWhile (· != quote), c ≠ quote := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro c hc
    by_cases h : (a != quote) = true
    · have e : (a :: l).takeWhile (· != quote) = a :: l.takeWhile (· != quote) := List.takeWhile_cons_of_pos h
      rw [e] at hc
      rcases List.mem_cons.mp hc with rfl | hm
      · simpa using h
      · exact ih c hm
    · have e : (a :: l).takeWhile (· != quote) = [] := List.takeWhile_cons_of_neg (by simpa using h)
      rw [e] at hc
      simp at hc

/-- **A route is one clean word**: never empty, never holding a quote. -/
theorem quotedWord_clean (cs : List Char) (p : String) (h : quotedWord cs = some p) : p ≠ "" ∧ quote ∉ p.toList := by
  unfold quotedWord at h
  split at h
  · rename_i q rest _
    split at h
    · simp only at h
      split at h
      · simp at h
      · simp at h; subst h
        refine ⟨?_, ?_⟩
        · rename_i hc; intro e; simp [e] at hc
        · simp only [String.toList_ofList]
          intro hm
          exact takeWhile_ne_quote _ _ hm rfl
    · simp at h
  · simp at h

theorem providerOf_clean (head p : String) (h : providerOf head = some p) : p ≠ "" ∧ quote ∉ p.toList := by
  unfold providerOf at h
  split at h
  · exact quotedWord_clean _ _ h
  · simp at h

end LungSpec.WireReply
