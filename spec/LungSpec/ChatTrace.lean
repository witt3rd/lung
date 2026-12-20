import LeanJson.Compat
import LungSpec.Codec
import LungSpec.CallNumbers
import LungSpec.ReasoningLog
import LungSpec.Stored
import LungSpec.Outcome
import LungSpec.Session
import LungSpec.Spend
import LungSpec.SpendRun
import LungSpec.CliPlan
/-! # The journal read as typed chat events (the page's event stream; Loamis chat decision)

A chat is a lung session over a repository, one resumed run per message. This module reads the session's journal (`LungSpec.Entry`, the records the journal spec already has: nothing is re-parsed
from text except the record bodies, which are JSON with their own decoders) as a list of **typed chat events**, in the journal's order, with the stream's numbering. It is pure: no model, no clock, no
float, no regex, no match on free text. A thing the journal does not record is `null` or absent; nothing is invented.

## Which records each event comes from

| event (`Body`)    | journal record(s)                                                                                                                       |
|-------------------|------------------------------------------------------------------------------------------------------------------------------------------|
| `user`            | `ev` (`deliver` on the `owner` channel, payload `ref h`) + the earlier `put h text` (write-ahead: the text is durable before the event) |
| `notice`          | `rec` kind `reminder` (`Outcome.reminderKind`, the harness's one reminder) + the owner `deliver` that follows it (+ the `put` of its words): the harness's own message, NOT the user's; it starts no turn |
| `usage`           | `rec` kind `usage` (`CallNumbers.Call`: prompt, cached, completion tokens, `pico`); `spentPico` is `Spend.callCost` of the call's usage under the route's prices (the reader's parameter) |
| `thinking`        | `rec` kind `reasoning` (`ReasoningLog.Rec`) + the reasoning count of the call's `usage` record just before it (fixed order of the handler) |
| `assistant`       | `ev llm_reply` (payload `ref h`) + `put h`: the plain text when the reply made no call, else the `content` of the stored assistant envelope (`Stored.asstJson`) |
| `toolCall`        | the same `llm_reply` + `put h`: one event per call of the envelope, in order (`id`, `name`, `args`)                                         |
| `toolResult`      | `ev tool_done` + `put h`: the stored `lung:tool` envelope (`Stored.toolJson`); `ok` is the typed outcome (`ToolOutcome.isOk`); `id` is the provider id of the call with that machine id (from the `llm_reply` that made it) |
| `turnEnd`/`refusal` | the round-end record (`Session.roundKind`) or the run's `outcome` record, read by `Outcome.decode` (the typed outcome): `endBody`; once per turn |

## What the journal does NOT record (so it is null, empty or absent here)

* **The reasoning text**: the journal holds the hash and size of a file beside it (`ReasoningLog.Rec`), never the text: `thinking.text` is always `null`.
* **The full text of an excerpted tool result and its handle**: the whole text is stored as its own `put`, but nothing typed links it to the result (the link is in the excerpt's prose note, which is never read):
  `toolResult.pointer` is always `null` and `size` is the byte size of the `output` as recorded (the excerpt).
* **A refused call's result**: a call the machine refuses (bad arguments, denied, repeated) is answered inside the machine and is not journaled: it has a `toolCall` and no `toolResult`.
* **A failed model call** (`llm_failed`): no event (the retry ladder decides; the turn's end is its outcome). **A call breaker's refusal** is `llm_failed` of class `quota`, which a provider's own quota also is: no typed difference, so
  no `refusal` from it; a refusal here is an outcome of kind `fuse`, `unpriced` or `noProgress` (the spend governor's stops).
* **The cost of a call** is priced by the READER, from the operator's route prices (`events`' parameter), by the one function a worker's account uses (`Spend.callCost`): the cost the journal itself recorded (`pico`, written when spend control is on) wins, as a provider's reported cost does there; with neither it is `null` (never zero, never a guess). A failed call (`ok = false`) is not priced.
* **A cut-off reply's steer** is journaled as an owner `deliver` like the commissioner's message and has no typed marker: it reads as a `user` event.

## The reminder is not the user

The harness gives ONE reminder when a turn ends without `finish`: it journals a record of kind `Outcome.reminderKind` (the record `Outcome.remindersOf` reads), stores its words and delivers them on the owner's channel, as a steer. The reader keeps the typed fact
"a reminder record was seen" (`Ctx.reminder`) and the next owner delivery is that reminder: a `notice` of the current turn, not a `user` event. Every other owner delivery is a `user` event. No word of any text decides.

## Numbering

`seq` is the event's 1-based position in the session's whole event list; `turn` is 1 at the first `user` event and rises by one at each later one (a `notice` belongs to the turn it falls in and does not start one); records before any `user` event are turn 0 and emit nothing (they still
feed the store: a `put` before the first message is how the message is read). A `cancel` event in a turn makes its end `aborted`.

incubating: none (specific to lung's journal). -/
open LeanJson.Compat LungSpec.System

namespace LungSpec.ChatTrace

/-- How a turn ended (the contract's three words). -/
inductive TurnOutcome where
  | answered | failed | aborted
  deriving DecidableEq, Repr

def TurnOutcome.name : TurnOutcome → String
  | .answered => "answered" | .failed => "failed" | .aborted => "aborted"

/-- What an event says, without its numbers. -/
inductive Body where
  | user (text : String)
  | notice (text : String)
  | thinking (text : Option String) (tokens : Option Nat)
  | toolCall (id tool input : String)
  | toolResult (id : String) (ok : Bool) (output : String) (size : Nat) (pointer : Option String)
  | assistant (text : String)
  | usage (promptTokens cachedTokens outputTokens : Nat) (spentPico : Option String)
  | turnEnd (outcome : TurnOutcome) (reason : Option String)
  | refusal (reason : String)
  deriving DecidableEq, Repr

/-- A chat event: its place in the session, its turn, what it says. -/
structure ChatEvent where
  seq : Nat
  turn : Nat
  body : Body
  deriving DecidableEq, Repr

/-- The end of a turn (`turnEnd` or `refusal`): nothing follows a refusal in its turn. -/
def Body.isEnd : Body → Bool
  | .turnEnd .. | .refusal _ => true
  | _ => false

/-! ## The typed outcome's reading -/

/-- The spend governor's stops: a typed refusal of the turn, not a failure of it. -/
def refusalKind : VbmWork.Kind → Bool
  | .fuse | .unpriced | .noProgress => true
  | _ => false

/-- **How a turn ends, from its typed outcome** (and whether a `cancel` was journaled in it): a cancelled turn is `aborted`; a blocked outcome of a spend stop is a `refusal`; any other blocked outcome is `failed`
with its reason; every other tag is `answered`. No word of any text decides. -/
def endBody (o : VbmWork.Outcome) (cancelled : Bool) : Body :=
  if cancelled then .turnEnd .aborted none
  else match o with
    | .blocked k r _ => if refusalKind k then .refusal r else .turnEnd .failed (some r)
    | _ => .turnEnd .answered none

/-! ## The reading state -/

/-- What the records so far have told the reader: the stored texts (newest first), the machine ids of the calls made (newest first, to the provider's id), the last call's reasoning count, the turn,
and whether this turn has been cancelled or ended. -/
structure Ctx where
  puts : List (Nat × String) := []
  calls : List (Nat × String) := []
  reasoning : Option Nat := none
  turn : Nat := 0
  cancelled : Bool := false
  ended : Bool := false
  /-- A reminder record was read and its delivery has not come yet: the next owner delivery is the harness's reminder, not the user. -/
  reminder : Bool := false
  /-- The route's prices (the operator's), picodollars per token: what the reader prices a call with. -/
  prices : Option Spend.Prices := none
  reasoningTexts : List (String × String) := []

/-- The reader's state: its context and the number of events emitted. -/
structure St where
  ctx : Ctx := {}
  seq : Nat := 0

/-- The stored text of a handle (`""` for one not stored: the failure payloads and the system text). -/
def Ctx.text (c : Ctx) (h : Nat) : String := (List.lookup h c.puts).getD ""

def Ctx.payloadText (c : Ctx) : Payload → String
  | .ref h _ => c.text h
  | .failure _ => ""

/-- The name of the one native tool, whose arguments are `{"code": ...}`. -/
def pythonName : String := "python"

/-- A call's input: for the python tool its `code`; for any other, or arguments that do not read, the arguments as sent. -/
def inputOf (tool args : String) : String :=
  if tool = pythonName then
    match Json.parse args with
    | .ok j => (match j.getObjVal? "code" with | .ok (.str s) => s | _ => args)
    | .error _ => args
  else args

/-- The stored text of a reply, read: with no call it is the reply's text; with calls it is the assistant envelope (the reply event's `calls` is typed: the machine stores the envelope exactly when it made calls,
`Reply.storedText`). `none`: the envelope does not read. -/
def readReply (text : String) (calls : List ToolCall) : Option (String × List Stored.Call) :=
  if calls.isEmpty then some (text, [])
  else (Json.parse text).toOption.bind fun j => (Stored.asstOfJson j).map fun r => (r.1, r.2.toList)

/-- A retired scoped reader cannot reauthorize old disclosures. Refuse
    journals that invoked its reserved tool, without replaying any effects. -/
def retiredAccess (entries : Array Entry) : Bool := Id.run do
  let mut texts : Array String := #[]
  for e in entries do
    match e with
    | .put _ text => texts := texts.push text
    | .ev (.llmReply (.ref h _) _ cs _) _ =>
      if let some (_, calls) := readReply (texts[h]?.getD "") cs then
        if calls.any (fun c => c.name.startsWith "mcp__" && c.name.endsWith "__finding") then return true
    | _ => pure ()
  return false

def retiredRefusal := "journal requires a retired access binding"

/-- A reply's events: its text (when it has any), then each call. -/
def replyBodies (content : String) (cs : List Stored.Call) : List Body :=
  (if content.isEmpty then [] else [.assistant content]) ++ cs.map fun c => .toolCall c.id c.name (inputOf c.name c.args)

/-- A tool result's stored envelope, read: the provider's id and the content the model saw. -/
def readResult (text : String) : Option (String × String) :=
  (Json.parse text).toOption.bind Stored.toolOfJson

/-- **A call's `usage` body, priced**: the call's usage under the route's prices by `Spend.callCost`, the function a worker's account uses (the cost the journal recorded, `pico`, is the `reported` one and wins),
as exact integer picodollars in decimal; `none` when the function refuses (no prices and no recorded cost, or `cached > prompt`). A failed call (`ok = false`) has no usage to price: only what the journal recorded. -/
def usageBody (prices : Option Spend.Prices) (n : CallNumbers.Call) : Body :=
  .usage n.prompt n.cached n.completion
    (if n.ok then (Spend.callCost prices ⟨n.prompt, n.cached, n.completion, n.pico⟩).toOption.map toString else n.pico.map toString)

/-- The record of a usage: one `usage` event; remembers the reasoning count for the `thinking` that follows. -/
def usageRec (c : Ctx) (j : String) : Ctx × List Body :=
  match (Json.parse j).toOption.bind CallNumbers.Call.ofJson with
  | some n => ({ c with reasoning := n.reasoning }, [usageBody c.prices n])
  | none => (c, [])

/-- The reasoning record of a call: one `thinking`, hydrating the redacted out-of-line text when `<journal>.reasoning/<hash>` is supplied. -/
def reasoningRec (c : Ctx) (j : String) : List Body :=
  match (Json.parse j).toOption.bind ReasoningLog.Rec.ofJson with
  | some (.stored h _) => [.thinking (c.reasoningTexts.lookup h) c.reasoning]
  | some .absent => [.thinking none c.reasoning]
  | none => []

/-- A round-end or run-end record: the turn's end, once. -/
def endRec (c : Ctx) (j : String) : Ctx × List Body :=
  match (Json.parse j).toOption.bind LungSpec.Outcome.decode with
  | some o => if c.ended then (c, []) else ({ c with ended := true }, [endBody o c.cancelled])
  | none => (c, [])

/-- Is this record kind one that ends a turn: the round end's or the run's. -/
def isEndKind (k : String) : Bool := k == Session.roundKind || k == "outcome"

/-- **What one record says**: the new context and the bodies of its events, in order. -/
def bodies (c : Ctx) : Entry → Ctx × List Body
  | .put h t => ({ c with puts := (h, t) :: c.puts }, [])
  | .header _ => (c, [])
  | .ev e _ =>
    match e with
    | .deliver .owner ⟨_, p⟩ =>
      if c.reminder then ({ c with reminder := false }, [.notice (c.payloadText p)])
      else ({ c with turn := c.turn + 1, cancelled := false, ended := false }, [.user (c.payloadText p)])
    | .llmReply p _ calls _ =>
      match readReply (c.payloadText p) calls with
      | some (content, cs) => ({ c with calls := (calls.map (·.id)).zip (cs.map (·.id)) ++ c.calls }, replyBodies content cs)
      | none => (c, [])
    | .toolDone r h _ =>
      let env := readResult (c.text h)
      let out := (env.map (·.2)).getD ""
      let id := ((List.lookup r.callId c.calls).orElse fun _ => env.map (·.1)).getD (toString r.callId)
      (c, [.toolResult id r.outcome.isOk out out.utf8ByteSize none])
    | .cancel => ({ c with cancelled := true }, [])
    | _ => (c, [])
  | .record k j =>
    if k == CallNumbers.usageKind then usageRec c j
    else if k == ReasoningLog.kind then (c, reasoningRec c j)
    else if isEndKind k then endRec c j
    else if k == LungSpec.Outcome.reminderKind then ({ c with reminder := true }, [])
    else (c, [])

/-! ## Numbering -/

/-- Where an event comes from: the index of its journal record, and its place among that record's events. -/
abbrev Src := Nat × Nat

def Src.lt (a b : Src) : Prop := a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

/-- The events of one record, numbered from the next `seq`, in turn `turn`; `j` is the place of the first among the record's events. -/
def number (i turn : Nat) : Nat → Nat → List Body → List (Src × ChatEvent)
  | _, _, [] => []
  | s, j, b :: bs => ((i, j), ⟨s + 1, turn, b⟩) :: number i turn (s + 1) (j + 1) bs

/-- The record number `i`'s events, numbered; records before the first message (turn 0) emit nothing. -/
def emit (st : St) (i : Nat) (r : Ctx × List Body) : St × List (Src × ChatEvent) :=
  if r.1.turn = 0 then (⟨r.1, st.seq⟩, [])
  else (⟨r.1, st.seq + r.2.length⟩, number i r.1.turn st.seq 0 r.2)

def step (st : St) (i : Nat) (e : Entry) : St × List (Src × ChatEvent) := emit st i (bodies st.ctx e)

/-- The reader's initial state: nothing read, the route's prices (the operator's; `none` when not given). -/
def St.init (prices : Option Spend.Prices) (reasoningTexts : List (String × String) := []) : St :=
  { ctx := { prices, reasoningTexts } }

/-- The fold over the records from index `i`, with the reader's state: the state after, and the events. -/
def go : St → Nat → List Entry → St × List (Src × ChatEvent)
  | st, _, [] => (st, [])
  | st, i, e :: es =>
    let r := step st i e
    let s := go r.1 (i + 1) es
    (s.1, r.2 ++ s.2)

/-- **The events of a journal with their sources**: each event with the record it comes from and its place in that record's group. -/
def eventsSrc (rs : List Entry) (prices : Option Spend.Prices) (reasoningTexts : List (String × String) := []) : List (Src × ChatEvent) :=
  (go (St.init prices reasoningTexts) 0 rs).2

/-- **The chat events of a journal**: a function of its records, in their order, and of the route's prices (the operator's, `none` when not given), which only the `usage` events' `spentPico` read. -/
def events (rs : List Entry) (prices : Option Spend.Prices := none) (reasoningTexts : List (String × String) := []) : List ChatEvent :=
  (eventsSrc rs prices reasoningTexts).map (·.2)

/-- **The events after the `n`th** (those with `seq` above `n`): what a reader that has seen `n` events reads next. -/
def after (n : Nat) (es : List ChatEvent) : List ChatEvent := es.filter fun e => n < e.seq

/-! ## The contract's JSON (keys in the stated order; the text is built, not a `Json` object, which sorts its keys) -/

def jstr (s : String) : String := (Json.str s).compress

def jopt (s : Option String) : String := match s with | some t => jstr t | none => "null"

def jnum (n : Nat) : String := toString n

def Body.kindName : Body → String
  | .user _ => "user" | .notice _ => "notice" | .thinking .. => "thinking" | .toolCall .. => "toolCall" | .toolResult .. => "toolResult"
  | .assistant _ => "assistant" | .usage .. => "usage" | .turnEnd .. => "turnEnd" | .refusal _ => "refusal"

/-- The fields of a kind, after `seq`, `turn`, `kind`, in the contract's order, as `"key":value` pieces. -/
def Body.fields : Body → List String
  | .user t => ["\"text\":" ++ jstr t]
  | .notice t => ["\"text\":" ++ jstr t]
  | .thinking t n => ["\"text\":" ++ jopt t, "\"tokens\":" ++ (match n with | some k => jnum k | none => "null")]
  | .toolCall id tool input => ["\"id\":" ++ jstr id, "\"tool\":" ++ jstr tool, "\"input\":" ++ jstr input]
  | .toolResult id ok out size ptr =>
    ["\"id\":" ++ jstr id, "\"ok\":" ++ (if ok then "true" else "false"), "\"output\":" ++ jstr out, "\"size\":" ++ jnum size, "\"pointer\":" ++ jopt ptr]
  | .assistant t => ["\"text\":" ++ jstr t]
  | .usage p c o s => ["\"promptTokens\":" ++ jnum p, "\"cachedTokens\":" ++ jnum c, "\"outputTokens\":" ++ jnum o, "\"spentPico\":" ++ jopt s]
  | .turnEnd o r => ["\"outcome\":" ++ jstr o.name, "\"reason\":" ++ jopt r]
  | .refusal r => ["\"reason\":" ++ jstr r]

/-- **One event as its line**: a JSON object with `seq`, `turn`, `kind` and then the kind's fields, in that order. -/
def ChatEvent.toJson (e : ChatEvent) : String :=
  "{" ++ ",".intercalate (["\"seq\":" ++ jnum e.seq, "\"turn\":" ++ jnum e.turn, "\"kind\":" ++ jstr e.body.kindName] ++ e.body.fields) ++ "}"

/-! ## Theorems -/

/-- The number of events of a group is its length, and what `number` makes is what the numbering says. -/
theorem number_length (i t : Nat) : ∀ (bs : List Body) (s j : Nat), (number i t s j bs).length = bs.length
  | [], _, _ => rfl
  | _ :: bs, s, j => by simp [number, number_length i t bs]

theorem number_seq (i t : Nat) : ∀ (bs : List Body) (s j : Nat), (number i t s j bs).map (·.2.seq) = List.range' (s + 1) bs.length
  | [], _, _ => rfl
  | _ :: bs, s, j => by simp [number, number_seq i t bs, List.range'_succ]

theorem number_mem (i t : Nat) : ∀ (bs : List Body) (s j : Nat) (x : Src × ChatEvent), x ∈ number i t s j bs → x.1.1 = i ∧ j ≤ x.1.2
  | [], _, _, _, h => by simp [number] at h
  | _ :: bs, s, j, x, h => by
    simp only [number, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, Nat.le_refl _⟩
    · have := number_mem i t bs (s + 1) (j + 1) x h
      exact ⟨this.1, by omega⟩

theorem number_turn (i t : Nat) : ∀ (bs : List Body) (s j : Nat) (x : Src × ChatEvent), x ∈ number i t s j bs → x.2.turn = t
  | [], _, _, _, h => by simp [number] at h
  | _ :: bs, s, j, x, h => by
    simp only [number, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact number_turn i t bs (s + 1) (j + 1) x h

theorem number_src (i t : Nat) : ∀ (bs : List Body) (s j : Nat), List.Pairwise Src.lt ((number i t s j bs).map Prod.fst)
  | [], _, _ => by simp [number]
  | _ :: bs, s, j => by
    simp only [number, List.map_cons, List.pairwise_cons, List.mem_map]
    refine ⟨?_, number_src i t bs (s + 1) (j + 1)⟩
    rintro _ ⟨x, hx, rfl⟩
    have := number_mem i t bs (s + 1) (j + 1) x hx
    exact Or.inr ⟨this.1.symm, by omega⟩

/-- **What one record adds is numbered from the next place, in order, in one turn, from one source.** -/
theorem step_props (st : St) (i : Nat) (e : Entry) :
    (step st i e).2.map (·.2.seq) = List.range' (st.seq + 1) (step st i e).2.length ∧
    (step st i e).1.seq = st.seq + (step st i e).2.length ∧
    (∀ x ∈ (step st i e).2, x.1.1 = i) ∧ List.Pairwise Src.lt ((step st i e).2.map Prod.fst) ∧
    (∀ x ∈ (step st i e).2, x.2.turn = (step st i e).1.ctx.turn) := by
  unfold step emit
  split
  · simp
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [number_seq, number_length]
    · simp [number_length]
    · intro x hx; exact (number_mem _ _ _ _ _ x hx).1
    · exact number_src _ _ _ _ _
    · intro x hx; exact number_turn _ _ _ _ _ x hx

theorem go_props : ∀ (es : List Entry) (st : St) (i : Nat),
    (go st i es).2.map (·.2.seq) = List.range' (st.seq + 1) (go st i es).2.length ∧
    (go st i es).1.seq = st.seq + (go st i es).2.length ∧
    (∀ x ∈ (go st i es).2, i ≤ x.1.1) ∧ List.Pairwise Src.lt ((go st i es).2.map Prod.fst)
  | [], st, i => by simp [go]
  | e :: es, st, i => by
    obtain ⟨h1, h2, h3, h4, -⟩ := step_props st i e
    obtain ⟨g1, g2, g3, g4⟩ := go_props es (step st i e).1 (i + 1)
    simp only [go, List.map_append, List.length_append]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h1, g1, h2]
      have := @List.range'_append (st.seq + 1) (step st i e).2.length (go (step st i e).1 (i + 1) es).2.length 1
      rw [Nat.one_mul] at this
      rw [← this]
      have e3 : st.seq + (step st i e).2.length + 1 = st.seq + 1 + (step st i e).2.length := by omega
      rw [e3]
    · rw [g2, h2]; omega
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [h3 x hx]; exact Nat.le_refl _
      · have := g3 x hx; omega
    · rw [List.pairwise_append]
      refine ⟨h4, g4, ?_⟩
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
      have := g3 y hy
      exact Or.inl (by rw [h3 x hx]; omega)

/-- **Every event's `seq` is its position**: the `seq` values are exactly `1..n`, and never repeat. -/
theorem events_seq (prices : Option Spend.Prices) (rs : List Entry) : (events rs prices).map (·.seq) = List.range' 1 (events rs prices).length := by
  have := (go_props rs (St.init prices) 0).1
  simpa [events, eventsSrc, St.init, List.map_map, Function.comp_def] using this

theorem events_seq_get (prices : Option Spend.Prices) (rs : List Entry) (k : Nat) (hk : k < (events rs prices).length) : ((events rs prices)[k]'hk).seq = k + 1 := by
  have h := events_seq prices rs
  have h2 : ((events rs prices).map (·.seq))[k]'(by simpa using hk) = (List.range' 1 (events rs prices).length)[k]'(by simpa using hk) := by simp [h]
  simpa [List.getElem_range'] using (by simpa [Nat.add_comm] using h2 : ((events rs prices)[k]'hk).seq = 1 + k) |> fun h => by omega

/-- **Order is the journal's**: the sources of the events strictly increase (record index, then place in the record's group). -/
theorem eventsSrc_increasing (prices : Option Spend.Prices) (rs : List Entry) : List.Pairwise Src.lt ((eventsSrc rs prices).map Prod.fst) := (go_props rs (St.init prices) 0).2.2.2

/-- **Reading a longer journal splits at the records read before**: the events of the whole are the events of the first part and then what the rest adds, read from the state the first part left. -/
theorem go_append : ∀ (rs ss : List Entry) (st : St) (i : Nat),
    go st i (rs ++ ss) = ((go (go st i rs).1 (i + rs.length) ss).1, (go st i rs).2 ++ (go (go st i rs).1 (i + rs.length) ss).2)
  | [], ss, st, i => by simp [go]
  | e :: rs, ss, st, i => by
    simp only [List.cons_append, go, List.length_cons]
    rw [go_append rs ss (step st i e).1 (i + 1)]
    have : i + 1 + rs.length = i + (rs.length + 1) := by omega
    rw [this]; simp [List.append_assoc]

/-- **Append-only**: reading a longer journal never changes events already seen; the new events come after them. -/
theorem events_append (prices : Option Spend.Prices) (rs ss : List Entry) :
    events (rs ++ ss) prices = events rs prices ++ ((go (go (St.init prices) 0 rs).1 rs.length ss).2.map (·.2)) := by
  simp [events, eventsSrc, go_append, List.map_append]

/-- **A prefix of the records gives a prefix of the events.** -/
theorem events_prefix (prices : Option Spend.Prices) (rs : List Entry) (k : Nat) : (events (rs.take k) prices).IsPrefix (events rs prices) := by
  refine ⟨(go (go (St.init prices) 0 (rs.take k)).1 (rs.take k).length (rs.drop k)).2.map (·.2), ?_⟩
  rw [← events_append, List.take_append_drop]

/-! ### Resumption -/

theorem filter_seq_drop : ∀ (l : List ChatEvent) (n s : Nat), l.map (·.seq) = List.range' s l.length → l.filter (fun e => n < e.seq) = l.drop (n + 1 - s)
  | [], _, _, _ => by simp
  | e :: t, n, s, h => by
    simp only [List.map_cons, List.length_cons, List.range'_succ, List.cons.injEq] at h
    obtain ⟨hs, ht⟩ := h
    have ih := filter_seq_drop t n (s + 1) ht
    have hall : ∀ x ∈ t, s < x.seq := by
      intro x hx
      have : x.seq ∈ List.range' (s + 1) t.length := by rw [← ht]; exact List.mem_map_of_mem hx
      rw [List.mem_range'_1] at this; omega
    by_cases hn : n < s
    · have : t.filter (fun e => n < e.seq) = t := by
        rw [List.filter_eq_self]; intro x hx; have := hall x hx; simpa using (by omega : n < x.seq)
      simp only [List.filter_cons, hs, hn, decide_true, ite_true, this]
      have : n + 1 - s = 0 := by omega
      simp [this]
    · simp only [List.filter_cons, hs, hn, decide_false, Bool.false_eq_true, ite_false, ih]
      have : n + 1 - s = (n + 1 - (s + 1)) + 1 := by omega
      rw [this]; rfl

/-- **`after n` is the suffix**: the events of a journal after the `n`th are what is left when `n` are dropped. -/
theorem after_eq_drop (prices : Option Spend.Prices) (n : Nat) (rs : List Entry) : after n (events rs prices) = (events rs prices).drop n := by
  have := filter_seq_drop (events rs prices) n 1 (events_seq prices rs)
  simpa [after] using this

/-- **Resumption**: the first `n` events and the events after the `n`th are the whole list, so a reader that has seen `n` events and reads again gets exactly the rest. -/
theorem events_take_after (prices : Option Spend.Prices) (n : Nat) (rs : List Entry) : events rs prices = (events rs prices).take n ++ after n (events rs prices) := by
  rw [after_eq_drop, List.take_append_drop]

/-- **The live stream**: a reader that has seen all the events of a journal, and reads it again after more records were appended, gets exactly the new events, and the events it saw are unchanged. -/
theorem resume (prices : Option Spend.Prices) (rs ss : List Entry) :
    after (events rs prices).length (events (rs ++ ss) prices) = (go (go (St.init prices) 0 rs).1 rs.length ss).2.map (·.2) ∧
    events (rs ++ ss) prices = events rs prices ++ after (events rs prices).length (events (rs ++ ss) prices) := by
  have h : after (events rs prices).length (events (rs ++ ss) prices) = (go (go (St.init prices) 0 rs).1 rs.length ss).2.map (·.2) := by
    rw [after_eq_drop, events_append, List.drop_left]
  exact ⟨h, by rw [h, ← events_append]⟩

/-! ### An end body comes only from a typed outcome record -/

/-- A usage record never makes an end body. -/
theorem usageRec_not_end (c : Ctx) (j : String) (b : Body) (hb : b ∈ (usageRec c j).2) : b.isEnd = false := by
  unfold usageRec at hb
  cases h : (Json.parse j).toOption.bind CallNumbers.Call.ofJson with
  | none => rw [h] at hb; simp at hb
  | some n =>
    rw [h] at hb
    simp only [List.mem_singleton] at hb
    subst hb; rfl

/-- A reasoning record never makes an end body. -/
theorem reasoningRec_not_end (c : Ctx) (j : String) (b : Body) (hb : b ∈ reasoningRec c j) : b.isEnd = false := by
  unfold reasoningRec at hb
  cases h : (Json.parse j).toOption.bind ReasoningLog.Rec.ofJson with
  | none => rw [h] at hb; simp at hb
  | some r =>
    cases r <;> (rw [h] at hb; simp only [List.mem_singleton] at hb; subst hb; rfl)

/-- A body of an end record is the end of the typed outcome its text decodes to, read with the context's `cancelled` flag. -/
theorem endRec_end (c : Ctx) (j : String) (b : Body) (hb : b ∈ (endRec c j).2) :
    ∃ o, (Json.parse j).toOption.bind LungSpec.Outcome.decode = some o ∧ b = endBody o c.cancelled := by
  unfold endRec at hb
  cases h : (Json.parse j).toOption.bind LungSpec.Outcome.decode with
  | none => rw [h] at hb; simp at hb
  | some o =>
    rw [h] at hb
    refine ⟨o, rfl, ?_⟩
    by_cases hc : c.ended = true
    · simp [hc] at hb
    · simp only [hc, ite_false, Bool.false_eq_true, List.mem_singleton] at hb
      exact hb

/-- A reply's bodies are never an end. -/
theorem replyBodies_not_end (content : String) (cs : List Stored.Call) (b : Body) (hb : b ∈ replyBodies content cs) : b.isEnd = false := by
  unfold replyBodies at hb
  simp only [List.mem_append, List.mem_map] at hb
  rcases hb with hb | ⟨_, _, rfl⟩
  · split at hb
    · simp at hb
    · simp only [List.mem_singleton] at hb; subst hb; rfl
  · rfl

/-- The reading of one record, by its kind. -/
theorem bodies_record (c : Ctx) (k j : String) : bodies c (.record k j) =
    (if k == CallNumbers.usageKind then usageRec c j
    else if k == ReasoningLog.kind then (c, reasoningRec c j)
    else if isEndKind k then endRec c j
    else if k == LungSpec.Outcome.reminderKind then ({ c with reminder := true }, [])
    else (c, [])) := rfl

/-- **A turn ends only from the journal's typed outcome record**: an end body (`turnEnd` or `refusal`) comes only from a record of a round-end or outcome kind whose body decodes as a typed outcome, and is that outcome's `endBody`; never from text, a model reply, a tool result, a usage record or a reasoning record. -/
theorem bodies_end (c : Ctx) (e : Entry) (b : Body) (hb : b ∈ (bodies c e).2) (he : b.isEnd = true) :
    ∃ k j o, e = .record k j ∧ isEndKind k = true ∧ (Json.parse j).toOption.bind LungSpec.Outcome.decode = some o ∧ b = endBody o c.cancelled := by
  cases e with
  | put h t => simp [bodies] at hb
  | header _ => simp [bodies] at hb
  | ev e _ =>
    exfalso
    simp only [bodies] at hb
    cases e with
    | deliver ch m =>
      cases ch with
      | owner =>
        by_cases hr : c.reminder = true
        · simp only [hr, ite_true, List.mem_singleton] at hb; subst hb; simp [Body.isEnd] at he
        · simp only [hr, ite_false, Bool.false_eq_true, List.mem_singleton] at hb; subst hb; simp [Body.isEnd] at he
      | _ => simp at hb <;> (try subst hb) <;> simp_all [Body.isEnd]
    | llmReply p r calls u =>
      simp only at hb
      cases h : readReply (c.payloadText p) calls with
      | none => rw [h] at hb; simp at hb
      | some v =>
        rw [h] at hb
        have := replyBodies_not_end v.1 v.2 b hb
        simp [this] at he
    | toolDone r h o =>
      simp only [List.mem_singleton] at hb
      subst hb; simp [Body.isEnd] at he
    | _ => simp_all
  | record k j =>
    refine ⟨k, j, ?_⟩
    rw [bodies_record] at hb
    by_cases h1 : (k == CallNumbers.usageKind) = true
    · simp only [h1, ite_true] at hb
      have := usageRec_not_end c j b hb
      simp [this] at he
    · simp only [h1, ite_false, Bool.false_eq_true] at hb
      by_cases h2 : (k == ReasoningLog.kind) = true
      · simp only [h2, ite_true] at hb
        have := reasoningRec_not_end c j b hb
        simp [this] at he
      · simp only [h2, ite_false, Bool.false_eq_true] at hb
        by_cases h3 : isEndKind k = true
        · simp only [h3, ite_true] at hb
          obtain ⟨o, ho, hbo⟩ := endRec_end c j b hb
          exact ⟨o, rfl, h3, ho, hbo⟩
        · simp only [h3, ite_false, Bool.false_eq_true] at hb
          split at hb <;> simp at hb

/-- **Non-vacuity**: a round-end record whose body decodes as a typed outcome `o` does produce its end body (so the hypothesis of `bodies_end` can be met). -/
theorem bodies_roundEnd_witness (c : Ctx) (j : String) (o : VbmWork.Outcome) (hc : c.ended = false)
    (h : (Json.parse j).toOption.bind LungSpec.Outcome.decode = some o) :
    (bodies c (Entry.record Session.roundKind j)).2 = [endBody o c.cancelled] := by
  rw [bodies_record]
  have h1 : (Session.roundKind == CallNumbers.usageKind) = false := by decide
  have h2 : (Session.roundKind == ReasoningLog.kind) = false := by decide
  have h3 : isEndKind Session.roundKind = true := by decide
  simp [h1, h2, h3, endRec, h, hc]

/-- The witness's hypotheses hold for a concrete record: the round end of the outcome `done` (its text reads back, as in `Session.endReads`, the toolchain's JSON text functions). -/
theorem bodies_roundEnd_done (hp : Session.endReads (VbmWork.Outcome.done [])) (hok : (VbmWork.Outcome.done []).ok = true) :
    (bodies {} (Session.roundRecord (VbmWork.Outcome.done []))).2 = [.turnEnd .answered none] := by
  have h : (Json.parse (Json.compress ((VbmWork.Outcome.done []).toJson))).toOption.bind LungSpec.Outcome.decode
      = some (VbmWork.Outcome.done []) := by
    simp only [Session.endReads] at hp
    rw [hp]
    exact LungSpec.Outcome.decode_toJson hok
  exact bodies_roundEnd_witness {} _ _ rfl h

/-! ### The reminder is a notice, and the usage is priced -/

/-- **A reminder's delivery is a `notice` and starts no turn**: with a reminder record read and not yet delivered, the next owner delivery is the harness's words, in the current turn, and the flag is spent. -/
theorem bodies_notice (c : Ctx) (m : Envelope) (src : Option String) (hr : c.reminder = true) :
    bodies c (.ev (.deliver .owner m) src) = ({ c with reminder := false }, [.notice (c.payloadText m.payload)]) := by
  simp [bodies, hr]

/-- **A reminder does not change the turn.** -/
theorem bodies_notice_turn (c : Ctx) (m : Envelope) (src : Option String) (hr : c.reminder = true) :
    (bodies c (.ev (.deliver .owner m) src)).1.turn = c.turn := by
  rw [bodies_notice c m src hr]

/-- **Every other owner delivery is the user's**: with no reminder pending it opens the next turn. -/
theorem bodies_user (c : Ctx) (m : Envelope) (src : Option String) (hr : c.reminder = false) :
    bodies c (.ev (.deliver .owner m) src) = ({ c with turn := c.turn + 1, cancelled := false, ended := false }, [.user (c.payloadText m.payload)]) := by
  simp [bodies, hr]

/-- **A reminder record only raises the flag**: it emits nothing and changes nothing else (its kind is `Outcome.reminderKind`, the one `Outcome.remindersOf` reads). -/
theorem bodies_reminderRec (c : Ctx) (j : String) :
    bodies c (.record LungSpec.Outcome.reminderKind j) = ({ c with reminder := true }, []) := by
  rw [bodies_record]
  have h1 : (LungSpec.Outcome.reminderKind == CallNumbers.usageKind) = false := by decide
  have h2 : (LungSpec.Outcome.reminderKind == ReasoningLog.kind) = false := by decide
  have h3 : isEndKind LungSpec.Outcome.reminderKind = false := by decide
  simp [h1, h2, h3]

/-- **Non-vacuity and the numbering, on a whole journal**: the message "q", then a reminder (the record, its words stored, its delivery on the same channel), then a second real message "q2". The reminder is a `notice` in turn 1 whose `seq` counts (2),
and the message after it is a `user` event of turn 2 (`seq` 3): the turns are the user's, not the harness's. -/
example : events
    [.put 1 "q", .ev (.deliver .owner ⟨0, .ref 1 1⟩), .put 2 "[r]", .record LungSpec.Outcome.reminderKind "[r]", .ev (.deliver .owner ⟨0, .ref 2 3⟩), .put 3 "q2", .ev (.deliver .owner ⟨0, .ref 3 2⟩)] none
    = [⟨1, 1, .user "q"⟩, ⟨2, 1, .notice "[r]"⟩, ⟨3, 2, .user "q2"⟩] := by decide

/-- The same journal read after the first event: `after` and the numbering are unchanged by the new kind. -/
example : after 1 (events
    [.put 1 "q", .ev (.deliver .owner ⟨0, .ref 1 1⟩), .put 2 "[r]", .record LungSpec.Outcome.reminderKind "[r]", .ev (.deliver .owner ⟨0, .ref 2 3⟩), .put 3 "q2", .ev (.deliver .owner ⟨0, .ref 3 2⟩)] none)
    = [⟨2, 1, .notice "[r]"⟩, ⟨3, 2, .user "q2"⟩] := by decide

/-- **A priced usage is the spend function's value** (a theorem for every call): the event's `spentPico` is `Spend.callCost` of the call's usage under the prices, as a decimal, `null` where it refuses; and for a failed call only what the journal recorded. -/
theorem usageBody_priced (prices : Option Spend.Prices) (n : CallNumbers.Call) (h : n.ok = true) :
    usageBody prices n = .usage n.prompt n.cached n.completion ((Spend.callCost prices ⟨n.prompt, n.cached, n.completion, n.pico⟩).toOption.map toString) := by
  simp [usageBody, h]

/-- A call as the witnesses use it: 1,644 prompt tokens, none cached, 57 output tokens, the journal recorded no cost (spend control off). -/
def witnessCall : CallNumbers.Call :=
  ⟨true, 1644, 0, 57, none, 0, 0, 0, 0, 0, CallNumbers.Tools.none, 0, 0, none, none⟩

/-- **Witness, priced by hand**: `$2` in and `$10` out per million tokens. One dollar is `10^12` picodollars, so `$2` per million tokens is `2 * 10^12 / 10^6 = 2,000,000` picodollars per token in, and `$10` is `10,000,000` out
(`SpendRun.settingsOf.priceOf`: `Money.ofDecimal` over a million). The call costs `1644 * 2,000,000 + 57 * 10,000,000 = 3,288,000,000 + 570,000,000 = 3,858,000,000` picodollars (`$0.003858`); no token is cached. -/
example : usageBody (some ⟨2000000, 0, 10000000⟩) witnessCall = .usage 1644 0 57 (some "3858000000") := by decide +kernel

/-- The same call, priced as the settings read the operator's decimal text (`2` and `10` dollars per million), is the same integer: the prices of `chat-events` are the worker's. -/
example : (LungSpec.SpendRun.settingsOf.pricesOf (fun v => if v = "LUNG_PRICE_IN" then some "2" else if v = "LUNG_PRICE_OUT" then some "10" else none)).toOption
    = some (some ⟨2000000, 0, 10000000⟩) := by decide

/-- **Without prices the cost is `null`, never zero**: the usage event carries no `spentPico` (the journal recorded none either). -/
example : usageBody none witnessCall = .usage 1644 0 57 none := by decide

/-- **The journal's own cost wins** (the worker's rule: a reported cost is the cost): a call the journal recorded as `5` picodollars is `"5"`, with prices or without. -/
example : usageBody none { witnessCall with pico := some 5 } = .usage 1644 0 57 (some "5") := by decide

/-- An impossible usage (`cached > prompt`) is `null` under prices, not a subtraction that saturates. -/
example : usageBody (some ⟨1, 1, 1⟩) { witnessCall with cached := 2000 } = .usage 1644 2000 57 none := by decide

/-! ## The command's lines -/

/-- **The lines `chat-events` prints**: the events after the `n`th, each as its JSON line, with the route's prices (the operator's; `none` when not given). -/
def lines (prices : Option Spend.Prices) (n : Nat) (rs : List Entry) (reasoningTexts : List (String × String) := []) : List String :=
  (after n (events rs prices reasoningTexts)).map ChatEvent.toJson

/-- **The operator's prices, read as a worker reads them** (`SpendRun.settingsOf.pricesOf`: exact decimal dollars per million tokens, none when none of the three is given, a malformed one the refusal): the one reading, so chat cost equals a worker's cost. A price given
while another is not reads as `0` for the absent one, as the worker's reading does. -/
def pricesOf (get : String → Option String) : Except String (Option Spend.Prices) := LungSpec.SpendRun.settingsOf.pricesOf get

/-- The three variables the operator's route prices are read from. -/
def priceVars : List String := ["LUNG_PRICE_IN", "LUNG_PRICE_CACHED", "LUNG_PRICE_OUT"]

/-- **What `chat-events` does, as a function of typed data**: the operator's three price variables (as the environment gave them), the count seen and the journal's records; the lines to print, or the refusal of a malformed price (then nothing is printed). -/
def run (get : String → Option String) (n : Nat) (rs : List Entry) (reasoningTexts : List (String × String) := []) : Except String (List String) :=
  (pricesOf get).map fun prices => lines prices n rs reasoningTexts

/-- **A malformed price prints nothing**: the refusal is the spend reader's, and no line is produced. -/
theorem run_refuses (get : String → Option String) (n : Nat) (rs : List Entry) (e : String) (h : pricesOf get = .error e) :
    run get n rs = .error e := by
  simp [run, h, Except.map]

/-- **No price given is the unpriced reading**: with none of the three variables set, the lines are those of `none` prices. -/
theorem run_unpriced (get : String → Option String) (n : Nat) (rs : List Entry)
    (h1 : get "LUNG_PRICE_IN" = none) (h2 : get "LUNG_PRICE_CACHED" = none) (h3 : get "LUNG_PRICE_OUT" = none) :
    run get n rs = .ok (lines none n rs) := by
  simp [run, pricesOf, LungSpec.SpendRun.settingsOf.pricesOf, h1, h2, h3, Except.map]

/-- **What `chat-events` prints, as the command's output**: the lines on standard output and exit 0; a malformed price is one line on standard error, exit 1, and NOTHING on standard output (`run`). -/
def output (env : List (String × Option String)) (n : Nat) (rs : List Entry) (reasoningTexts : List (String × String) := []) : LungSpec.CliPlan.Output :=
  match run (fun k => (env.lookup k).bind id) n rs reasoningTexts with
  | .ok ls => { out := ls }
  | .error e => { err := [s!"chat-events: {e}"], exit := 1 }

/-- A malformed price prints nothing and exits 1. -/
theorem output_refused (env : List (String × Option String)) (n : Nat) (rs : List Entry) (e : String) (h : run (fun k => (env.lookup k).bind id) n rs = .error e) :
    (output env n rs).out = [] ∧ (output env n rs).exit = 1 := by
  simp [output, h]

/-- A readable price gives exit 0, nothing on standard error and the lines. -/
theorem output_ok (env : List (String × Option String)) (n : Nat) (rs : List Entry) (ls : List String) (h : run (fun k => (env.lookup k).bind id) n rs = .ok ls) :
    (output env n rs).exit = 0 ∧ (output env n rs).err = [] ∧ (output env n rs).out = ls := by
  simp [output, h]

/-- Non-vacuity: no price variable set and no records is the empty, successful output. -/
example : output [] 0 [] = {} := by decide

end LungSpec.ChatTrace
