import VbmLlm.OpenAI.Request
import LeanJson.Compat
import LungSpec.Stored
import LungSpec.Media
import LungSpec.RepeatObservation
/-! # The chat-completions request of a call: lung's context in, the pinned library's request out (lane R3)

The **wire contract** of the request (which members, in which order, how an absent one is left out, how a message and a tool declaration are shaped, the bytes) is the pinned library `vbm-llm` (decision 0015):
`OpenAI.Request.encodeBytes`, the request as one buffer, equal to the reference printer of `vbm-json` (`encodeBytes_eq`) and read back to the same typed request (`decode_encode`). This module is lung's
side of it, as functions with theorems: what lung puts INTO that request. It replaces `LungSpec.ChatRequest.body` (a `Lean.Json` object built member by member and `compress`ed).

* **A message of the context is a message of the request, in order** (`messages_length`, `message_system`, `message_assistant`, `message_user`, `message_tool`, `message_asst_calls`): `system` is a system
  message, `assistant` an assistant message with text and no calls, any other role a user message; a native assistant turn keeps its calls in order with their arguments verbatim and sends no text when it has
  none (`content: null`, the library's shape since f7b07ba); a tool result is a tool message under its call's id. The messages are typed all the way (`LungSpec.Stored.Msg`): no provider JSON text is built
  and read back.
* **Lung limits nothing it was not told to** (`request_maxTokens`): `max_tokens` is in the request exactly when one was asked for.
* **Streaming is the default and says what it wants** (`request_stream`, `request_usage`): a streamed call asks for the usage, a non-streaming one carries neither member.
* **Tools are declared only when given, and a final or compaction call forbids using them** (`request_toolChoice`): `tool_choice` is `none` exactly when a tool is declared and they are switched off.
* **The cache marker is the library's, and lung only says where** (`bodyBytes_none`, over `encodeWith_none`): the body carries the optional index of the one message to mark, which
  `LungSpec.CacheMark` decides over the history; with no index (the setting off, the default) the bytes are the ones of a call that never carried a marker.

What is **not** proved: that the provider honours the members; that the printed bytes are valid UTF-8 (the library's printer writes the bytes of strings; `body` reads them back and is the empty text if
they were not, which no provider would take for a request); that `parse` is the pinned parser (`LeanJson.parseFast`, in `Lung.Native.parseData`).
`impl/Lung/ChatRequestCheck.lean` pins the whole against the `Lean.Json` code it replaced and lists the deliberate differences: the members come out in the library's order (model, messages, tools, tool_choice,
stream, stream_options, max_tokens) and a message's in `role, content` order (the old object was sorted by key: the same JSON, other bytes, one cache miss on the first call after the change); a tool entry that is
no function declaration is left out (lung's own tools are all declarations: `Lung.ChatRequestCheck`); an assistant turn with no calls writes no `tool_calls: []`; an empty tool list writes no `tools`. -/
namespace LungSpec.WireRequest
open VbmLlm.OpenAI LeanJson LungSpec

/-- A message of the context as a message of the request: text under `system` is a system message, under `assistant` an assistant message with text and no calls, under any other role a user message; a native
assistant turn is an assistant message with its calls (its text absent when empty: the provider is sent `content: null`, which the library writes), and a tool result a tool message under its call's id. -/
def message : Stored.Msg → RequestMessage
  | .text "system" t => .system t
  | .text "assistant" t => .assistant (some t) []
  | .text _ t => .user t
  | .synthUser t => .user t
  | .asst c calls => .assistant (if c.isEmpty then none else some c) (calls.toList.map fun k => ⟨k.id, k.name, k.args⟩)
  | .tool i c => .tool i c

theorem message_system (t : String) : message (.text "system" t) = .system t := rfl

theorem message_assistant (t : String) : message (.text "assistant" t) = .assistant (some t) [] := rfl

theorem message_user (t : String) : message (.text "user" t) = .user t := rfl

theorem message_tool (i c : String) : message (.tool i c) = .tool i c := rfl

/-- **An assistant turn keeps its calls, in order, with the arguments as the model wrote them.** -/
theorem message_asst_calls (c : String) (calls : Array Stored.Call) :
    message (.asst c calls) = .assistant (if c.isEmpty then none else some c) (calls.toList.map fun k => ⟨k.id, k.name, k.args⟩) := rfl

/-- One entry of the tools array as a declaration of the library: a function with its name, description and parameters; any other entry is none. -/
def toolOf (parse : String → Option Value) (j : LeanJson.Compat.Json) : Option Tool :=
  (parse j.compress).bind fun v => (decodeTool v).toOption

/-- The declarations of the tools lung offers: the entries that are declarations, in order (a value that is not an array declares none). Written ONCE for a run (`Lung.Interp.Env.toolDecls`), not per call. -/
def toolList (parse : String → Option Value) : Option LeanJson.Compat.Json → List Tool
  | some (.arr xs) => xs.toList.filterMap (toolOf parse)
  | _ => []

theorem toolList_none (parse : String → Option Value) : toolList parse none = [] := rfl

theorem toolList_length (parse : String → Option Value) (xs : Array LeanJson.Compat.Json) : (toolList parse (some (.arr xs))).length ≤ xs.size := by
  simp only [toolList]
  exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)

/-- Parse optional comma-separated `LUNG_MODALITIES` (e.g. `"text"` or `"text,audio"`).
    Absent or empty yields `none` so normal cloud requests omit `"modalities"` byte-identically. -/
private def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

private def trimChars (cs : List Char) : List Char :=
  ((cs.dropWhile isWs).reverse.dropWhile isWs).reverse

private def splitCommas : List Char → List Char → List (List Char)
  | [], acc => [acc.reverse]
  | c :: cs, acc =>
    if c == ',' then acc.reverse :: splitCommas cs []
    else splitCommas cs (c :: acc)

def parseModalities : Option String → Option (List String)
  | none => none
  | some raw =>
    let xs := (splitCommas raw.toList []).filterMap fun cs =>
      match trimChars cs with
      | [] => none
      | t => some (String.ofList t)
    if xs.isEmpty then none else some xs

theorem parseModalities_none : parseModalities none = none := rfl

theorem parseModalities_empty : parseModalities (some "") = none := by decide

example : parseModalities (some "text") = some ["text"] := by decide
example : parseModalities (some " text , audio ") = some ["text", "audio"] := by decide

/-- Whether a `Stored.Msg` represents a genuine user turn (`.text "user" _`), as opposed to a
synthetic user-role message (`.synthUser _`: failure report, elision placeholder, orphan tool result,
or closing tail). -/
def isGenuineUserMsg : Stored.Msg → Bool
  | .text "user" _ => true
  | _ => false

/-- Index of the last genuine user turn in `msgs` (`none` if none exists). -/
def lastGenuineUserIdx (msgs : List Stored.Msg) : Option Nat :=
  let rec go (i : Nat) (acc : Option Nat) : List Stored.Msg → Option Nat
    | [] => acc
    | m :: rest => go (i + 1) (if isGenuineUserMsg m then some i else acc) rest
  go 0 none msgs

/-- Label a single line as historical when it parses as a `Media.ImageRef` under
`Media.extractImageRefs`, preserving the marker identity and leaving any other line unchanged. -/
def labelHistoricalLine (line : String) : String :=
  match Media.extractImageRefs line with
  | [_] => s!"{line} (historical, pixels not included)"
  | _ => line

/-- Label valid `Media.ImageRef` marker lines in `text` as historical (`pixels not included`),
leaving ordinary text and non-marker lines byte-for-byte unchanged. -/
def labelHistoricalImageRefs (text : String) : String :=
  if (Media.extractImageRefs text).isEmpty then text
  else "\n".intercalate ((text.splitOn "\n").map labelHistoricalLine)

/-- Label image references in historical genuine user turns and historical tool results; leave
system, assistant, and synthetic user messages (`.synthUser`) untouched. -/
def labelHistoricalMsg : Stored.Msg → Stored.Msg
  | .text "user" t => .text "user" (labelHistoricalImageRefs t)
  | .tool id t => .tool id (labelHistoricalImageRefs t)
  | other => other

/-- Relabel image references in messages strictly before `cutoff?` (the last genuine user turn). -/
def labelHistoricalMessages (cutoff? : Option Nat) (msgs : List Stored.Msg) : List Stored.Msg :=
  match cutoff? with
  | none => msgs
  | some cutoff => (msgs.take cutoff).map labelHistoricalMsg ++ msgs.drop cutoff

/-- Only the historical prefix is transformed, including when a tool or
synthetic failure follows the current user message. -/
theorem labelHistoricalMessages_append (past current : List Stored.Msg) :
    labelHistoricalMessages (some past.length) (past ++ current) =
      past.map labelHistoricalMsg ++ current := by
  simp [labelHistoricalMessages]

theorem labelHistoricalImageRefs_no_refs (text : String)
    (h : Media.extractImageRefs text = []) :
    labelHistoricalImageRefs text = text := by
  simp [labelHistoricalImageRefs, h]

theorem labelHistoricalMessages_none (msgs : List Stored.Msg) :
    labelHistoricalMessages none msgs = msgs := rfl

@[simp] theorem labelHistoricalMessages_length (cutoff? : Option Nat) (msgs : List Stored.Msg) :
    (labelHistoricalMessages cutoff? msgs).length = msgs.length := by
  cases cutoff? with
  | none => rfl
  | some cutoff =>
    simpa only [labelHistoricalMessages, List.length_append, List.length_map] using
      congrArg List.length (List.take_append_drop cutoff msgs)

theorem labelHistoricalMsg_synthUser (t : String) :
    labelHistoricalMsg (.synthUser t) = .synthUser t := rfl

/-- **The request of a call.** The model, each block as a message in order, `max_tokens` when one was asked for, streaming (with the usage) when asked, the tools, `tool_choice: none` when tools are switched off, and optional `modalities` when opted in (`LUNG_MODALITIES`). -/
def request (model : String) (maxTokens : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (toolsOff stream : Bool) (reasoning : Option String := none) (modalities : Option (List String) := none) (resolveMedia : Media.ImageRef → Option String := fun _ => none) : Request :=
  let cutoff? := lastGenuineUserIdx msgs.toList
  let labeled := labelHistoricalMessages cutoff? msgs.toList
  let expanded := Media.expandLatestTurnWith resolveMedia cutoff? (labeled.map message)
  { model, messages := RepeatObservation.project {} expanded, tools := ts,
    toolChoice := if toolsOff && !ts.isEmpty then some .never else none,
    stream := if stream then some true else none,
    includeUsage := if stream then some true else none,
    maxTokens, reasoningEffort := reasoning, modalities }

theorem request_modalities (model : String) (mt : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (o s : Bool) (r : Option String) (mod : Option (List String)) :
    (request model mt msgs ts o s r mod).modalities = mod := rfl

theorem messages_length (model : String) (mt : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (o s : Bool) :
    (request model mt msgs ts o s).messages.length = msgs.size := by
  simp [request, Media.expandLatestTurnWith_none_resolver]

/-- Non-vacuity witness: synthetic user messages (`.synthUser`, e.g., `[oversized]` or elision
placeholders) never advance `lastGenuineUserIdx`, while a genuine `.text "user"` turn does. -/
example :
    lastGenuineUserIdx
      [ .text "system" "sys"
      , .text "user" "turn 1"
      , .asst "" #[⟨"c1", "python", "{}"⟩]
      , .tool "c1" "ok"
      , .synthUser "[oversized]"
      , .synthUser "[earlier input elided to save context; handle 1: recall(1) reads it back]" ] = some 1 ∧
    lastGenuineUserIdx
      [ .text "system" "sys"
      , .text "user" "turn 1"
      , .synthUser "[oversized]"
      , .text "user" "turn 2" ] = some 3 := ⟨rfl, rfl⟩

/-- Non-vacuity witness: historical genuine user and tool image references are labeled
`(historical, pixels not included)` while preserving marker identity, surrounding text, ordinary
text without markers, synthetic user messages (`.synthUser`), and current-turn references. -/
private def sampleHistRef : Media.ImageRef :=
  { name := "old.jpg", mime := .jpeg, sha256 := "abc123", detail := some "auto" }

private def sampleCurRef : Media.ImageRef :=
  { name := "new.png", mime := .png, sha256 := "def456", detail := some "auto" }

#guard decide (
    labelHistoricalImageRefs "plain text\nno image here" = "plain text\nno image here" ∧
    labelHistoricalImageRefs ("before\n" ++ Media.marker sampleHistRef ++ "\nafter") =
      ("before\n" ++ Media.marker sampleHistRef ++ " (historical, pixels not included)\nafter") ∧
    labelHistoricalMessages (lastGenuineUserIdx
      [ .text "system" "sys"
      , .text "user" (Media.marker sampleHistRef ++ "\nturn 1")
      , .asst "" #[⟨"c1", "python", "{}"⟩]
      , .tool "c1" (Media.marker sampleHistRef)
      , .synthUser (Media.marker sampleHistRef)
      , .text "user" (Media.marker sampleCurRef ++ "\nturn 2") ])
      [ .text "system" "sys"
      , .text "user" (Media.marker sampleHistRef ++ "\nturn 1")
      , .asst "" #[⟨"c1", "python", "{}"⟩]
      , .tool "c1" (Media.marker sampleHistRef)
      , .synthUser (Media.marker sampleHistRef)
      , .text "user" (Media.marker sampleCurRef ++ "\nturn 2") ] =
      [ .text "system" "sys"
      , .text "user" (Media.marker sampleHistRef ++ " (historical, pixels not included)\nturn 1")
      , .asst "" #[⟨"c1", "python", "{}"⟩]
      , .tool "c1" (Media.marker sampleHistRef ++ " (historical, pixels not included)")
      , .synthUser (Media.marker sampleHistRef)
      , .text "user" (Media.marker sampleCurRef ++ "\nturn 2") ])

theorem request_model (model : String) (mt : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (o s : Bool) :
    (request model mt msgs ts o s).model = model := rfl

/-- **Lung limits nothing it was not told to.** -/
theorem request_maxTokens (model : String) (mt : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (o s : Bool) :
    (request model mt msgs ts o s).maxTokens = mt := rfl

/-- **Lung sets no reasoning level it was not told to**: `reasoning` is in the request exactly when one was asked for (`LUNG_REASONING`); otherwise the model's own default stands. -/
theorem request_reasoning (model : String) (mt : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (o s : Bool) (r : Option String) :
    (request model mt msgs ts o s r).reasoningEffort = r := rfl

theorem request_stream (model : String) (mt : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (o s : Bool) :
    (request model mt msgs ts o s).stream = some true ↔ s = true := by
  cases s <;> simp [request]

theorem request_usage (model : String) (mt : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (o s : Bool) :
    (request model mt msgs ts o s).includeUsage = some true ↔ s = true := by
  cases s <;> simp [request]

theorem request_toolChoice (model : String) (mt : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (o s : Bool) :
    (request model mt msgs ts o s).toolChoice = some .never ↔ (o = true ∧ ts.isEmpty = false) := by
  cases o <;> cases h : ts.isEmpty <;> simp [request, h]

theorem request_tools (model : String) (mt : Option Nat) (msgs : Array Stored.Msg) (ts : List Tool) (o s : Bool) :
    (request model mt msgs ts o s).tools = ts := rfl

/-- **The body of a call, as bytes**: the library's one-buffer encoding of the request, with the cache marker request `cacheAt` (the index of the one message to mark, `none` for no marker:
`LungSpec.CacheMark` decides it, and with it `none` these are the bytes of a call that never carried one). -/
def bodyBytes (model : String) (maxTokens : Option Nat) (msgs : Array Stored.Msg) (tools : List Tool := []) (toolsOff : Bool := false) (stream : Bool := true) (reasoning : Option String := none)
    (cacheAt : Option Nat := none) (modalities : Option (List String) := none) (resolveMedia : Media.ImageRef → Option String := fun _ => none) : ByteArray :=
  (request model maxTokens msgs tools toolsOff stream reasoning modalities resolveMedia).encodeBytesWith cacheAt

/-- The body as the text the substrate posts (the printer writes UTF-8: a body that is not is the empty text, which a provider refuses). -/
def body (model : String) (maxTokens : Option Nat) (msgs : Array Stored.Msg) (tools : List Tool := []) (toolsOff : Bool := false) (stream : Bool := true) (reasoning : Option String := none)
    (cacheAt : Option Nat := none) (modalities : Option (List String) := none) (resolveMedia : Media.ImageRef → Option String := fun _ => none) : String :=
  (String.fromUTF8? (bodyBytes model maxTokens msgs tools toolsOff stream reasoning cacheAt modalities resolveMedia)).getD ""

/-- A list of messages written with no marker request is the library's plain encoding of each, in order (the library's own `encodeMessagesFrom` at `none`). -/
theorem encodeMessagesFrom_none : ∀ (ms : List RequestMessage), encodeMessagesFrom none ms = ms.map encodeMessage
  | [] => rfl
  | m :: ms => by
    show encodeMessage m :: encodeMessagesFrom none ms = encodeMessage m :: List.map encodeMessage ms
    rw [encodeMessagesFrom_none ms]

/-- **With no marker request the encoding is the library's plain one**: the cache marker is the encoder's one extra argument, and an absent index changes nothing. -/
theorem encodeWith_none (r : Request) : r.encodeWith none = r.encode := by
  unfold Request.encodeWith Request.encode
  rw [encodeMessagesFrom_none]

/-- **With no marker request the body is the one a call that never carried a marker sends**: no index, so the library's plain encoding (`encodeWith_none`). -/
theorem bodyBytes_none (model : String) (maxTokens : Option Nat) (msgs : Array Stored.Msg) (tools : List Tool) (toolsOff stream : Bool) (reasoning : Option String) :
    bodyBytes model maxTokens msgs tools toolsOff stream reasoning none = (request model maxTokens msgs tools toolsOff stream reasoning).encodeBytes := by
  unfold bodyBytes
  exact congrArg LeanJson.printBytes (encodeWith_none _)

end LungSpec.WireRequest
