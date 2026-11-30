import Lung.ModelCall
/-! # The model call's decisions, pinned against the code they replaced (decision 0007: the deciding code moved into the spec)

`LungSpec.Stored` decides what the context stores for a tool turn and which messages the blocks become; `LungSpec.Reply` decides the request's shape, which
calls of a reply count and carry arguments that may run, and what a cut-off reply becomes. The theorems say the decisions are consistent with the
machine. They do not say the bytes are those the handler always produced (journals on disk and the provider's prompt cache depend on them). This suite
keeps a verbatim copy of the old code (`old*` below: test code, not part of what `lung-agent` executes) and compares it with the live one:

* the stored envelopes, over every kind of text a block may hold (good and bad envelopes, wrong guard prefixes, empty call lists, special characters);
* `render`, over EVERY sequence of up to three blocks (and every sequence of four over a smaller alphabet) drawn from every kind of block: plain text,
  assistant turns with one, two and repeated calls, results for known, unknown, repeated ids, failures, elisions, malformed envelopes;
* the request's closing message and whether tools are off, over every request shape;
* the calls of a reply (`storeCalls`), over tool lists, argument texts (valid, not JSON, not fitting) and a store that sometimes refuses;
* the events of a cut-off reply. -/
namespace Lung.ReplyCheck
open Lean LungSpec LungSpec.System

/-! ## The old code, verbatim (the envelope codec and `render` of `Lung.Native`, with `blockText` and `collect`) -/

def oldCallToJson (c : Lung.Native.Call) : Json := Json.mkObj [("id", c.id), ("name", c.name), ("args", c.args)]

def oldCallOfJson (j : Json) : Option Lung.Native.Call := do
  pure ⟨← (← (j.getObjVal? "id").toOption).getStr?.toOption, ← (← (j.getObjVal? "name").toOption).getStr?.toOption,
        ← (← (j.getObjVal? "args").toOption).getStr?.toOption⟩

def oldEncodeAssistant (content : String) (calls : Array Lung.Native.Call) : String :=
  (Json.mkObj [("lung", "asst"), ("content", content), ("calls", Json.arr (calls.map oldCallToJson))]).compress

def oldEncodeToolResult (id content : String) : String :=
  (Json.mkObj [("lung", "tool"), ("id", id), ("content", content)]).compress

def oldDecodeAssistant (text : String) : Option (String × Array Lung.Native.Call) := do
  guard (text.startsWith "{\"lung\":\"asst\"" || text.startsWith "{\"calls\"" || text.startsWith "{\"content\"")
  let j ← (Json.parse text).toOption
  guard ((← (j.getObjVal? "lung").toOption.bind (·.getStr?.toOption)) == "asst")
  let content := ((j.getObjVal? "content").toOption.bind (·.getStr?.toOption)).getD ""
  let calls ← ((j.getObjVal? "calls").toOption.bind (·.getArr?.toOption))
  pure (content, calls.filterMap oldCallOfJson)

def oldDecodeToolResult (text : String) : Option (String × String) := do
  guard (text.startsWith "{")
  let j ← (Json.parse text).toOption
  guard ((← (j.getObjVal? "lung").toOption.bind (·.getStr?.toOption)) == "tool")
  pure (← (j.getObjVal? "id").toOption.bind (·.getStr?.toOption), ← (j.getObjVal? "content").toOption.bind (·.getStr?.toOption))

private def oldBlockText (st : Array String) : Block → (String × Bool × String)
  | .user _ (.ref h _) => ("user", false, st[h]!)
  | .user _ (.failure k) => ("user", false, s!"[{repr k}]")
  | .assistant (.ref h _) => ("assistant", false, st[h]!)
  | .assistant (.failure k) => ("assistant", false, s!"[{repr k}]")
  | .elided true h => ("user", true, s!"[earlier input elided to save context; handle {h}: recall({h}) reads it back]")
  | .elided false h => ("assistant", true, s!"[earlier reply elided to save context; handle {h}: recall({h}) reads it back]")

/-- The provider message for an assistant turn with calls, as `Lung.Native.asstMessage` built it before the library wrote the request (the oracle). -/
def asstMessage (content : String) (calls : Array Lung.Native.Call) : Json :=
  Json.mkObj [("role", "assistant"), ("content", if content.isEmpty then Json.null else Json.str content),
    ("tool_calls", Json.arr (calls.map fun c => Json.mkObj [("id", c.id), ("type", "function"),
      ("function", Json.mkObj [("name", c.name), ("arguments", c.args)])]))]

def toolMessage (id content : String) : Json :=
  Json.mkObj [("role", "tool"), ("tool_call_id", id), ("content", content)]

/-- A message of the request as a `(role, text)` pair, as `Lung.Native.msgPair` made it (the oracle's shape: a role of `@json` carries a whole message object). -/
def msgPair : LungSpec.Stored.Msg → String × String
  | .text role s => (role, s)
  | .asst content calls => ("@json", (asstMessage content calls).compress)
  | .tool id content => ("@json", (toolMessage id content).compress)

partial def oldRender (st : Array String) (bs : List Block) : Array (String × String) :=
  go bs #[]
where
  go : List Block → Array (String × String) → Array (String × String)
    | [], acc => acc
    | b :: rest, acc =>
      let (role, _, text) := oldBlockText st b
      if role == "assistant" then
        match oldDecodeAssistant text with
        | some (content, calls) =>
          let (results, others) := collect calls rest
          let msgs := #[("@json", (asstMessage content calls).compress)] ++
            (calls.map fun c => ("@json", (toolMessage c.id (results.getD c.id "[no result]")).compress))
          go others (acc ++ msgs)
        | none => go rest (acc.push ("assistant", text))
      else
        match oldDecodeToolResult text with
        | some (_, content) => go rest (acc.push ("user", "[tool result] " ++ content))
        | none => go rest (acc.push ("user", text))
  collect (calls : Array Lung.Native.Call) (rest : List Block) : (Std.HashMap String String) × List Block :=
    let rec loop : List Block → Std.HashMap String String → List Block → (Std.HashMap String String) × List Block
      | [], m, keep => (m, keep.reverse)
      | b :: more, m, keep =>
        let (role, _, text) := oldBlockText st b
        if role == "assistant" then (m, keep.reverse ++ (b :: more))
        else match oldDecodeToolResult text with
          | some (id, content) => if calls.any (·.id == id) then loop more (m.insert id content) keep else loop more m (b :: keep)
          | none => loop more m (b :: keep)
    loop rest {} []

/-- The request's closing message as `callModel` built it, verbatim (the prompts are passed in as text). -/
def oldTail (req : LlmReq) (summaryP handoffP idx : String) : Option String :=
  let msgs2 : Array (String × String) := #[]
  let msgs1 := if req.final && !req.handoff then msgs2.push ("user", "This is your last call. Answer now in plain text from what you have; do not use a tool call.") else msgs2
  let msgs := if req.handoff then msgs2.push ("user", (if req.summary then summaryP else handoffP) ++ idx) else msgs1
  msgs.back?.map (·.2)

/-- The calls of a reply as `callModel` made them, verbatim, with the store as a function (`put`). -/
def oldCalls (put : String → IO Payload) (tools : Array Lung.Ports.ToolPort) (base : Nat) (native : Array Lung.Native.Call) : IO (List ToolCall) := do
  let mut cs : List ToolCall := []
  for i in [0:native.size] do
    let c := native[i]!
    let idx? := tools.findIdx? (·.name == c.name)
    let args ← match idx?, (LeanJson.Compat.Json.parse c.args).toOption with
      | some idx, some j =>
        if tools[idx]!.valid j then (match ← put c.args with | .ref h _ => pure h | .failure _ => pure 0) else pure 0
      | _, _ => pure 0
    cs := cs ++ [⟨base + i, match idx? with | some idx => idx + 1 | none => 0, args⟩]
  pure cs

/-! ## The comparisons -/

def textsOf : List String :=
  let a : Lung.Native.Call := ⟨"ca", "python", "{\"code\":\"1+1\"}"⟩
  let b : Lung.Native.Call := ⟨"cb", "recall", "{\"handle\":3}"⟩
  let a2 : Lung.Native.Call := ⟨"ca", "python", "q\"uote \\ é"⟩
  [ "plain user text",
    oldEncodeAssistant "thinking" #[a, b], oldEncodeAssistant "" #[a], oldEncodeAssistant "dup\n\"q\"" #[a, a2],
    "hello, plain assistant",
    oldEncodeToolResult "ca" "res-a", oldEncodeToolResult "cb" "res-b", oldEncodeToolResult "zz" "res-z", oldEncodeToolResult "ca" "res-a2 é\n",
    "{broken", "{\"lung\":\"asst\",\"content\":\"x\"}", "{\"content\":\"c\",\"lung\":\"asst\",\"calls\":[]}",
    "{\"lung\":\"asst\",\"calls\":[{\"id\":1}]}", "{\"lung\":\"tool\"}", "{\"lung\":\"other\",\"calls\":[]}", "  {\"lung\":\"tool\",\"id\":\"ca\",\"content\":\"x\"}", "", "{}" ]

def storeArr : Array String := textsOf.toArray

def blocks (alpha : List Nat) : List Block :=
  let u (h : Nat) : Block := .user 1 (.ref h 1)
  let a (h : Nat) : Block := .assistant (.ref h 1)
  (alpha.map fun i =>
    match i with
    | 0 => u 0 | 1 => a 1 | 2 => a 2 | 3 => a 3 | 4 => a 4 | 5 => u 5 | 6 => u 6 | 7 => u 7 | 8 => u 8 | 9 => u 9 | 10 => a 10
    | 11 => a 11 | 12 => a 12 | 13 => u 13 | 14 => u 14 | 15 => u 15 | 16 => u 16 | 17 => u 17
    | 18 => .user 1 (.failure .oversized) | 19 => .assistant (.failure .provider) | 20 => .elided true 3 | _ => .elided false 3)

def sequences (alpha : List Block) : Nat → List (List Block)
  | 0 => [[]]
  | n + 1 => [] :: ((sequences alpha n).flatMap fun s => alpha.map (· :: s))

def pairs : Array (String × String) → String := fun a => toString a.toList

def selfTest : IO UInt32 := do
  let mut bad : Nat := 0
  -- the envelopes
  let calls : List (Array Lung.Native.Call) := [#[], #[⟨"i", "n", "{}"⟩], #[⟨"i", "n", "a\"b"⟩, ⟨"j\n", "é", ""⟩]]
  for t in textsOf do
    let key : String × Array Lung.Native.Call → String × List (String × String × String) := fun (c, cs) => (c, cs.toList.map fun x => (x.id, x.name, x.args))
    if (Lung.Native.decodeAssistant t).map key != (oldDecodeAssistant t).map key then
      bad := bad + 1; IO.eprintln s!"[reply check] decodeAssistant differs on {repr t}"
    if Lung.Native.decodeToolResult t != oldDecodeToolResult t then bad := bad + 1; IO.eprintln s!"[reply check] decodeToolResult differs on {repr t}"
    for u in textsOf do
      if Lung.Native.encodeToolResult t u != oldEncodeToolResult t u then bad := bad + 1; IO.eprintln s!"[reply check] encodeToolResult differs on {repr t} {repr u}"
      for cs in calls do
        if Lung.Native.encodeAssistant t cs != oldEncodeAssistant t cs then bad := bad + 1; IO.eprintln s!"[reply check] encodeAssistant differs on {repr t}"
        if LungSpec.Reply.storedText t cs != (if cs.isEmpty then t else oldEncodeAssistant t cs) then bad := bad + 1; IO.eprintln s!"[reply check] storedText differs"
  -- render
  let full := blocks (List.range 22)
  let small := blocks [0, 1, 2, 3, 5, 6, 7, 8, 10, 12, 18, 21]
  let mut n : Nat := 0
  let mut paired : Nat := 0
  for s in sequences full 3 ++ (sequences small 4).filter (·.length == 4) do
    n := n + 1
    let a := oldRender storeArr s
    let b := (Lung.Native.render storeArr s).map msgPair
    if a != b then
      bad := bad + 1
      if bad ≤ 3 then IO.eprintln s!"[reply check] render DIFFERS on {s.length} blocks:\n  old: {pairs a}\n  new: {pairs b}"
    if a.any (·.1 == "@json") then paired := paired + 1
  -- the gate must be able to fail: the enumeration really reaches paired turns
  let degenerate := paired < 100 || n < 1000
  if degenerate then IO.eprintln s!"[reply check] FAILED: the enumeration is degenerate ({paired} with a tool turn of {n})"
  -- the request's closing message, tools off, over every request shape
  let ctx : List Block := [.user 1 (.ref 0 3), .assistant (.ref 1 4), .elided true 7]
  let mut shapes := 0
  for final in [false, true] do
    for handoff in [false, true] do
      for summary in [false, true] do
        let req : LlmReq := { context := ctx, final, delayMs := 0, epoch := 0, handoff, summary }
        shapes := shapes + 1
        let ix := LungSpec.ModelPlan.handleIndex ctx
        if LungSpec.Reply.requestTail req "SUM" "HAND" ix != oldTail req "SUM" "HAND" ix then bad := bad + 1; IO.eprintln s!"[reply check] tail differs on {repr req}"
        if LungSpec.Reply.toolsOff req != (final || handoff) then bad := bad + 1; IO.eprintln s!"[reply check] toolsOff differs on {repr req}"
        for f in [none, some "stop", some "length", some "tool_calls"] do
          if LungSpec.Reply.cutOff req f != (f == some "length" && !req.handoff && !req.final) then bad := bad + 1; IO.eprintln s!"[reply check] cutOff differs on {repr req}"
        for c in ["", "short", "a note that is rather longer than the bound of a tiny window: é日本 ok"] do
          for w in [0, 8, 64, 1000] do
            if LungSpec.Reply.replyText req w c != (if handoff then (c.take (3 * (w / 8) - 3)).toString else c) then bad := bad + 1; IO.eprintln s!"[reply check] replyText differs"
  -- the calls of a reply, over tool lists, argument texts and a store that sometimes refuses
  let mk (name : String) (valid : LeanJson.Compat.Json → Bool) : Lung.Ports.ToolPort := { name, schema := LeanJson.Compat.Json.null, valid, run := fun _ => pure (false, "") }
  let needsCode := fun (j : LeanJson.Compat.Json) => ((j.getObjVal? "code").toOption.bind (·.getStr?.toOption)).isSome
  let toolLists : List (Array Lung.Ports.ToolPort) := [#[], #[mk "python" needsCode], #[mk "python" needsCode, mk "recall" (fun _ => true)],
    #[mk "a" (fun _ => false), mk "a" (fun _ => true), mk "b" needsCode]]
  let argTexts := ["{\"code\":\"1\"}", "{}", "not json", "", "{\"code\":1}", "[1]", "{\"handle\":2}"]
  let nameTexts := ["python", "recall", "a", "b", "nope", ""]
  let mut ncalls := 0
  for tools in toolLists do
    for refuse in [false, true] do
      for base in [0, 7] do
        let mut native : Array Lung.Native.Call := #[]
        for nm in nameTexts do
          for ar in argTexts do
            native := native.push ⟨s!"id{native.size}", nm, ar⟩
        for k in [0, 1, 3, native.size] do
          let nat := native.extract 0 k
          let sim : IO.Ref Nat → String → IO Payload := fun r t => do
            let h ← r.modifyGet fun x => (x + 1, x + 1)
            pure (if refuse && h % 2 == 0 then .failure .config else .ref h t.length)
          let r1 ← IO.mkRef 0; let r2 ← IO.mkRef 0
          let a ← oldCalls (sim r1) tools base nat
          let b ← Lung.Interp.storeCalls (sim r2) tools base nat
          ncalls := ncalls + 1
          if a != b then bad := bad + 1; IO.eprintln s!"[reply check] calls differ ({tools.size} tools, {k} calls)"
  -- the events of a cut-off reply
  let reply : SEvent := .llmReply (.ref 5 2) 9 [] true
  for note in [some (Payload.ref 3 20), some (.failure .oversized), none] do
    let old := match note with | some (.ref h n) => [SEvent.deliver .owner ⟨1, .ref h n⟩, reply] | _ => [reply]
    if (LungSpec.Reply.replyEvents reply true note).map (fun e => (SEvent.toJson e).compress) != old.map (fun e => (SEvent.toJson e).compress) then
      bad := bad + 1; IO.eprintln "[reply check] cut-off events differ"
    if (LungSpec.Reply.replyEvents reply false note).length != 1 then bad := bad + 1; IO.eprintln "[reply check] an uncut reply grew a steer"
  let ok := bad == 0 && !degenerate
  IO.eprintln s!"[reply check] {n} contexts rendered ({paired} with a tool turn), {shapes} request shapes, {ncalls} call batches, {textsOf.length} texts: {if ok then "identical to the code they replaced" else "FAILED"}"
  return if ok then 0 else 1

end Lung.ReplyCheck
