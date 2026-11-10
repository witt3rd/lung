import Lung.Native
import LungSpec.CallNumbers
/-! # The model's reply as the glue read it before the pinned library (`LungSpec.WireReply`, decision 0015, lane R3)

`Lung.Native.normalize` folded a stream into a `Lean.Json`, `parseReply` read it, `servedModel` and `finishReason` and `Llm.parseCache` read the same value again. The reading is now the pinned
library's (`VbmLlm.OpenAI.decode` and `foldEvents`) under the policy of `LungSpec.WireReply`. The theorems say what the policy does to a typed reply; they do not say the pair answers what the
`Lean.Json` code answered. This suite writes that code out (`old*`: the oracle, verbatim, test code that `lung-agent` does not execute) and compares it with `Lung.Native.decodeReply` over streams and
plain replies of every shape lung meets (text in pieces, calls in pieces and interleaved, empty and blank arguments, every finish reason, usage with and without a cache count, CRLF line ends,
comments, the sentinel present or not) and over the library's refusals. The reply carries no cost of its own (the weights are the run's, `Lung.Native.weigh`): the cost compared is the one the
machine charges for the report (`newCost`: `CallNumbers.acceptedWeight`, the units of the call's own record), which at the defaults is the old arithmetic's (`Policy.weightedCost_default`) or
the one unit a report of no tokens is charged, and is checked again at a run's own weights. The **deliberate differences** are listed apart, each with the answer it now gives: a stream with no sentinel and no finish
reason is refused (it was taken), a data frame that is not JSON is refused (it was skipped), an `error` chunk is refused with its message (the old text was the missing `choices`), a call's name is
the first fragment's (it was concatenated), a tool call without an id or a name is refused (it was dropped), the strict parser refuses what `Lean.Json` accepted. -/
namespace Lung.WireReplyCheck
open Lean LungSpec
open LungSpec.Stored (Call)

/-! ## The old code, verbatim -/

structure OldReply where
  content : String
  calls   : Array Lung.Native.Call
  cost    : Nat
  json    : Json

/-- What the old weights charge, written out as they stood: uncached prompt tokens 1, cached 1/10 rounded up, completion 4 (`Policy.weightedCost` at its defaults: `weightedCost_default`). -/
def oldCost (prompt cached completion : Nat) : Nat := (prompt - min cached prompt) + (min cached prompt + 9) / 10 + 4 * completion

/-- Read a parsed chat-completions reply that may carry tool calls. An answer with neither text nor calls is a failed call. -/
def oldParseReply (j : Json) : Except String OldReply := do
  let m ← (← (← j.getObjVal? "choices").getArrVal? 0).getObjVal? "message"
  let str (o : Json) (k : String) : Option String := (o.getObjVal? k).toOption.bind (·.getStr?.toOption)
  let content := (str m "content").getD ""
  let calls : Array Call := match (m.getObjVal? "tool_calls").toOption.bind (·.getArr?.toOption) with
    | none => #[]
    | some a => a.filterMap fun c => do
      let id ← str c "id"
      let f ← (c.getObjVal? "function").toOption
      let name ← str f "name"
      -- a tool with no parameters is called with `""` by some providers (found live): that means `{}`
      let args0 := (str f "arguments").getD "{}"
      let args := if args0.trimAscii.isEmpty then "{}" else args0
      pure ⟨id, name, args⟩
  if calls.isEmpty && content.trimAscii.isEmpty then throw "empty reply"
  let u := (j.getObjVal? "usage").toOption
  let nat (k : String) : Option Nat := u.bind fun u => (u.getObjVal? k).toOption.bind fun t => t.getNat?.toOption
  let cached := (u.bind fun u => (u.getObjVal? "prompt_tokens_details").toOption.bind fun d =>
    (d.getObjVal? "cached_tokens").toOption.bind fun t => t.getNat?.toOption).getD 0
  let cost := match nat "prompt_tokens", nat "completion_tokens" with
    | some p, some c => oldCost p cached c
    | _, _ => (nat "total_tokens").getD 0
  pure ⟨content, calls, cost, j⟩


/-- Fold a server-sent-event stream into one chat-completions response, as parsed (a response that is already JSON is parsed, and a text that does not
parse is the parse error): the reply is rendered and parsed once, here, never folded into text and parsed again. -/
def oldNormalize (resp : String) : Except String Json := Id.run do
  if resp.trimAscii.startsWith "{" then return Json.parse resp
  let mut content := ""
  let mut calls : Array (Nat × String × String × String) := #[]    -- (index, id, name, arguments)
  let mut finish : Option String := none
  let mut usage : Option Json := none
  let mut err : Option String := none
  let mut served : Option String := none
  let str (o : Json) (k : String) : Option String := (o.getObjVal? k).toOption.bind (·.getStr?.toOption)
  for line in resp.splitOn "\n" do
    let l := line.trimAscii.toString
    unless l.startsWith "data:" do continue
    let payload := (l.drop 5).trimAscii.toString
    if payload == "[DONE]" || payload.isEmpty then continue
    let some j := (Json.parse payload).toOption | continue
    if let some e := (j.getObjVal? "error").toOption then err := some e.compress
    if served.isNone then served := str j "model"
    if let some u := (j.getObjVal? "usage").toOption then
      if u != Json.null then usage := some u
    let some ch := ((j.getObjVal? "choices").toOption.bind (·.getArr?.toOption)).bind (·[0]?) | continue
    if let some fr := str ch "finish_reason" then finish := some fr
    let some d := (ch.getObjVal? "delta").toOption | continue
    if let some c := str d "content" then content := content ++ c
    if let some tcs := (d.getObjVal? "tool_calls").toOption.bind (·.getArr?.toOption) then
      for tc in tcs do
        let idx := ((tc.getObjVal? "index").toOption.bind (·.getNat?.toOption)).getD 0
        let id := (str tc "id").getD ""
        let f := (tc.getObjVal? "function").toOption
        let name := (f.bind (str · "name")).getD ""
        let args := (f.bind (str · "arguments")).getD ""
        match calls.findIdx? (·.1 == idx) with
        | some i => let (a, b, c, e) := calls[i]!; calls := calls.set! i (a, if b.isEmpty then id else b, c ++ name, e ++ args)
        | none => calls := calls.push (idx, id, name, args)
  if let some e := err then return .ok (Json.mkObj [("stream_error", e)])
  let toolCalls := Json.arr (calls.map fun (_, id, name, args) =>
    Json.mkObj [("id", id), ("type", "function"), ("function", Json.mkObj [("name", name), ("arguments", if args.trimAscii.isEmpty then "{}" else args)])])
  let msg := Json.mkObj ([("role", Json.str "assistant"), ("content", if content.isEmpty then Json.null else Json.str content)] ++
    (if calls.isEmpty then [] else [("tool_calls", toolCalls)]))
  .ok (Json.mkObj ([("choices", Json.arr #[Json.mkObj [("message", msg), ("finish_reason", match finish with | some f => Json.str f | none => Json.null)]])] ++
    (match usage with | some u => [("usage", u)] | none => []) ++
    (match served with | some m => [("model", Json.str m)] | none => [])))

/-- The model the provider says it served. -/
def oldServed (j : Json) : Option String :=
  (j.getObjVal? "model").toOption.bind (·.getStr?.toOption)

/-- The provider's finish reason (`length` means the reply was cut off). -/
def oldFinish (j : Json) : Option String := do
  let ch ← (← (j.getObjVal? "choices").toOption.bind (·.getArr?.toOption))[0]?
  (ch.getObjVal? "finish_reason").toOption.bind (·.getStr?.toOption)

/-- `Llm.parseCache` as it was. -/
def oldCache (j : Json) : Option (Nat × Nat) := do
  let u ← (j.getObjVal? "usage").toOption
  let pt ← (u.getObjVal? "prompt_tokens").toOption >>= fun t => t.getNat?.toOption
  let ct := ((u.getObjVal? "prompt_tokens_details").toOption.bind fun d =>
    (d.getObjVal? "cached_tokens").toOption.bind fun t => t.getNat?.toOption).getD 0
  pure (pt, ct)


/-- The cost a live run charges for a report: what the machine hands `finish` (`LungSpec.CallNumbers.acceptedWeight` of `Lung.Native.weigh`), which is the units of the call's own record
(`acceptedWeight_reply`) — the report's own counts when it gives both, else the pair `refold` recovers from its total, else the bare total, and never less than one unit (the machine charges
a reply at least one, as it always did: `Agent.charge`; the report's own total is not charged twice). -/
def newCost (r : LungSpec.WireReply.Reply) : Nat :=
  let units := Lung.Native.weigh {}
  LungSpec.CallNumbers.acceptedWeight units (some (r.usage, r.calls.size))

/-- What the old pipeline gave: the pieces `ModelCall` read. -/
def oldRead (raw : String) : Except String (String × Array (String × String × String) × Nat × Option String × Option String × Option (Nat × Nat)) := do
  let j ← oldNormalize raw
  let r ← oldParseReply j
  pure (r.content, r.calls.map fun c => (c.id, c.name, c.args), r.cost, oldServed j, oldFinish j, oldCache j)

def newRead (raw : String) : Except String (String × Array (String × String × String) × Nat × Option String × Option String × Option (Nat × Nat)) := do
  let r ← Lung.Native.decodeReply raw
  pure (r.content, r.calls.map fun c => (c.id, c.name, c.args), newCost r, r.served, r.finish, r.cache)

def show' (x : Except String (String × Array (String × String × String) × Nat × Option String × Option String × Option (Nat × Nat))) : String :=
  match x with
  | .error _ => "error"
  | .ok (c, cs, k, m, f, u) => s!"ok {c.quote} {cs} cost={k} served={m} finish={f} cache={u}"

/-! ## Streams -/

def frame (j : Json) : String := "data: " ++ j.compress

def textF (model : Option String) (t : String) : Json :=
  Json.mkObj ([("choices", Json.arr #[Json.mkObj [("delta", Json.mkObj [("content", t)])]])] ++ (match model with | some m => [("model", Json.str m)] | none => []))

def callF (idx : Option Nat) (id name args : Option String) : Json :=
  let f := Json.mkObj ((match name with | some n => [("name", Json.str n)] | none => []) ++ (match args with | some a => [("arguments", Json.str a)] | none => []))
  let tc := Json.mkObj ((match idx with | some i => [("index", Json.num i)] | none => []) ++ (match id with | some i => [("id", Json.str i)] | none => []) ++ [("function", f)])
  Json.mkObj [("choices", Json.arr #[Json.mkObj [("delta", Json.mkObj [("tool_calls", Json.arr #[tc])])]])]

def finishF (fr : String) : Json := Json.mkObj [("choices", Json.arr #[Json.mkObj [("delta", Json.mkObj []), ("finish_reason", Json.str fr)]])]

def usageF (u : Json) : Json := Json.mkObj [("choices", Json.arr #[]), ("usage", u)]

def u1 : Json := Json.mkObj [("prompt_tokens", Json.num 120), ("completion_tokens", Json.num 40), ("total_tokens", Json.num 160)]
def u2 : Json := Json.mkObj [("prompt_tokens", Json.num 120), ("completion_tokens", Json.num 40), ("prompt_tokens_details", Json.mkObj [("cached_tokens", Json.num 100)])]
def u3 : Json := Json.mkObj [("total_tokens", Json.num 77)]
def u4 : Json := Json.mkObj [("prompt_tokens", Json.num 9)]

def texts : List (List String) := [[], ["Hel", "lo"], ["a"], ["héllo ✓ ", "wörld"], ["  ", "\n"], ["{\"not\":", "\"json\"}"]]
def callSets : List (List Json) :=
  [ [], [callF (some 0) (some "c1") (some "python") (some "{\"co"), callF (some 0) none none (some "de\":1}")]
  , [callF (some 0) (some "c1") (some "python") (some "{}"), callF (some 1) (some "c2") (some "recall") (some "{\"h"), callF (some 0) none none none, callF (some 1) none none (some "andle\":0}")]
  , [callF (some 0) (some "c") (some "list_asks") (some "")], [callF (some 0) (some "c") (some "list_asks") (some "  \n")]
  , [callF none (some "c") (some "python") (some "{}")] ]
def finishes : List (Option String) := [none, some "stop", some "length", some "tool_calls", some "content_filter"]
def usages : List (Option Json) := [none, some u1, some u2, some u3, some u4]
def models : List (Option String) := [none, some "gpt-x"]

/-- Every stream the lists make: the pieces in the order text, calls, finish, usage, in LF or CRLF dress. -/
def streams : List (String × Bool) := Id.run do
  let mut out : List (String × Bool) := []
  let mut k := 0
  for ts in texts do
    for cs in callSets do
      for fr in finishes do
        for us in usages do
          k := k + 1
          -- thin the product: every combination of two lists, and a stride over the rest
          if (k % 7 == 0) || (ts.isEmpty && cs.isEmpty) || fr.isNone || us.isNone then
            let m := models[k % 2]!
            let fs : List String := (ts.map (fun t => frame (textF m t))) ++ (cs.map frame ++ ((cs.map frame) |>.take 0)) ++ (match fr with | some f => [frame (finishF f)] | none => []) ++ (match us with | some u => [frame (usageF u)] | none => [])
            for (sep, tag) in [("\n\n", true), ("\r\n\r\n", false)] do
              out := out ++ [(String.intercalate sep (fs ++ ["data: [DONE]", ""]), tag)]
  return out

/-- Dressings that change nothing: a comment, an `event: message` line, an extra blank line, a space-less `data:`. -/
def dressed : List String :=
  let a := frame (textF (some "m") "Hi")
  let b := frame (finishF "stop")
  [ ": keep-alive\n\n" ++ a ++ "\n\n" ++ b ++ "\n\ndata: [DONE]\n\n"
  , "event: message\n" ++ a ++ "\n\n" ++ b ++ "\n\ndata: [DONE]\n\n"
  , a ++ "\n\n\n\n" ++ b ++ "\n\ndata: [DONE]\n\n"
  , a.replace "data: " "data:" ++ "\n\n" ++ b ++ "\n\ndata: [DONE]\n\n"
  , a ++ "\n\n: c1\n: c2\n" ++ b ++ "\n\ndata: [DONE]\n\n\n" ]

/-! ## Plain replies -/

def msg (content : Json) (calls : List Json) : Json :=
  Json.mkObj ([("role", Json.str "assistant"), ("content", content)] ++ (if calls.isEmpty then [] else [("tool_calls", Json.arr calls.toArray)]))
def tc (id name args : String) : Json := Json.mkObj [("id", id), ("type", "function"), ("function", Json.mkObj [("name", name), ("arguments", args)])]
def reply (m : Json) (fr : Option String) (us : Option Json) (model : Option String) : String :=
  (Json.mkObj ([("choices", Json.arr #[Json.mkObj ([("index", Json.num 0), ("message", m)] ++ (match fr with | some f => [("finish_reason", Json.str f)] | none => []))])]
    ++ (match us with | some u => [("usage", u)] | none => []) ++ (match model with | some x => [("model", Json.str x)] | none => []))).compress

def plain : List String :=
  [ reply (msg "hi" []) (some "stop") (some u2) (some "gpt-x")
  , reply (msg "hi" []) none none none
  , reply (msg Json.null [tc "c1" "python" "{\"code\":\"1+1\"}"]) (some "tool_calls") (some u1) (some "m")
  , reply (msg "text and call" [tc "c1" "python" "{}", tc "c2" "recall" "{\"handle\":0}"]) (some "tool_calls") (some u2) none
  , reply (msg Json.null [tc "c" "list_asks" ""]) (some "tool_calls") none none
  , reply (msg Json.null [tc "c" "list_asks" "   "]) none (some u3) none
  , reply (msg "cut" []) (some "length") (some u4) none
  , reply (msg "" []) (some "stop") none none, reply (msg Json.null []) none none none, reply (msg "  \n" []) none none none
  , "{\"choices\":[{\"message\":{\"content\":\"héllo ✓\"}}]}", "{\"choices\":[{\"message\":{\"content\":\"x\"}},{\"message\":{\"content\":\"second\"}}]}"
  , "{\"choices\":[{\"message\":{\"content\":\"x\",\"refusal\":\"no\"}}]}", "{\"model\":\"m\",\"choices\":[{\"message\":{\"content\":\"x\"},\"finish_reason\":\"stop\"}]}"
  , "{\"choices\":[]}", "{\"choices\":[{}]}", "{\"choices\":[{\"message\":{}}]}", "{\"choices\":{}}", "{}", "{\"error\":{\"message\":\"boom\"}}"
  , "{\"choices\":[{\"message\":{\"content\":\"x\"}}],\"usage\":{\"prompt_tokens\":3,\"completion_tokens\":2,\"prompt_tokens_details\":{\"cached_tokens\":1}}}"
  , "{\"choices\":[{\"message\":{\"content\":\"x\"}}],\"usage\":null}", "{\"choices\":[{\"message\":{\"content\":\"x\"}}],\"model\":null}"
  , "  {\"choices\":[{\"message\":{\"content\":\"x\"}}]}\n", "{\"choices\":[{\"message\":{\"content\":\"x\"}}],\"choices\":[{\"message\":{\"content\":\"y\"}}]}"
  , "", "   ", "not json at all", "<html>502 bad gateway</html>", "{\"choices\":[{\"message\":{\"content\":\"x\"}}" ]

/-! ## The differences, on purpose -/

def d1 : String := frame (textF none "ab") ++ "\n\n"                                                      -- no sentinel, no finish reason: refused (was taken)
def d1ok : String := frame (textF none "ab") ++ "\n\n" ++ frame (finishF "stop") ++ "\n\n"               -- no sentinel after a finish reason: taken, as before
def d2 : String := frame (textF none "ab") ++ "\n\ndata: this is not json\n\n" ++ frame (finishF "stop") ++ "\n\ndata: [DONE]\n\n"   -- a frame that is not JSON: refused (was skipped)
def d3 : String := frame (textF none "ab") ++ "\n\ndata: {\"error\":{\"message\":\"boom\"}}\n\n"          -- an error chunk: refused with its message
def d4 : String := String.intercalate "\n\n" [frame (callF (some 0) (some "c") (some "py") (some "{}")), frame (callF (some 0) none (some "thon") none), "data: [DONE]", ""]   -- the first name
def d5 : String := String.intercalate "\n\n" [frame (callF (some 0) none (some "python") (some "{}")), "data: [DONE]", ""]   -- a call with no id: refused (was dropped, then "empty reply")

def d6 : String := "{\"choices\":[{\"message\":{\"content\":\"x\",\"tool_calls\":[{\"function\":{\"name\":\"p\",\"arguments\":\"{}\"}}]}}]}"   -- a plain call with no id: refused (was dropped)
def d7 : String := "{\"choices\":[{\"message\":{\"content\":null,\"tool_calls\":[{\"id\":\"c\",\"function\":{\"name\":\"p\"}}]}}]}"        -- no arguments member: refused (was {})
def d8 : String := "{\"choices\":[{\"message\":{\"content\":\"x\"}}],\"usage\":{\"prompt_tokens\":\"12\"}}"                                 -- a count that is not a natural: refused (read as absent)
def d9 : String := "{\"choices\":[{\"message\":{\"content\":\"x\\ud800\"}}]}"                                                                -- a lone surrogate: the strict parser refuses (Lean.Json took it)

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  let mut oks := 0
  let mut errs := 0
  let fail (what s : String) (o nw : String) : IO Unit := IO.eprintln s!"[wire reply check] FAILED: {what}: {(s.take 100).toString.quote}\n  old {o}\n  new {nw}"
  -- the weights are the run's: at the defaults the spec charges what the old arithmetic charged (`Policy.weightedCost_default`) or, for a report of no tokens, the one unit the machine
  -- charges at least (`Agent.charge`; the old arithmetic charged nothing and the agent was charged one anyway); and a report the provider named both counts in is weighed by the run's
  -- weights, not by its total
  let corpus : List String := (streams.map Prod.fst) ++ dressed ++ plain
  let mut weighed := 0
  let mut priced := 0
  for s in corpus do
    if let .ok r := Lung.Native.decodeReply s then
      if let (some p, some c) := (r.usage.bind (·.promptTokens), r.usage.bind (·.completionTokens)) then
        n := n + 1
        weighed := weighed + 1
        if Lung.Native.weigh {} r.usage != max 1 (oldCost p ((r.usage.bind (·.cachedTokens)).getD 0) c) then
          fail "the defaults weigh what the old arithmetic charges" s "" ""; bad := bad + 1
        if Lung.Native.weigh { cachedPerMille := 3, outputPerMille := 600 } r.usage !=
            (p - min ((r.usage.bind (·.cachedTokens)).getD 0) p) + (min ((r.usage.bind (·.cachedTokens)).getD 0) p * 3 + 999) / 1000 + c * 600 / 1000 then
          fail "a run's weights are the weights charged" s "" ""; bad := bad + 1
        else priced := priced + 1
  for (s, _) in streams do
    n := n + 1
    let o := oldRead s; let nw := newRead s
    if show' o != show' nw then fail "stream" s (show' o) (show' nw); bad := bad + 1
    if nw.toOption.isSome then oks := oks + 1 else errs := errs + 1
  for s in dressed ++ plain do
    n := n + 1
    let o := oldRead s; let nw := newRead s
    if show' o != show' nw then fail "reply" s (show' o) (show' nw); bad := bad + 1
    if nw.toOption.isSome then oks := oks + 1 else errs := errs + 1
  -- the corpus is not vacuous
  if oks < 100 || errs < 20 then IO.eprintln s!"[wire reply check] FAILED: the corpus is lopsided ({oks} replies, {errs} refusals)"; bad := bad + 1
  if weighed < 20 || priced != weighed then IO.eprintln s!"[wire reply check] FAILED: the cost corpus is too thin ({weighed} weighed, {priced} priced)"; bad := bad + 1
  -- the differences
  n := n + 10
  let isOk (x : Except String _) := x.toOption.isSome
  if !(isOk (oldRead d1) && !isOk (newRead d1)) then IO.eprintln "[wire reply check] FAILED: a stream with no sentinel and no finish reason"; bad := bad + 1
  if show' (oldRead d1ok) != show' (newRead d1ok) || !isOk (newRead d1ok) then IO.eprintln "[wire reply check] FAILED: a stream with a finish reason and no sentinel"; bad := bad + 1
  if !(isOk (oldRead d2) && !isOk (newRead d2)) then IO.eprintln "[wire reply check] FAILED: a frame that is not JSON"; bad := bad + 1
  if !(match newRead d3 with | .error e => (e.splitOn "boom").length > 1 | .ok _ => false) then IO.eprintln "[wire reply check] FAILED: an error chunk is refused with its message"; bad := bad + 1
  let d4bad : Bool := match newRead d4 with | .ok (_, cs, _, _, _, _) => cs.map (·.2.1) != #["py"] | .error _ => true
  if d4bad then IO.eprintln "[wire reply check] FAILED: a call's name is the first fragment's"; bad := bad + 1
  if (isOk (newRead d5)) then IO.eprintln "[wire reply check] FAILED: a call with no id is refused"; bad := bad + 1
  for (d, what) in [(d6, "a plain call with no id"), (d7, "a plain call with no arguments"), (d8, "a usage count that is not a natural"), (d9, "a lone surrogate")] do
    if !(isOk (oldRead d) && !isOk (newRead d)) then IO.eprintln s!"[wire reply check] FAILED: {what} is refused"; bad := bad + 1
  if bad == 0 then IO.println s!"wire reply: the pinned library and the spec's policy read {n} streams and replies exactly as the Lean.Json glue did, and differ only where documented: ok"; return 0
  else return 1

end Lung.WireReplyCheck
