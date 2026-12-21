import LeanJson.Compat
import LungSpec.Actor
/-! # What the context stores for a tool turn, and how it is shown to the model (glue inventory rows 16a, 16b)

The agent's context is a list of text blocks. A reply that makes tool calls is stored as one assistant block whose text is a small JSON envelope
(`encodeAssistant`); each call's result as a user block holding a `lung:tool` envelope (`encodeToolResult`). `render` turns the blocks back into the
messages of the next request. Both were handler code in `Lung.Native`: parsing and pairing decisions with no proof about them. They are the spec now.
The provider's own JSON (the shape of an `assistant` message with `tool_calls`, of a `tool` message) is NOT here: it is someone else's format and
stays a boundary (`Lung.Native.Msg.toPair`); this module decides only the *sequence* of messages (`Msg`) and what each carries.

* **The codec** (16a): `envelope_roundtrip` (what is stored for a turn, a result, is read back: content, and every call field for field, in order) at the
  level of JSON values, as `Codec` and `Records` (turning a value into bytes and back is Lean's library, the toolchain). The two envelopes are
  told apart (`asst_not_tool`, `tool_not_asst`): a stored reply is never read as a result nor a result as a reply.
* **The pairing** (16b), `render_paired`: in what `render` shows the model, every call of an assistant turn is answered by exactly one `tool` message,
  directly after it, in call order, carrying the call's id; and no `tool` message appears anywhere else. A result whose call is gone (elided away,
  or from an earlier turn) is plain text (`orphan_result_text`), never an orphan `tool` message; a call nobody answered gets a placeholder
  (`unanswered_placeholder`), so a request is always well formed. A result right after its call is the call's answer (`answered_content`).
* **Prefix-stability** (cache coherence, decision 0002), `render_append_assistant`, `render_prefix_stable`: when the context is extended by the model's
  reply, what was rendered before is a prefix of what is rendered now, byte for byte, **whatever the prefix was**: a reply ends every open turn, so
  nothing earlier is re-read. (A context that is *not* extended this way, an elision or a reply that is not an assistant block, is a cache break, which
  the machine counts by epoch: `Context.lean`.)

What is not proved: that the provider accepts the messages (a boundary); that `Json.compress`/`Json.parse` are inverse on text (the toolchain);
that call ids in a context are distinct (the machine allocates them as `base + i`; the pairing above is positional, so it holds either way).
Every conditional theorem has a concrete non-vacuity witness at the bottom of the file. -/
open LeanJson.Compat

namespace LungSpec.Stored

/-! ## The codec -/

/-- One tool call as the model made it: the provider's id, the tool's name, the arguments exactly as sent (a JSON string). -/
structure Call where
  id   : String
  name : String
  args : String        -- the arguments exactly as the model sent them (a JSON string)
  deriving Inhabited, DecidableEq

def Call.toJson (c : Call) : Json :=
  Json.mkObj [("id", c.id), ("name", c.name), ("args", c.args)]

def Call.ofJson (j : Json) : Option Call := do
  pure ⟨← (← (j.getObjVal? "id").toOption).getStr?.toOption, ← (← (j.getObjVal? "name").toOption).getStr?.toOption,
        ← (← (j.getObjVal? "args").toOption).getStr?.toOption⟩

/-- The envelope of an assistant turn that made calls, and of one tool result (as JSON values). -/
def asstJson (content : String) (calls : Array Call) : Json :=
  Json.mkObj [("lung", "asst"), ("content", content), ("calls", Json.arr (calls.map Call.toJson))]

def toolJson (id content : String) : Json :=
  Json.mkObj [("lung", "tool"), ("id", id), ("content", content)]

/-- The stored text of an assistant turn that made calls. -/
def encodeAssistant (content : String) (calls : Array Call) : String := (asstJson content calls).compress

/-- The stored text of one tool result. -/
def encodeToolResult (id content : String) : String := (toolJson id content).compress

/-- Read an envelope's value as an assistant turn: its kind must be `asst` and it must carry a `calls` array (a call that does not read is dropped). -/
def asstOfJson (j : Json) : Option (String × Array Call) := do
  guard ((← (j.getObjVal? "lung").toOption.bind (·.getStr?.toOption)) == "asst")
  let content := ((j.getObjVal? "content").toOption.bind (·.getStr?.toOption)).getD ""
  let calls ← ((j.getObjVal? "calls").toOption.bind (·.getArr?.toOption))
  pure (content, calls.filterMap Call.ofJson)

def toolOfJson (j : Json) : Option (String × String) := do
  guard ((← (j.getObjVal? "lung").toOption.bind (·.getStr?.toOption)) == "tool")
  pure (← (j.getObjVal? "id").toOption.bind (·.getStr?.toOption), ← (j.getObjVal? "content").toOption.bind (·.getStr?.toOption))

def decodeAssistant (text : String) : Option (String × Array Call) := do
  guard (text.startsWith "{\"lung\":\"asst\"" || text.startsWith "{\"calls\"" || text.startsWith "{\"content\"")
  asstOfJson (← (Json.parse text).toOption)

def decodeToolResult (text : String) : Option (String × String) := do
  guard (text.startsWith "{")
  toolOfJson (← (Json.parse text).toOption)

/-! ### The theorems -/

theorem guard_true' : (guard True : Option Unit) = some () := rfl
theorem guard_false' : (guard False : Option Unit) = none := rfl

private theorem lookup_insertEntry_ne {α : Type} {k k' : String} {v : α} (hne : k ≠ k') :
    ∀ l : List (String × α), SMap.lookup k (SMap.insertEntry k' v l) = SMap.lookup k l
  | [] => by simp +decide [SMap.insertEntry, SMap.lookup, hne]
  | (k'', v'') :: t => by
    unfold SMap.insertEntry
    split
    · simp [SMap.lookup, hne]
    · split
      · rename_i heq; subst heq; simp [SMap.lookup, hne]
      · by_cases h1 : k = k''
        · subst h1; simp [SMap.lookup]
        · simp [SMap.lookup, h1, lookup_insertEntry_ne hne t]

private theorem mkObj_get_compat (l : List (String × Json)) (ks : List String) (hk : l.map Prod.fst = ks) (hl : ks.Nodup)
    {k : String} {v : Json} (hm : (k, v) ∈ l) : (Json.mkObj l).getObjVal? k = .ok v := by
  have hnd : (l.map Prod.fst).Nodup := hk ▸ hl
  have key : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = m.get? k := by
    intro m rest
    induction rest generalizing m with
    | nil => intro _ _; rfl
    | cons p t ih =>
      intro hnd' hne
      rw [List.foldl_cons, ih _ (List.nodup_cons.1 hnd').2 (fun q hq => hne q (List.mem_cons_of_mem _ hq))]
      exact lookup_insertEntry_ne (Ne.symm (hne p (List.mem_cons_self ..))) m.entries
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      (rest.map Prod.fst).Nodup → (k, v) ∈ rest →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = some v := by
    intro m rest hnd' hm'
    induction rest generalizing m with
    | nil => simp at hm'
    | cons p t ih =>
      rw [List.map_cons, List.nodup_cons] at hnd'
      rcases List.mem_cons.1 hm' with rfl | ht
      · rw [List.foldl_cons, key _ t hnd'.2 (fun q hq hqk => hnd'.1 (List.mem_map.2 ⟨q, hq, hqk⟩))]
        exact SMap.get?_insert m k v
      · exact ih _ hnd'.2 ht
  exact Json.getObjVal?_obj _ k v (go SMap.empty l hnd hm)

theorem Call.get {c : Call} {k : String} {v : Json} (hm : (k, v) ∈ [("id", (c.id : Json)), ("name", (c.name : Json)), ("args", (c.args : Json))]) :
    c.toJson.getObjVal? k = .ok v :=
  mkObj_get_compat _ ["id", "name", "args"] rfl (by decide) hm

/-- A call reads back from what it is stored as. -/
theorem Call.ofJson_toJson (c : Call) : Call.ofJson c.toJson = some c := by
  have h0 : c.toJson.getObjVal? "id" = .ok (Json.str c.id) := Call.get (by simp)
  have h1 : c.toJson.getObjVal? "name" = .ok (Json.str c.name) := Call.get (by simp)
  have h2 : c.toJson.getObjVal? "args" = .ok (Json.str c.args) := Call.get (by simp)
  simp [Call.ofJson, h0, h1, h2, Json.getStr?, Except.toOption, bind, pure, Except.pure]

theorem filterMap_ofJson_toJson (cs : Array Call) : (cs.map Call.toJson).filterMap Call.ofJson = cs := by
  rw [Array.filterMap_map]
  have : (Call.ofJson ∘ Call.toJson) = some := funext Call.ofJson_toJson
  rw [this]
  exact Array.filterMap_some

theorem asst_get {content : String} {calls : Array Call} {k : String} {v : Json}
    (hm : (k, v) ∈ [("lung", (Json.str "asst")), ("content", (Json.str content)), ("calls", Json.arr (calls.map Call.toJson))]) :
    (asstJson content calls).getObjVal? k = .ok v :=
  mkObj_get_compat _ ["lung", "content", "calls"] rfl (by decide) hm

theorem tool_get {id content : String} {k : String} {v : Json}
    (hm : (k, v) ∈ [("lung", (Json.str "tool")), ("id", (Json.str id)), ("content", (Json.str content))]) :
    (toolJson id content).getObjVal? k = .ok v :=
  mkObj_get_compat _ ["lung", "id", "content"] rfl (by decide) hm

/-- **An assistant turn reads back from what it is stored as**: its content and every call, field for field, in order. -/
theorem asst_roundtrip (content : String) (calls : Array Call) : asstOfJson (asstJson content calls) = some (content, calls) := by
  have h0 : (asstJson content calls).getObjVal? "lung" = .ok (Json.str "asst") := asst_get (by simp)
  have h1 : (asstJson content calls).getObjVal? "content" = .ok (Json.str content) := asst_get (by simp)
  have h2 : (asstJson content calls).getObjVal? "calls" = .ok (Json.arr (calls.map Call.toJson)) := asst_get (by simp)
  simp [asstOfJson, h0, h1, h2, Json.getStr?, Json.getArr?, Except.toOption, bind, pure, Except.pure, guard_true']
  have := filterMap_ofJson_toJson calls
  simp_all

/-- **A tool result reads back from what it is stored as**: the id of the call it answers, and its content. -/
theorem tool_roundtrip (id content : String) : toolOfJson (toolJson id content) = some (id, content) := by
  have h0 : (toolJson id content).getObjVal? "lung" = .ok (Json.str "tool") := tool_get (by simp)
  have h1 : (toolJson id content).getObjVal? "id" = .ok (Json.str id) := tool_get (by simp)
  have h2 : (toolJson id content).getObjVal? "content" = .ok (Json.str content) := tool_get (by simp)
  simp [toolOfJson, h0, h1, h2, Json.getStr?, Except.toOption, bind, pure, Except.pure, guard_true']

/-- **The stored envelopes round trip** (the two codecs, as one statement). -/
theorem envelope_roundtrip (id content : String) (calls : Array Call) :
    asstOfJson (asstJson content calls) = some (content, calls) ∧ toolOfJson (toolJson id content) = some (id, content) :=
  ⟨asst_roundtrip content calls, tool_roundtrip id content⟩

/-- A stored reply is never read as a result. -/
theorem asst_not_tool (content : String) (calls : Array Call) : toolOfJson (asstJson content calls) = none := by
  have h0 : (asstJson content calls).getObjVal? "lung" = .ok (Json.str "asst") := asst_get (by simp)
  simp [toolOfJson, h0, Json.getStr?, Except.toOption, bind, pure, Except.pure, guard_false']

/-- A stored result is never read as a reply. -/
theorem tool_not_asst (id content : String) : asstOfJson (toolJson id content) = none := by
  have h0 : (toolJson id content).getObjVal? "lung" = .ok (Json.str "tool") := tool_get (by simp)
  simp [asstOfJson, h0, Json.getStr?, Except.toOption, bind, pure, Except.pure, guard_false']

/-- Through the text, given the two facts the toolchain owns: the text of a value parses back to it, and it begins as the guard expects. -/
theorem decodeAssistant_encode (content : String) (calls : Array Call)
    (hp : Json.parse (encodeAssistant content calls) = .ok (asstJson content calls))
    (hs : (encodeAssistant content calls).startsWith "{\"calls\"" = true) :
    decodeAssistant (encodeAssistant content calls) = some (content, calls) := by
  simp [decodeAssistant, hs, hp, Except.toOption, bind, Option.bind, asst_roundtrip, guard_true']

theorem decodeToolResult_encode (id content : String)
    (hp : Json.parse (encodeToolResult id content) = .ok (toolJson id content))
    (hs : (encodeToolResult id content).startsWith "{" = true) :
    decodeToolResult (encodeToolResult id content) = some (id, content) := by
  simp [decodeToolResult, hs, hp, Except.toOption, bind, Option.bind, tool_roundtrip, guard_true']

/-! ## What the model is shown -/

/-- One message of the next request, before the provider's own JSON is put around it: plain text with a role, an assistant turn with its calls, or the
answer to one call. -/
inductive Msg where
  | text (role content : String)
  | synthUser (content : String)
  | asst (content : String) (calls : Array Call)
  | tool (id content : String)
  deriving DecidableEq

/-- The role a block is shown under (an elided block keeps the role of what it replaced). -/
def role : Block → String
  | .user .. => "user"
  | .assistant _ => "assistant"
  | .elided true _ => "user"
  | .elided false _ => "assistant"

/-- Whether a block represents a genuine user turn (an admitted `.user` reference, as opposed to
a synthetic failure report or elision placeholder). -/
def isGenuineUserBlock : Block → Bool
  | .user _ (.ref _ _) => true
  | _ => false

/-- The text of a block: the stored text; a failure report in brackets; an elision's placeholder, which says how to recall the content. -/
def text (st : Nat → String) : Block → String
  | .user _ (.ref h _) => st h
  | .user _ (.failure k) => s!"[{repr k}]"
  | .assistant (.ref h _) => st h
  | .assistant (.failure k) => s!"[{repr k}]"
  | .elided true h => s!"[earlier input elided to save context; handle {h}: recall({h}) reads it back]"
  | .elided false h => s!"[earlier reply elided to save context; handle {h}: recall({h}) reads it back]"

/-- What a call that nobody answered is shown with. -/
def noResult : String := "[no result]"

/-- The newest result recorded for an id (the list has the newest first), or the placeholder. -/
def answerOf (m : List (String × String)) (id : String) : String := ((m.find? (·.1 == id)).map (·.2)).getD noResult

/-- Pull the results for `calls` out of the blocks that follow an assistant turn, up to the next assistant block, newest first; the other blocks
keep their order (and the next assistant block, with all that follows it, is left as it was). -/
def collect (st : Nat → String) (calls : Array Call) : List Block → List (String × String) → List Block → List (String × String) × List Block
  | [], m, keep => (m, keep.reverse)
  | b :: more, m, keep =>
    if role b == "assistant" then (m, keep.reverse ++ (b :: more))
    else match decodeToolResult (text st b) with
      | some (id, content) => if calls.any (·.id == id) then collect st calls more ((id, content) :: m) keep else collect st calls more m (b :: keep)
      | none => collect st calls more m (b :: keep)

theorem collect_length (st : Nat → String) (calls : Array Call) : ∀ (bs : List Block) (m : List (String × String)) (keep : List Block),
    (collect st calls bs m keep).2.length ≤ bs.length + keep.length := by
  intro bs
  induction bs with
  | nil => intro m keep; simp [collect]
  | cons b more ih =>
    intro m keep
    unfold collect
    split
    · simp; omega
    · split
      · split
        · rename_i id content _ _
          have := ih ((id, content) :: m) keep; simp at this ⊢; omega
        · have := ih m (b :: keep); simp at this ⊢; omega
      · have := ih m (b :: keep); simp at this ⊢; omega

/-- **Render the blocks as messages.** An assistant block that is a turn with calls becomes the turn, then one answer per call, in call order, taken from
the results that follow it; a result whose call is not in that turn stays where it was, as text; every other block is text under its role. -/
def render (st : Nat → String) : List Block → List Msg
  | [] => []
  | b :: rest =>
    if role b == "assistant" then
      match decodeAssistant (text st b) with
      | some (content, calls) =>
        Msg.asst content calls :: (calls.toList.map fun c => Msg.tool c.id (answerOf (collect st calls rest [] []).1 c.id)) ++
          render st (collect st calls rest [] []).2
      | none => Msg.text "assistant" (text st b) :: render st rest
    else
      match decodeToolResult (text st b) with
      | some (_, content) => Msg.synthUser ("[tool result] " ++ content) :: render st rest   -- an orphan: its call is gone
      | none => (if isGenuineUserBlock b then Msg.text "user" (text st b) else Msg.synthUser (text st b)) :: render st rest
termination_by bs => bs.length
decreasing_by
  all_goals first
    | (have := collect_length st calls rest [] []; simp at this ⊢; omega)
    | simp

/-! ### Pairing -/

/-- A well-paired message list: text anywhere; an assistant turn followed directly by one answer per call, in call order, each carrying its call's id.
No other `tool` message exists. -/
inductive Paired : List Msg → Prop
  | nil : Paired []
  | text (r s : String) (rest : List Msg) : Paired rest → Paired (Msg.text r s :: rest)
  | synthUser (s : String) (rest : List Msg) : Paired rest → Paired (Msg.synthUser s :: rest)
  | turn (content : String) (calls : Array Call) (answer : Call → String) (rest : List Msg) :
      Paired rest → Paired (Msg.asst content calls :: (calls.toList.map fun c => Msg.tool c.id (answer c)) ++ rest)

theorem Paired.append {a b : List Msg} (ha : Paired a) (hb : Paired b) : Paired (a ++ b) := by
  induction ha with
  | nil => simpa using hb
  | text r s rest _ ih => simpa using Paired.text r s _ ih
  | synthUser s rest _ ih => simpa using Paired.synthUser s _ ih
  | turn content calls answer rest _ ih => simpa using Paired.turn content calls answer _ ih

/-- **Every call is answered exactly once, directly after it.** Whatever the blocks, what `render` shows is well paired: every assistant turn is followed
by one `tool` message per call, in call order, with the call's id, and there is no other `tool` message. -/
theorem render_paired (st : Nat → String) : ∀ (n : Nat) (bs : List Block), bs.length ≤ n → Paired (render st bs) := by
  intro n
  induction n with
  | zero => intro bs h; have : bs = [] := List.length_eq_zero_iff.mp (by omega); subst this; rw [render]; exact .nil
  | succ n ih =>
    intro bs h
    cases bs with
    | nil => rw [render]; exact .nil
    | cons b rest =>
      rw [render]
      have hr : rest.length ≤ n := by simp at h; omega
      split
      · split
        · rename_i content calls _
          have hc := collect_length st calls rest [] []
          simp only [List.length_nil, Nat.add_zero] at hc
          have := Paired.turn content calls (fun c => answerOf (collect st calls rest [] []).1 c.id) _ (ih (collect st calls rest [] []).2 (by omega))
          simpa using this
        · exact .text _ _ _ (ih _ hr)
      · split
        · exact .synthUser _ _ (ih _ hr)
        · split
          · exact .text _ _ _ (ih _ hr)
          · exact .synthUser _ _ (ih _ hr)

/-- A result whose call is not in front of it is a synthetic user message, never a `tool` message and never a genuine user turn. -/
theorem orphan_result_text (st : Nat → String) (b : Block) (hb : role b = "user") (id content : String)
    (hd : decodeToolResult (text st b) = some (id, content)) :
    render st [b] = [Msg.synthUser ("[tool result] " ++ content)] := by
  rw [render]; simp [hb, hd]; rw [render]

/-- Any non-genuine user block renders as `Msg.synthUser` (even without unfolding `decodeToolResult`). -/
theorem non_genuine_user_synth (st : Nat → String) (b : Block)
    (hr : role b ≠ "assistant") (hg : isGenuineUserBlock b = false) :
    ∃ s, render st [b] = [Msg.synthUser s] := by
  rw [render]
  have hrole : (role b == "assistant") = false := beq_false_of_ne hr
  simp only [hrole, Bool.false_eq_true, ↓reduceIte]
  cases hd : decodeToolResult (text st b) with
  | some p => exact ⟨"[tool result] " ++ p.2, by rw [render]⟩
  | none => exact ⟨text st b, by simp [hg]; rw [render]⟩

/-- A synthetic failure user block renders as `Msg.synthUser`, not a genuine user turn. -/
theorem failure_user_synth (st : Nat → String) (src : ActorId) (k : FailureKind) :
    ∃ s, render st [.user src (.failure k)] = [Msg.synthUser s] :=
  non_genuine_user_synth st (.user src (.failure k)) (by simp [role]) rfl

/-- An elided user block renders as `Msg.synthUser`, not a genuine user turn. -/
theorem elided_user_synth (st : Nat → String) (h : Nat) :
    ∃ s, render st [.elided true h] = [Msg.synthUser s] :=
  non_genuine_user_synth st (.elided true h) (by simp [role]) rfl

/-- A call nobody answered is shown with the placeholder, so the request is well formed. -/
theorem unanswered_placeholder (st : Nat → String) (b : Block) (hb : role b = "assistant") (content : String) (calls : Array Call)
    (hd : decodeAssistant (text st b) = some (content, calls)) :
    render st [b] = Msg.asst content calls :: calls.toList.map (fun c => Msg.tool c.id noResult) := by
  rw [render]; simp [hb, hd, collect, answerOf]; rw [render]

/-- A result that directly follows its (only) call is that call's answer. -/
theorem answered_content (st : Nat → String) (b r : Block) (hb : role b = "assistant") (hr : role r = "user") (call : Call) (content : String)
    (hd : decodeAssistant (text st b) = some (content, #[call])) (answer : String)
    (hrd : decodeToolResult (text st r) = some (call.id, answer)) :
    render st [b, r] = [Msg.asst content #[call], Msg.tool call.id answer] := by
  rw [render]; simp [hb, hd, collect, hr, hrd, answerOf]; rw [render]

/-! ### Prefix-stability -/

theorem collect_append (st : Nat → String) (calls : Array Call) (a : Block) (cs : List Block) (ha : role a = "assistant") :
    ∀ (xs : List Block) (m : List (String × String)) (keep : List Block),
      collect st calls (xs ++ a :: cs) m keep = ((collect st calls xs m keep).1, (collect st calls xs m keep).2 ++ a :: cs) := by
  intro xs
  induction xs with
  | nil => intro m keep; simp [collect, ha]
  | cons b more ih =>
    intro m keep
    by_cases hb : role b = "assistant"
    · simp [collect, hb]
    · simp only [List.cons_append, collect, hb, beq_iff_eq, ite_false]
      split
      · split <;> simp [ih]
      · simp [ih]

/-- **A reply never changes what came before it.** Extending a context by an assistant block (the model's reply) leaves what was rendered for the
context as it was, and renders the rest as it would be rendered alone: a reply ends every open turn, so no earlier message is re-read. This is the
step from one request to the next, and it needs nothing of the prefix. -/
theorem render_append_assistant (st : Nat → String) (a : Block) (cs : List Block) (ha : role a = "assistant") :
    ∀ (n : Nat) (bs : List Block), bs.length ≤ n → render st (bs ++ a :: cs) = render st bs ++ render st (a :: cs) := by
  intro n
  induction n with
  | zero => intro bs h; have : bs = [] := List.length_eq_zero_iff.mp (by omega); subst this; simp [render]
  | succ n ih =>
    intro bs h
    cases bs with
    | nil => simp [render]
    | cons b rest =>
      have hr : rest.length ≤ n := by simp at h; omega
      rw [List.cons_append, render.eq_2 st b (rest ++ a :: cs), render.eq_2 st b rest]
      split
      · split
        · rename_i content calls _
          have hc := collect_length st calls rest [] []
          simp only [List.length_nil, Nat.add_zero] at hc
          rw [collect_append st calls a cs ha rest [] [], ih _ (by omega)]
          simp
        · rw [ih rest hr]; simp
      · split
        · rw [ih rest hr]; simp
        · rw [ih rest hr]; simp

/-- **Cache coherence of rendering**: the messages of a context are a prefix of the messages of the context extended by the model's reply. -/
theorem render_prefix_stable (st : Nat → String) (bs : List Block) (a : Block) (cs : List Block) (ha : role a = "assistant") :
    render st bs <+: render st (bs ++ a :: cs) := by
  rw [render_append_assistant st a cs ha bs.length bs (Nat.le_refl _)]
  exact List.prefix_append _ _

/-! ### Non-vacuity witnesses -/

private def sampleCall : Call :=
  { id := "c1", name := "read", args := "{}" }

private def sampleAsstBlock : Block :=
  .assistant (.ref 1 10)

private def sampleToolBlock : Block :=
  .user 0 (.ref 2 10)

private def sampleStore : Nat → String
  | 1 => encodeAssistant "hi" #[sampleCall]
  | 2 => encodeToolResult "c1" "ok"
  | _ => "plain"

/-- Non-vacuity for `Call.get`, `asst_get`, and `tool_get`: each field pair occurs in the object's key-value list and resolves via `getObjVal?`. -/
example :
    ("id", (sampleCall.id : Json)) ∈ [("id", (sampleCall.id : Json)), ("name", (sampleCall.name : Json)), ("args", (sampleCall.args : Json))] ∧
    ("lung", Json.str "asst") ∈ [("lung", Json.str "asst"), ("content", Json.str "hi"), ("calls", Json.arr (#[sampleCall].map Call.toJson))] ∧
    ("lung", Json.str "tool") ∈ [("lung", Json.str "tool"), ("id", Json.str "c1"), ("content", Json.str "ok")] := by
  simp

/- Non-vacuity for `decodeAssistant_encode` and `decodeToolResult_encode`
   (`Json.parse` and `String.startsWith` are checked by `#guard` on the compiled path):
   compressed `asstJson` / `toolJson` start as expected and parse back to the original envelopes. -/
#guard (encodeAssistant "hi" #[sampleCall]).startsWith "{\"calls\""
#guard (Json.parse (encodeAssistant "hi" #[sampleCall])).toOption == some (asstJson "hi" #[sampleCall])
#guard decodeAssistant (encodeAssistant "hi" #[sampleCall]) == some ("hi", #[sampleCall])
#guard (encodeToolResult "c1" "ok").startsWith "{"
#guard (Json.parse (encodeToolResult "c1" "ok")).toOption == some (toolJson "c1" "ok")
#guard decodeToolResult (encodeToolResult "c1" "ok") == some ("c1", "ok")

/-- Non-vacuity for `Paired.append`, `render_paired`, `render_append_assistant`, and `render_prefix_stable`:
    both blocks satisfy `role`, `render` is `Paired`, and appending an assistant block preserves the rendered prefix. -/
example : role sampleAsstBlock = "assistant" ∧
    role sampleToolBlock = "user" ∧
    Paired (render sampleStore [sampleAsstBlock, sampleToolBlock]) ∧
    render sampleStore [sampleToolBlock] <+: render sampleStore ([sampleToolBlock] ++ sampleAsstBlock :: []) := by
  refine ⟨rfl, rfl, render_paired sampleStore 2 [sampleAsstBlock, sampleToolBlock] (by decide),
    render_prefix_stable sampleStore [sampleToolBlock] sampleAsstBlock [] rfl⟩

/- Non-vacuity for `orphan_result_text`, `unanswered_placeholder`, and `answered_content`:
   an orphan tool result renders as plain user text, an unanswered call gets `noResult`, and a following result answers its call. -/
#guard render sampleStore [sampleToolBlock] == [Msg.synthUser "[tool result] ok"]
#guard render sampleStore [sampleAsstBlock] == [Msg.asst "hi" #[sampleCall], Msg.tool "c1" noResult]
#guard render sampleStore [sampleAsstBlock, sampleToolBlock] == [Msg.asst "hi" #[sampleCall], Msg.tool "c1" "ok"]

end LungSpec.Stored
