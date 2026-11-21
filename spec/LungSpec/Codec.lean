import Lean.Data.Json
import LungSpec.System
/-! # The journal's codec for the machine's events, with its round-trip theorem

What the journal writes for each input event of the machine, and how it reads it back. This used to be driver code (a handler under a conformance
suite); it is the spec now, because **recovery is only as good as the codec**: `recover_eq` assumes the journal returns the events it was given.
`sevent_roundtrip` proves it, at the level of JSON values (turning a JSON value into bytes and back is Lean's library, the toolchain).

The wire format is unchanged from the driver's: existing journals read the same. -/
open Lean

namespace LungSpec

def channels : List (String × System.Channel) := [("owner", .owner), ("peer", .peer), ("observer", .observer)]

def failureKinds : List (String × FailureKind) :=
  [("content_policy", .contentPolicy), ("refusal", .refusal), ("auth", .auth),
   ("forbidden", .forbidden), ("overflow", .overflow), ("quota", .quota), ("config", .config),
   ("provider", .provider), ("doom_loop", .doomLoop), ("interrupted", .interrupted),
   ("budget_exhausted", .budgetExhausted), ("provider_stall", .providerStall), ("oversized", .oversized), ("not_accepting", .notAccepting), ("queue_full", .queueFull), ("off", .off)]

def providerClasses : List (String × ProviderClass) :=
  [("rate_limit", .rateLimit), ("overloaded", .overloaded), ("transport", .transport),
   ("timeout", .timeout), ("auth", .auth), ("quota", .quota), ("config", .config),
   ("refused", .refused), ("overflow", .overflow), ("invalid", .invalid), ("output", .output),
   ("interrupted", .interrupted), ("off", .off)]

def nameOf {α : Type} [DecidableEq α] (tbl : List (String × α)) (x : α) : String :=
  (tbl.find? (·.2 == x)).map (·.1) |>.getD "?"

def ofName {α : Type} (what : String) (tbl : List (String × α)) (n : String) : Except String α :=
  match tbl.find? (·.1 == n) with
  | some (_, v) => pure v
  | none => throw s!"unknown {what} {n}"

def Payload.toJson : Payload → Json
  | .ref h sz => Json.mkObj [("ref", h), ("size", sz)]
  | .failure k => Json.mkObj [("failure", nameOf failureKinds k)]

def Payload.ofJson (j : Json) : Except String Payload :=
  match j.getObjVal? "ref" with
  | .ok h => do pure (.ref (← h.getNat?) (← (← j.getObjVal? "size").getNat?))
  | .error _ => do
    pure (.failure (← ofName "failure kind" failureKinds (← (← j.getObjVal? "failure").getStr?)))

def Completion.toJson : Completion → Json
  | .reply p u => Json.mkObj [("reply", Payload.toJson p), ("usage", u)]
  | .failed f =>
    Json.mkObj [("failed", Json.mkObj [("cls", nameOf providerClasses f.cls),
      ("retry_after_ms", match f.retryAfterMs with | some n => Json.num n | none => Json.null)])]

def Completion.ofJson (j : Json) : Except String Completion :=
  match j.getObjVal? "reply" with
  | .ok p => do
    pure (.reply (← Payload.ofJson p) (← (← j.getObjVal? "usage").getNat?))
  | .error _ => do
    let f ← j.getObjVal? "failed"
    let cls ← ofName "provider class" providerClasses (← (← f.getObjVal? "cls").getStr?)
    let ra ← match (← f.getObjVal? "retry_after_ms") with
      | .null => pure none
      | n => some <$> n.getNat?
    pure (.failed ⟨cls, ra⟩)

def outcomeJson : ToolOutcome → Json
  | .ok n => Json.mkObj [("o", "ok"), ("n", n)]
  | .unknownTool => Json.mkObj [("o", "unknown")]
  | .badArgs => Json.mkObj [("o", "bad_args")]
  | .denied => Json.mkObj [("o", "denied")]
  | .failed => Json.mkObj [("o", "failed")]
  | .repeated => Json.mkObj [("o", "repeated")]

def outcomeOfJson (j : Json) : Except String ToolOutcome := do
  match (← (← j.getObjVal? "o").getStr?) with
  | "ok" => pure (.ok (← (← j.getObjVal? "n").getNat?))
  | "unknown" => pure .unknownTool
  | "bad_args" => pure .badArgs
  | "denied" => pure .denied
  | "failed" => pure .failed
  | "repeated" => pure .repeated
  | o => throw s!"unknown tool outcome {o}"

def callJson (c : ToolCall) : Json := Json.mkObj [("id", c.id), ("tool", c.tool), ("args", c.args)]

def callOfJson (c : Json) : Except String ToolCall := do
  pure ⟨← (← c.getObjVal? "id").getNat?, ← (← c.getObjVal? "tool").getNat?, ← (← c.getObjVal? "args").getNat?⟩

open LungSpec.System in
def SEvent.toJson : SEvent → Json
  | .deliver ch e => Json.mkObj [("k", "deliver"), ("ch", nameOf channels ch), ("s", e.sender), ("p", Payload.toJson e.payload)]
  | .llmReply t u cs tr => Json.mkObj [("k", "llm_reply"), ("t", Payload.toJson t), ("u", u), ("trunc", tr),
      ("calls", Json.arr (cs.toArray.map callJson))]
  | .llmFailed f => Json.mkObj [("k", "llm_failed"), ("f", Completion.toJson (.failed f))]
  | .toolDone r h n => Json.mkObj [("k", "tool_done"), ("id", r.callId), ("r", outcomeJson r.outcome), ("h", h), ("sz", n)]
  | .memoryReply k h n => Json.mkObj [("k", "memory_reply"), ("key", k), ("h", h), ("sz", n)]
  | .tick now => Json.mkObj [("k", "tick"), ("now", now)]
  | .gateDone pass h n => Json.mkObj [("k", "gate_done"), ("pass", pass), ("h", h), ("sz", n)]
  | .cancel => Json.mkObj [("k", "cancel")]

open LungSpec.System in
def SEvent.ofJson (j : Json) : Except String SEvent := do
  let nat (k : String) : Except String Nat := do (← j.getObjVal? k).getNat?
  match (← (← j.getObjVal? "k").getStr?) with
  | "deliver" => pure (.deliver (← ofName "channel" channels (← (← j.getObjVal? "ch").getStr?)) ⟨← nat "s", ← Payload.ofJson (← j.getObjVal? "p")⟩)
  | "llm_reply" =>
    let cs ← (← (← j.getObjVal? "calls").getArr?).toList.mapM callOfJson
    pure (.llmReply (← Payload.ofJson (← j.getObjVal? "t")) (← nat "u") cs (← (← j.getObjVal? "trunc").getBool?))
  | "llm_failed" =>
    match (← Completion.ofJson (← j.getObjVal? "f")) with
    | .failed f => pure (.llmFailed f)
    | .reply .. => throw "llm_failed record holds a reply"
  | "tool_done" => pure (.toolDone ⟨← nat "id", ← outcomeOfJson (← j.getObjVal? "r")⟩ (← nat "h") (← nat "sz"))
  | "memory_reply" => pure (.memoryReply (← nat "key") (← nat "h") (← nat "sz"))
  | "tick" => pure (.tick (← nat "now"))
  | "gate_done" => pure (.gateDone (← (← j.getObjVal? "pass").getBool?) (← nat "h") (← nat "sz"))
  | "cancel" => pure .cancel
  | k => throw s!"unknown event kind {k}"

/-! ## Round trips -/

theorem failureKind_roundtrip (k : FailureKind) : ofName "failure kind" failureKinds (nameOf failureKinds k) = .ok k := by
  cases k <;> rfl

theorem providerClass_roundtrip (c : ProviderClass) : ofName "provider class" providerClasses (nameOf providerClasses c) = .ok c := by
  cases c <;> rfl

theorem channel_roundtrip (c : System.Channel) : ofName "channel" channels (nameOf channels c) = .ok c := by
  cases c <;> rfl

theorem payload_roundtrip (p : Payload) : Payload.ofJson (Payload.toJson p) = .ok p := by
  cases p with
  | ref h s => rfl
  | failure k => simp only [Payload.toJson, Payload.ofJson]; exact (by
      show (do pure (Payload.failure (← ofName "failure kind" failureKinds (nameOf failureKinds k)))) = _
      rw [failureKind_roundtrip]; rfl)

theorem completion_failed_roundtrip (f : ProviderFailure) : Completion.ofJson (Completion.toJson (.failed f)) = .ok (.failed f) := by
  obtain ⟨c, r⟩ := f
  cases c <;> cases r <;> rfl

theorem outcome_roundtrip (o : ToolOutcome) : outcomeOfJson (outcomeJson o) = .ok o := by
  cases o <;> rfl

theorem call_roundtrip (c : ToolCall) : callOfJson (callJson c) = .ok c := rfl

theorem calls_roundtrip (cs : List ToolCall) : (cs.toArray.map callJson).toList.mapM callOfJson = .ok cs := by
  rw [Array.toList_map, List.toList_toArray]
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [List.map_cons, List.mapM_cons, call_roundtrip, ih]; rfl

open LungSpec.System in
/-- **The journal returns the events it was given**: reading what the codec wrote gives back the event, for every event of the machine. This is
the premise of `recover_eq`, now a theorem instead of a conformance test. -/
theorem sevent_roundtrip (e : SEvent) : SEvent.ofJson (SEvent.toJson e) = .ok e := by
  cases e with
  | deliver ch env =>
    obtain ⟨s, p⟩ := env
    have h1 : ∀ c : Channel, ofName "channel" channels (nameOf channels c) = .ok c → SEvent.ofJson (SEvent.toJson (.deliver c ⟨s, p⟩)) =
        (Payload.ofJson (Payload.toJson p)).bind (fun p' => pure (.deliver c ⟨s, p'⟩)) := by
      intro c hc
      simp only [SEvent.toJson, SEvent.ofJson]
      cases c <;> rfl
    rw [h1 ch (channel_roundtrip ch), payload_roundtrip]; rfl
  | llmReply t u cs tr =>
    have h1 : SEvent.ofJson (SEvent.toJson (.llmReply t u cs tr)) =
        ((cs.toArray.map callJson).toList.mapM callOfJson).bind (fun cs' => (Payload.ofJson (Payload.toJson t)).bind fun t' => pure (.llmReply t' u cs' tr)) := by
      cases tr <;> rfl
    rw [h1, calls_roundtrip, payload_roundtrip]; rfl
  | llmFailed f =>
    have h1 : SEvent.ofJson (SEvent.toJson (.llmFailed f)) = (Completion.ofJson (Completion.toJson (.failed f))).bind
        (fun | .failed f' => pure (.llmFailed f') | .reply .. => throw "llm_failed record holds a reply") := rfl
    rw [h1, completion_failed_roundtrip]; rfl
  | toolDone r h n =>
    obtain ⟨id, o⟩ := r
    have h1 : SEvent.ofJson (SEvent.toJson (.toolDone ⟨id, o⟩ h n)) = (outcomeOfJson (outcomeJson o)).bind (fun o' => pure (.toolDone ⟨id, o'⟩ h n)) := rfl
    rw [h1, outcome_roundtrip]; rfl
  | memoryReply k h n => rfl
  | gateDone pass h n => cases pass <;> rfl
  | tick now => rfl
  | cancel => rfl

/-! ## The journal's records -/

/-- A journal record: an input event, a text of the out-of-line store, the run's limits, or a record of the agent's own queue. -/
inductive Entry where
  | ev (e : System.SEvent) (src : Option String := none)   -- `src`: the inbox item this event admits (recorded with it, atomically)
  | put (h : Nat) (text : String)
  | header (text : String)             -- the run's limits, written first (a replay needs the profile it ran under)
  | record (kind : String) (json : String)   -- a record of the agent's own queue (a task, an ask): the last one for an id wins on replay

def Entry.toJson : Entry → Json
  | .ev e src => Json.mkObj (([("k", Json.str "ev"), ("e", SEvent.toJson e)] : List (String × Json)) ++ (match src with | some i => [("src", Json.str i)] | none => []))
  | .put h t => Json.mkObj [("k", "put"), ("h", h), ("t", t)]
  | .header t => Json.mkObj [("k", "meta"), ("t", t)]
  | .record kind j => Json.mkObj [("k", "rec"), ("kind", kind), ("j", j)]

def Entry.ofJson (j : Json) : Except String Entry := do
  match (← (← j.getObjVal? "k").getStr?) with
  | "ev" => pure (.ev (← SEvent.ofJson (← j.getObjVal? "e")) ((j.getObjVal? "src").toOption.bind (·.getStr?.toOption)))
  | "put" => pure (.put (← (← j.getObjVal? "h").getNat?) (← (← j.getObjVal? "t").getStr?))
  | "meta" => pure (.header (← (← j.getObjVal? "t").getStr?))
  | "rec" => pure (.record (← (← j.getObjVal? "kind").getStr?) (← (← j.getObjVal? "j").getStr?))
  | k => throw s!"unknown journal record kind {k}"

/-- **Every journal record reads back as written.** With `sevent_roundtrip` this is what recovery rests on. -/
theorem entry_roundtrip (e : Entry) : Entry.ofJson (Entry.toJson e) = .ok e := by
  cases e with
  | ev ev src =>
    have h1 : ∀ s : Option String, Entry.ofJson (Entry.toJson (.ev ev s)) = (SEvent.ofJson (SEvent.toJson ev)).bind (fun e' => pure (.ev e' s)) := by
      intro s; cases s <;> rfl
    rw [h1, sevent_roundtrip]; rfl
  | put h t => rfl
  | header t => rfl
  | record k j => rfl

/-- **Schema evolution fails closed**: a record of a kind this reader does not know is refused, never guessed at or skipped (a journal written by
a newer version is not silently misread by an older one). -/
theorem entry_unknown_kind_refused (j : Json) (k : String) (hk : j.getObjVal? "k" = .ok (Json.str k))
    (h : k ≠ "ev" ∧ k ≠ "put" ∧ k ≠ "meta" ∧ k ≠ "rec") : ∃ m, Entry.ofJson j = .error m := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨s!"unknown journal record kind {k}", ?_⟩
  simp only [Entry.ofJson, hk, Json.getStr?, bind, Except.bind, pure, Except.pure]
  rfl

theorem sevent_unknown_kind_refused (j : Json) (k : String) (hk : j.getObjVal? "k" = .ok (Json.str k))
    (h : k ≠ "deliver" ∧ k ≠ "llm_reply" ∧ k ≠ "llm_failed" ∧ k ≠ "tool_done" ∧ k ≠ "memory_reply" ∧ k ≠ "tick" ∧ k ≠ "gate_done" ∧ k ≠ "cancel") :
    ∃ m, SEvent.ofJson j = .error m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨s!"unknown event kind {k}", ?_⟩
  simp only [SEvent.ofJson, hk, Json.getStr?, bind, Except.bind, pure, Except.pure]
  rfl

end LungSpec
