import LeanJson.Compat
import LungSpec.System
/-! # The journal's codec for the machine's events, with its round-trip theorem

What the journal writes for each input event of the machine, and how it reads it back. This used to be driver code (a handler under a conformance
suite); it is the spec now, because **recovery is only as good as the codec**: `recover_eq` assumes the journal returns the events it was given.
`sevent_roundtrip` proves it, at the level of JSON values (turning a JSON value into bytes and back is Lean's library, the toolchain).

The wire format is unchanged from the driver's: existing journals read the same. -/
open LeanJson.Compat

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

private theorem mkObj_get_none (l : List (String × Json)) (k : String)
    (hne : ∀ p ∈ l, p.1 ≠ k) : (SMap.ofList l).get? k = none := by
  have go : ∀ (m : SMap Json) (rest : List (String × Json)),
      m.get? k = none → (∀ p ∈ rest, p.1 ≠ k) →
      (rest.foldl (fun acc p => acc.insert p.1 p.2) m).get? k = none := by
    intro m rest hm hne'
    induction rest generalizing m with
    | nil => exact hm
    | cons p t ih =>
      rw [List.foldl_cons]
      apply ih
      · change SMap.lookup k (SMap.insertEntry p.1 p.2 m.entries) = none
        rw [lookup_insertEntry_ne (Ne.symm (hne' p (List.mem_cons_self ..)))]
        exact hm
      · intro q hq; exact hne' q (List.mem_cons_of_mem _ hq)
  exact go SMap.empty l rfl hne

private theorem getNat_fromNat (n : Nat) : (Json.num (JsonNumber.fromNat n)).getNat? = .ok n := rfl

theorem failureKind_roundtrip (k : FailureKind) : ofName "failure kind" failureKinds (nameOf failureKinds k) = .ok k := by
  cases k <;> rfl

theorem providerClass_roundtrip (c : ProviderClass) : ofName "provider class" providerClasses (nameOf providerClasses c) = .ok c := by
  cases c <;> rfl

theorem channel_roundtrip (c : System.Channel) : ofName "channel" channels (nameOf channels c) = .ok c := by
  cases c <;> rfl

theorem payload_roundtrip (p : Payload) : Payload.ofJson (Payload.toJson p) = .ok p := by
  cases p with
  | ref h s =>
    have h0 : (Payload.toJson (.ref h s)).getObjVal? "ref" = .ok (h : Json) :=
      mkObj_get_compat _ ["ref", "size"] rfl (by decide) (by simp)
    have h1 : (Payload.toJson (.ref h s)).getObjVal? "size" = .ok (s : Json) :=
      mkObj_get_compat _ ["ref", "size"] rfl (by decide) (by simp)
    simp [Payload.ofJson, h0, h1, getNat_fromNat, bind, Except.bind, pure, Except.pure]
  | failure k =>
    have h0 : (Payload.toJson (.failure k)).getObjVal? "ref" = .error "property not found: ref" := rfl
    have h1 : (Payload.toJson (.failure k)).getObjVal? "failure" = .ok (Json.str (nameOf failureKinds k)) :=
      mkObj_get_compat _ ["failure"] rfl (by decide) (by simp)
    simp [Payload.ofJson, h0, h1, Json.getStr?, failureKind_roundtrip, bind, Except.bind, pure, Except.pure]

theorem completion_failed_roundtrip (f : ProviderFailure) : Completion.ofJson (Completion.toJson (.failed f)) = .ok (.failed f) := by
  obtain ⟨c, r⟩ := f
  cases r with
  | none =>
    have h0 : (Completion.toJson (.failed ⟨c, none⟩)).getObjVal? "reply" = .error "property not found: reply" := by
      cases c <;> rfl
    have h1 : (Completion.toJson (.failed ⟨c, none⟩)).getObjVal? "failed" =
        .ok (Json.mkObj [("cls", (nameOf providerClasses c : Json)), ("retry_after_ms", Json.null)]) :=
      mkObj_get_compat _ ["failed"] rfl (by decide) (by simp)
    have hcls : (Json.mkObj [("cls", (nameOf providerClasses c : Json)), ("retry_after_ms", Json.null)]).getObjVal? "cls" =
        .ok (Json.str (nameOf providerClasses c)) :=
      mkObj_get_compat _ ["cls", "retry_after_ms"] rfl (by decide) (by simp)
    have hra : (Json.mkObj [("cls", (nameOf providerClasses c : Json)), ("retry_after_ms", Json.null)]).getObjVal? "retry_after_ms" =
        .ok Json.null :=
      mkObj_get_compat _ ["cls", "retry_after_ms"] rfl (by decide) (by simp)
    simp [Completion.ofJson, h0, h1, hcls, hra, Json.getStr?, providerClass_roundtrip, bind, Except.bind, pure, Except.pure]
  | some n =>
    have h0 : (Completion.toJson (.failed ⟨c, some n⟩)).getObjVal? "reply" = .error "property not found: reply" := by
      cases c <;> rfl
    have h1 : (Completion.toJson (.failed ⟨c, some n⟩)).getObjVal? "failed" =
        .ok (Json.mkObj [("cls", (nameOf providerClasses c : Json)), ("retry_after_ms", Json.num n)]) :=
      mkObj_get_compat _ ["failed"] rfl (by decide) (by simp)
    have hcls : (Json.mkObj [("cls", (nameOf providerClasses c : Json)), ("retry_after_ms", Json.num n)]).getObjVal? "cls" =
        .ok (Json.str (nameOf providerClasses c)) :=
      mkObj_get_compat _ ["cls", "retry_after_ms"] rfl (by decide) (by simp)
    have hra : (Json.mkObj [("cls", (nameOf providerClasses c : Json)), ("retry_after_ms", Json.num n)]).getObjVal? "retry_after_ms" =
        .ok (Json.num n) :=
      mkObj_get_compat _ ["cls", "retry_after_ms"] rfl (by decide) (by simp)
    simp [Completion.ofJson, h0, h1, hcls, hra, Json.getStr?, getNat_fromNat, providerClass_roundtrip, bind, Except.bind, pure, Except.pure]
    rfl

theorem outcome_roundtrip (o : ToolOutcome) : outcomeOfJson (outcomeJson o) = .ok o := by
  cases o <;> simp +decide [outcomeJson, outcomeOfJson, Json.mkObj, Json.getObjVal?, SMap.ofList, SMap.insert, SMap.insertEntry, SMap.empty, SMap.get?, SMap.lookup, Json.getStr?, getNat_fromNat, bind, Except.bind, pure, Except.pure]

theorem call_roundtrip (c : ToolCall) : callOfJson (callJson c) = .ok c := by
  have h0 : (callJson c).getObjVal? "id" = .ok (c.id : Json) := mkObj_get_compat _ ["id", "tool", "args"] rfl (by decide) (by simp)
  have h1 : (callJson c).getObjVal? "tool" = .ok (c.tool : Json) := mkObj_get_compat _ ["id", "tool", "args"] rfl (by decide) (by simp)
  have h2 : (callJson c).getObjVal? "args" = .ok (c.args : Json) := mkObj_get_compat _ ["id", "tool", "args"] rfl (by decide) (by simp)
  simp [callOfJson, h0, h1, h2, getNat_fromNat, bind, Except.bind, pure, Except.pure]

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
    have hk : (SEvent.toJson (.deliver ch ⟨s, p⟩)).getObjVal? "k" = .ok (Json.str "deliver") :=
      mkObj_get_compat _ ["k", "ch", "s", "p"] rfl (by decide) (by simp)
    have hch : (SEvent.toJson (.deliver ch ⟨s, p⟩)).getObjVal? "ch" = .ok (Json.str (nameOf channels ch)) :=
      mkObj_get_compat _ ["k", "ch", "s", "p"] rfl (by decide) (by simp)
    have hs : (SEvent.toJson (.deliver ch ⟨s, p⟩)).getObjVal? "s" = .ok (s : Json) :=
      mkObj_get_compat _ ["k", "ch", "s", "p"] rfl (by decide) (by simp)
    have hp : (SEvent.toJson (.deliver ch ⟨s, p⟩)).getObjVal? "p" = .ok (Payload.toJson p) :=
      mkObj_get_compat _ ["k", "ch", "s", "p"] rfl (by decide) (by simp)
    simp [SEvent.ofJson, hk, hch, hs, hp, Json.getStr?, getNat_fromNat, channel_roundtrip, payload_roundtrip, bind, Except.bind, pure, Except.pure]
  | llmReply t u cs tr =>
    have hk : (SEvent.toJson (.llmReply t u cs tr)).getObjVal? "k" = .ok (Json.str "llm_reply") :=
      mkObj_get_compat _ ["k", "t", "u", "trunc", "calls"] rfl (by decide) (by simp)
    have ht : (SEvent.toJson (.llmReply t u cs tr)).getObjVal? "t" = .ok (Payload.toJson t) :=
      mkObj_get_compat _ ["k", "t", "u", "trunc", "calls"] rfl (by decide) (by simp)
    have hu : (SEvent.toJson (.llmReply t u cs tr)).getObjVal? "u" = .ok (u : Json) :=
      mkObj_get_compat _ ["k", "t", "u", "trunc", "calls"] rfl (by decide) (by simp)
    have htr : (SEvent.toJson (.llmReply t u cs tr)).getObjVal? "trunc" = .ok (Json.bool tr) :=
      mkObj_get_compat _ ["k", "t", "u", "trunc", "calls"] rfl (by decide) (by simp)
    have hcs : (SEvent.toJson (.llmReply t u cs tr)).getObjVal? "calls" = .ok (Json.arr (cs.toArray.map callJson)) :=
      mkObj_get_compat _ ["k", "t", "u", "trunc", "calls"] rfl (by decide) (by simp)
    have hcalls : List.mapM (callOfJson ∘ callJson) cs = .ok cs := by
      have h := calls_roundtrip cs
      rwa [Array.toList_map, List.toList_toArray, List.mapM_map] at h
    simp [SEvent.ofJson, hk, ht, hu, htr, hcs, Json.getStr?, getNat_fromNat, Json.getBool?, Json.getArr?, payload_roundtrip, hcalls, bind, Except.bind, pure, Except.pure]
  | llmFailed f =>
    have hk : (SEvent.toJson (.llmFailed f)).getObjVal? "k" = .ok (Json.str "llm_failed") :=
      mkObj_get_compat _ ["k", "f"] rfl (by decide) (by simp)
    have hf : (SEvent.toJson (.llmFailed f)).getObjVal? "f" = .ok (Completion.toJson (.failed f)) :=
      mkObj_get_compat _ ["k", "f"] rfl (by decide) (by simp)
    simp [SEvent.ofJson, hk, hf, Json.getStr?, completion_failed_roundtrip, bind, Except.bind, pure, Except.pure]
  | toolDone r h n =>
    obtain ⟨id, o⟩ := r
    have hk : (SEvent.toJson (.toolDone ⟨id, o⟩ h n)).getObjVal? "k" = .ok (Json.str "tool_done") :=
      mkObj_get_compat _ ["k", "id", "r", "h", "sz"] rfl (by decide) (by simp)
    have hid : (SEvent.toJson (.toolDone ⟨id, o⟩ h n)).getObjVal? "id" = .ok (id : Json) :=
      mkObj_get_compat _ ["k", "id", "r", "h", "sz"] rfl (by decide) (by simp)
    have hr : (SEvent.toJson (.toolDone ⟨id, o⟩ h n)).getObjVal? "r" = .ok (outcomeJson o) :=
      mkObj_get_compat _ ["k", "id", "r", "h", "sz"] rfl (by decide) (by simp)
    have hh : (SEvent.toJson (.toolDone ⟨id, o⟩ h n)).getObjVal? "h" = .ok (h : Json) :=
      mkObj_get_compat _ ["k", "id", "r", "h", "sz"] rfl (by decide) (by simp)
    have hsz : (SEvent.toJson (.toolDone ⟨id, o⟩ h n)).getObjVal? "sz" = .ok (n : Json) :=
      mkObj_get_compat _ ["k", "id", "r", "h", "sz"] rfl (by decide) (by simp)
    simp [SEvent.ofJson, hk, hid, hr, hh, hsz, Json.getStr?, getNat_fromNat, outcome_roundtrip, bind, Except.bind, pure, Except.pure]
  | memoryReply k h n =>
    have hk : (SEvent.toJson (.memoryReply k h n)).getObjVal? "k" = .ok (Json.str "memory_reply") :=
      mkObj_get_compat _ ["k", "key", "h", "sz"] rfl (by decide) (by simp)
    have hkey : (SEvent.toJson (.memoryReply k h n)).getObjVal? "key" = .ok (k : Json) :=
      mkObj_get_compat _ ["k", "key", "h", "sz"] rfl (by decide) (by simp)
    have hh : (SEvent.toJson (.memoryReply k h n)).getObjVal? "h" = .ok (h : Json) :=
      mkObj_get_compat _ ["k", "key", "h", "sz"] rfl (by decide) (by simp)
    have hsz : (SEvent.toJson (.memoryReply k h n)).getObjVal? "sz" = .ok (n : Json) :=
      mkObj_get_compat _ ["k", "key", "h", "sz"] rfl (by decide) (by simp)
    simp [SEvent.ofJson, hk, hkey, hh, hsz, Json.getStr?, getNat_fromNat, bind, Except.bind, pure, Except.pure]
  | gateDone pass h n =>
    have hk : (SEvent.toJson (.gateDone pass h n)).getObjVal? "k" = .ok (Json.str "gate_done") :=
      mkObj_get_compat _ ["k", "pass", "h", "sz"] rfl (by decide) (by simp)
    have hp : (SEvent.toJson (.gateDone pass h n)).getObjVal? "pass" = .ok (Json.bool pass) :=
      mkObj_get_compat _ ["k", "pass", "h", "sz"] rfl (by decide) (by simp)
    have hh : (SEvent.toJson (.gateDone pass h n)).getObjVal? "h" = .ok (h : Json) :=
      mkObj_get_compat _ ["k", "pass", "h", "sz"] rfl (by decide) (by simp)
    have hsz : (SEvent.toJson (.gateDone pass h n)).getObjVal? "sz" = .ok (n : Json) :=
      mkObj_get_compat _ ["k", "pass", "h", "sz"] rfl (by decide) (by simp)
    simp [SEvent.ofJson, hk, hp, hh, hsz, Json.getStr?, getNat_fromNat, Json.getBool?, bind, Except.bind, pure, Except.pure]
  | tick now =>
    have hk : (SEvent.toJson (.tick now)).getObjVal? "k" = .ok (Json.str "tick") :=
      mkObj_get_compat _ ["k", "now"] rfl (by decide) (by simp)
    have hn : (SEvent.toJson (.tick now)).getObjVal? "now" = .ok (now : Json) :=
      mkObj_get_compat _ ["k", "now"] rfl (by decide) (by simp)
    simp [SEvent.ofJson, hk, hn, Json.getStr?, getNat_fromNat, bind, Except.bind, pure, Except.pure]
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
    cases src with
    | none =>
      have hk : (Entry.toJson (.ev ev none)).getObjVal? "k" = .ok (Json.str "ev") :=
        mkObj_get_compat _ ["k", "e"] rfl (by decide) (by simp)
      have he : (Entry.toJson (.ev ev none)).getObjVal? "e" = .ok (SEvent.toJson ev) :=
        mkObj_get_compat _ ["k", "e"] rfl (by decide) (by simp)
      have hsrc : (Entry.toJson (.ev ev none)).getObjVal? "src" = .error "property not found: src" := by
        have hnone := mkObj_get_none [("k", Json.str "ev"), ("e", SEvent.toJson ev)] "src" (by
          intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> simp)
        change (match (SMap.ofList [("k", Json.str "ev"), ("e", SEvent.toJson ev)]).get? "src" with
          | some v => pure v | none => throw s!"property not found: src") = Except.error "property not found: src"
        rw [hnone]; rfl
      simp [Entry.ofJson, hk, he, hsrc, Json.getStr?, sevent_roundtrip, Except.toOption, bind, Except.bind, pure, Except.pure]
    | some s =>
      have hk : (Entry.toJson (.ev ev (some s))).getObjVal? "k" = .ok (Json.str "ev") :=
        mkObj_get_compat _ ["k", "e", "src"] rfl (by decide) (by simp)
      have he : (Entry.toJson (.ev ev (some s))).getObjVal? "e" = .ok (SEvent.toJson ev) :=
        mkObj_get_compat _ ["k", "e", "src"] rfl (by decide) (by simp)
      have hsrc : (Entry.toJson (.ev ev (some s))).getObjVal? "src" = .ok (Json.str s) :=
        mkObj_get_compat _ ["k", "e", "src"] rfl (by decide) (by simp)
      simp [Entry.ofJson, hk, he, hsrc, Json.getStr?, sevent_roundtrip, Except.toOption, bind, Except.bind, pure, Except.pure]
  | put h t =>
    have hk : (Entry.toJson (.put h t)).getObjVal? "k" = .ok (Json.str "put") :=
      mkObj_get_compat _ ["k", "h", "t"] rfl (by decide) (by simp)
    have hh : (Entry.toJson (.put h t)).getObjVal? "h" = .ok (h : Json) :=
      mkObj_get_compat _ ["k", "h", "t"] rfl (by decide) (by simp)
    have ht : (Entry.toJson (.put h t)).getObjVal? "t" = .ok (Json.str t) :=
      mkObj_get_compat _ ["k", "h", "t"] rfl (by decide) (by simp)
    simp [Entry.ofJson, hk, hh, ht, Json.getStr?, getNat_fromNat, bind, Except.bind, pure, Except.pure]
  | header t =>
    have hk : (Entry.toJson (.header t)).getObjVal? "k" = .ok (Json.str "meta") :=
      mkObj_get_compat _ ["k", "t"] rfl (by decide) (by simp)
    have ht : (Entry.toJson (.header t)).getObjVal? "t" = .ok (Json.str t) :=
      mkObj_get_compat _ ["k", "t"] rfl (by decide) (by simp)
    simp [Entry.ofJson, hk, ht, Json.getStr?, bind, Except.bind, pure, Except.pure]
  | record k j =>
    have hk : (Entry.toJson (.record k j)).getObjVal? "k" = .ok (Json.str "rec") :=
      mkObj_get_compat _ ["k", "kind", "j"] rfl (by decide) (by simp)
    have hkind : (Entry.toJson (.record k j)).getObjVal? "kind" = .ok (Json.str k) :=
      mkObj_get_compat _ ["k", "kind", "j"] rfl (by decide) (by simp)
    have hj : (Entry.toJson (.record k j)).getObjVal? "j" = .ok (Json.str j) :=
      mkObj_get_compat _ ["k", "kind", "j"] rfl (by decide) (by simp)
    simp [Entry.ofJson, hk, hkind, hj, Json.getStr?, bind, Except.bind, pure, Except.pure]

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

/-! ## Non-vacuity witnesses -/

/-- Non-vacuity for `lookup_insertEntry_ne`, `mkObj_get_compat`, `mkObj_get_none`, and `getNat_fromNat`:
distinct-key lookup skips unrelated inserts, `mkObj` retrieves present keys and misses absent keys, and `getNat?` decodes `fromNat`. -/
example :
    SMap.lookup "a" (SMap.insertEntry "b" (1 : Nat) [("a", 2)]) = SMap.lookup "a" [("a", 2)] ∧
    (Json.mkObj [("k", Json.str "ev"), ("n", (7 : Json))]).getObjVal? "k" = .ok (Json.str "ev") ∧
    (SMap.ofList [("k", Json.str "ev")]).get? "src" = none ∧
    (Json.num (JsonNumber.fromNat 7)).getNat? = .ok 7 := by
  refine ⟨lookup_insertEntry_ne (by decide) [("a", 2)],
    mkObj_get_compat _ ["k", "n"] rfl (by decide) (by simp),
    mkObj_get_none [("k", Json.str "ev")] "src" (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; decide),
    getNat_fromNat 7⟩

/-- Non-vacuity for `failureKind_roundtrip`, `providerClass_roundtrip`, `channel_roundtrip`, `payload_roundtrip`,
`completion_failed_roundtrip`, `outcome_roundtrip`, `call_roundtrip`, and `calls_roundtrip`. -/
example :
    ofName "failure kind" failureKinds (nameOf failureKinds .overflow) = .ok .overflow ∧
    ofName "provider class" providerClasses (nameOf providerClasses .rateLimit) = .ok .rateLimit ∧
    ofName "channel" channels (nameOf channels .owner) = .ok .owner ∧
    Payload.ofJson (Payload.toJson (.ref 3 12)) = .ok (.ref 3 12) ∧
    Payload.ofJson (Payload.toJson (.failure .config)) = .ok (.failure .config) ∧
    Completion.ofJson (Completion.toJson (.failed ⟨.timeout, some 500⟩)) = .ok (.failed ⟨.timeout, some 500⟩) ∧
    outcomeOfJson (outcomeJson (.ok 4)) = .ok (.ok 4) ∧
    callOfJson (callJson ⟨1, 2, 3⟩) = .ok ⟨1, 2, 3⟩ ∧
    (([⟨1, 2, 3⟩] : List ToolCall).toArray.map callJson).toList.mapM callOfJson = .ok [⟨1, 2, 3⟩] :=
  ⟨failureKind_roundtrip .overflow, providerClass_roundtrip .rateLimit, channel_roundtrip .owner,
    payload_roundtrip (.ref 3 12), payload_roundtrip (.failure .config),
    completion_failed_roundtrip ⟨.timeout, some 500⟩, outcome_roundtrip (.ok 4),
    call_roundtrip ⟨1, 2, 3⟩, calls_roundtrip [⟨1, 2, 3⟩]⟩

/-- Non-vacuity for `sevent_roundtrip` and `entry_roundtrip` across representative constructors. -/
example :
    SEvent.ofJson (SEvent.toJson (.deliver .owner ⟨1, .ref 2 3⟩)) = .ok (.deliver .owner ⟨1, .ref 2 3⟩) ∧
    SEvent.ofJson (SEvent.toJson (.llmReply (.ref 4 5) 10 [⟨1, 2, 3⟩] false)) =
      .ok (.llmReply (.ref 4 5) 10 [⟨1, 2, 3⟩] false) ∧
    SEvent.ofJson (SEvent.toJson .cancel) = .ok .cancel ∧
    Entry.ofJson (Entry.toJson (.ev .cancel (some "inbox-1"))) = .ok (.ev .cancel (some "inbox-1")) ∧
    Entry.ofJson (Entry.toJson (.put 9 "hello")) = .ok (.put 9 "hello") :=
  ⟨sevent_roundtrip _, sevent_roundtrip _, sevent_roundtrip _, entry_roundtrip _, entry_roundtrip _⟩

/-- Non-vacuity for `entry_unknown_kind_refused`: a JSON object with `"k": "future"` satisfies the hypotheses
and `Entry.ofJson` returns `.error`. -/
example :
    (Json.mkObj [("k", Json.str "future")]).getObjVal? "k" = .ok (Json.str "future") ∧
    ("future" ≠ "ev" ∧ "future" ≠ "put" ∧ "future" ≠ "meta" ∧ "future" ≠ "rec") ∧
    ∃ m, Entry.ofJson (Json.mkObj [("k", Json.str "future")]) = .error m := by
  have hk : (Json.mkObj [("k", Json.str "future")]).getObjVal? "k" = .ok (Json.str "future") :=
    mkObj_get_compat _ ["k"] rfl (by decide) (by simp)
  have hne : "future" ≠ "ev" ∧ "future" ≠ "put" ∧ "future" ≠ "meta" ∧ "future" ≠ "rec" := by decide
  exact ⟨hk, hne, entry_unknown_kind_refused _ "future" hk hne⟩

/-- Non-vacuity for `sevent_unknown_kind_refused`: a JSON object with `"k": "future"` satisfies the hypotheses
and `SEvent.ofJson` returns `.error`. -/
example :
    (Json.mkObj [("k", Json.str "future")]).getObjVal? "k" = .ok (Json.str "future") ∧
    ("future" ≠ "deliver" ∧ "future" ≠ "llm_reply" ∧ "future" ≠ "llm_failed" ∧
     "future" ≠ "tool_done" ∧ "future" ≠ "memory_reply" ∧ "future" ≠ "tick" ∧
     "future" ≠ "gate_done" ∧ "future" ≠ "cancel") ∧
    ∃ m, SEvent.ofJson (Json.mkObj [("k", Json.str "future")]) = .error m := by
  have hk : (Json.mkObj [("k", Json.str "future")]).getObjVal? "k" = .ok (Json.str "future") :=
    mkObj_get_compat _ ["k"] rfl (by decide) (by simp)
  have hne : "future" ≠ "deliver" ∧ "future" ≠ "llm_reply" ∧ "future" ≠ "llm_failed" ∧
      "future" ≠ "tool_done" ∧ "future" ≠ "memory_reply" ∧ "future" ≠ "tick" ∧
      "future" ≠ "gate_done" ∧ "future" ≠ "cancel" := by decide
  exact ⟨hk, hne, sevent_unknown_kind_refused _ "future" hk hne⟩

end LungSpec
