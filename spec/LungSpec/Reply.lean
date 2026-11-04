import LungSpec.Stored
import LungSpec.RoleGuard
import LungSpec.Turn
/-! # What the model-call handler decides about a request and its reply (glue inventory row 12)

`Lung.Interp.callModel` (impl/Lung/ModelCall.lean) used to decide, in the middle of its I/O, four things about one model call. They are decided here,
as pure total functions, and the handler only performs the call and stores texts:

* **The request's shape**, from the request the machine issued (`LlmReq`): whether tools are offered (`toolsOff`), and which closing message the model is
  shown (`requestTail`): the last-call instruction on the final call, the compaction prompt on a handoff. The provider's request body is a boundary;
  which of the two shapes to ask for is not.
* **What of the reply counts**: a final or handoff reply carries no tool call, whatever the provider put in it (`admitCalls`); a handoff note is cut to its
  bound (`replyText`, `noteCap`); a reply the provider cut off (`finish_reason` `length`) on an ordinary turn is `cutOff`.
* **The machine's calls** (`replyCalls`): the call ids are the machine's own (`base + i`, distinct); the tool is the number of the port's name in the role's
  tool list (0 = no such tool); and a call whose arguments do not parse or do not fit the tool's schema, or whose tool does not exist, has arguments
  handle `0`, which the machine refuses as bad arguments.
* **The events** (`replyEvents`): a cut-off reply is the reply event marked truncated, preceded by a steer that tells the agent.

What is proved:

* `handoff_or_final_runs_no_tool`: the model is shown no tools, the reply's calls are dropped, it is never "cut off", and the machine then runs no tool
  (`empty_reply_runs_no_tool`: whatever the machine's state, a reply with no calls makes no `runTools` effect).
* `unfit_call_refused`: a call the handler marked with arguments handle `0`, or with tool `0`, is refused by the machine's own check (`Turn.refusal`) in
  every run's profile (`profileOf`), so it never runs: the handler's marking and the machine's refusal are one convention. `toolNumber_spec` and
  `replyCalls_ids` say the numbering is the first match and the ids are consecutive from `base`, hence distinct (what `batchOk` needs).
* `cutoff_never_finish`: the events of a cut-off reply, as the machine takes them, never end the run: a steer from the agent's commissioner is buffered
  ahead of the reply, so the reply is a turn that continues, and `cutoff_runs_no_tool` says none of its calls runs (all are refused as bad arguments).
  The steer must be admitted (its size within the agent's admission cap, `hsz`): the note is a constant of a few tokens (`cutOffNote`), and a profile
  whose cap is smaller than that has no way to be told, which this hypothesis makes visible.

What is not proved: that the provider honours `tools` off (a boundary: `admitCalls` drops what it returns anyway); that `finish_reason` is what the
provider says (the substrate parses it). -/
namespace LungSpec.Reply
open LungSpec LungSpec.System LungSpec.Stored
open LungSpec.RoleGuard (profileOf)

/-! ## The request -/

/-- No tool is offered on the last call nor on a compaction request. -/
def toolsOff (r : LlmReq) : Bool := r.final || r.handoff

/-- The instruction the model is shown on the final call. -/
def lastCallText : String := "This is your last call. Answer now in plain text from what you have; do not use a tool call."

/-- The message appended after the context, if any: the compaction prompt (the neutral summary or the agent's own handoff note, as the request says, with
the index of handles) on a handoff request; else the last-call instruction on the final call; else nothing. The prompts themselves are text the handler
supplies (`Lung.Llm`: their wording is the provider-facing boundary). -/
def requestTail (r : LlmReq) (summaryPrompt handoffPrompt index : String) : Option String :=
  if r.handoff then some ((if r.summary then summaryPrompt else handoffPrompt) ++ index)
  else if r.final then some lastCallText
  else none

/-! ## The reply -/

/-- The calls of a reply that count: none on the final call or a compaction request. -/
def admitCalls {α : Type} (r : LlmReq) (calls : Array α) : Array α := if toolsOff r then #[] else calls

/-- The longest a compaction note may be, in characters: three eighths of the window, less the instruction's three. -/
def noteCap (window : Nat) : Nat := 3 * (window / 8) - 3

/-- The text of a reply: a compaction note is cut to its bound; any other reply is as the model said it. -/
def replyText (r : LlmReq) (window : Nat) (content : String) : String :=
  if r.handoff then (content.take (noteCap window)).toString else content

/-- A reply the provider cut off at its output limit, on an ordinary turn (a final or handoff reply that is cut off is still a note or an answer). -/
def cutOff (r : LlmReq) (finish : Option String) : Bool := finish == some "length" && !r.handoff && !r.final

/-- What is stored for a reply: its text, or, when it made calls, the envelope that keeps them (`Stored`). -/
def storedText (text : String) (calls : Array Call) : String := if calls.isEmpty then text else encodeAssistant text calls

/-- The number of a tool, from its name: its place in the role's tool list counted from 1; 0 for a name the role does not have. -/
def toolNumber (names : List String) (name : String) : Nat :=
  match names.findIdx? (· == name) with
  | some i => i + 1
  | none => 0

/-- A call is stored with its arguments (and so may run) only when its tool exists, its arguments parse and they fit the tool's schema. -/
def argsOk (tool : Nat) (parsed fits : Bool) : Bool := decide (tool ≠ 0) && parsed && fits

/-- One of the reply's calls as the machine sees it: the machine's own id (`base + i`), the tool's number, and the handle of the stored arguments,
`0` when they are not stored (they did not fit, or the store refused them). -/
def mkCall (base i tool : Nat) (ok : Bool) (stored : Option Nat) : ToolCall :=
  ⟨base + i, tool, if ok then stored.getD 0 else 0⟩

/-- The calls of a reply, from what the handler found for each (its tool number, whether its arguments were `argsOk`, the handle they were stored under). -/
def replyCalls (base : Nat) (found : List (Nat × Bool × Option Nat)) : List ToolCall :=
  found.mapIdx fun i (t, ok, s) => mkCall base i t ok s

/-- The note the agent is told when its reply was cut off. -/
def cutOffNote : String :=
  "[your last reply was cut off by the provider's output limit, so no tool call in it was run. Continue in smaller steps.]"

/-- The events a reply becomes: the reply, and when it was cut off a steer ahead of it (from the owner, sender 1, as an inbox steer) naming the stored note. -/
def replyEvents (reply : SEvent) : Bool → Option Payload → List SEvent
  | true, some (.ref h n) => [.deliver .owner ⟨1, .ref h n⟩, reply]
  | _, _ => [reply]

/-! ## The theorems -/

theorem toolsOff_iff (r : LlmReq) : toolsOff r = true ↔ r.final = true ∨ r.handoff = true := by simp [toolsOff]

theorem requestTail_none (r : LlmReq) (a b c : String) : requestTail r a b c = none ↔ r.final = false ∧ r.handoff = false := by
  unfold requestTail
  by_cases h1 : r.handoff = true <;> by_cases h2 : r.final = true <;> simp [h1, h2]

theorem admitCalls_length {α : Type} (r : LlmReq) (cs : Array α) : (admitCalls r cs).size ≤ cs.size := by
  unfold admitCalls; split <;> simp

/-- With no call, nothing runs, in any state of the machine. -/
theorem empty_reply_runs_no_tool (p : Profile) (t : Turn) (x : Payload) (u : Nat) (trunc : Bool) :
    ∀ eff ∈ (turnStep p t (.llmReply x u [] trunc)).2, ∀ ts, eff ≠ SEffect.runTools ts := by
  intro eff heff ts hts
  subst hts
  have hn : toolTurn t [] = false := by simp [toolTurn]
  simp only [turnStep, hn, Bool.false_eq_true, ↓reduceIte] at heff
  split at heff
  · simp at heff
  · split at heff
    · simp at heff
    · simp [delegate] at heff
      obtain ⟨e, _, he⟩ := heff
      cases e <;> simp [liftEff] at he

/-- **A final or handoff request runs no tool.** The model is shown no tools, whatever it returns is dropped, it is not a cut-off, and the machine
then makes no tool run for the reply. -/
theorem handoff_or_final_runs_no_tool (r : LlmReq) (h : r.final = true ∨ r.handoff = true) {α : Type} (calls : Array α) (finish : Option String)
    (base : Nat) (found : α → Nat × Bool × Option Nat) (p : Profile) (t : Turn) (x : Payload) (u : Nat) (trunc : Bool) :
    toolsOff r = true ∧ admitCalls r calls = #[] ∧ cutOff r finish = false ∧
      replyCalls base ((admitCalls r calls).toList.map found) = [] ∧
      ∀ eff ∈ (turnStep p t (.llmReply x u (replyCalls base ((admitCalls r calls).toList.map found)) trunc)).2,
        ∀ ts, eff ≠ SEffect.runTools ts := by
  have ho : toolsOff r = true := (toolsOff_iff r).mpr h
  have ha : admitCalls r calls = #[] := by simp [admitCalls, ho]
  have hc : replyCalls base ((admitCalls r calls).toList.map found) = [] := by simp [ha, replyCalls]
  refine ⟨ho, ha, ?_, hc, ?_⟩
  · rcases h with h | h <;> simp [cutOff, h]
  · rw [hc]
    exact empty_reply_runs_no_tool p t x u trunc

/-! ### The numbering of tools, and the machine's refusal of what the handler marked -/

theorem toolNumber_zero_iff (names : List String) (n : String) : toolNumber names n = 0 ↔ n ∉ names := by
  unfold toolNumber
  split
  · rename_i i hi
    have := List.findIdx?_eq_some_iff_findIdx_eq.mp hi
    simp only [List.mem_iff_getElem?, not_exists]
    constructor
    · intro h; omega
    · intro h; exfalso; apply h i
      have hi' := (List.findIdx?_eq_some_iff_getElem.mp ‹_›)
      obtain ⟨h1, h2, _⟩ := hi'
      have h3 : names[i] = n := by simpa using h2
      rw [List.getElem?_eq_getElem h1, h3]
  · rename_i hn
    have := List.findIdx?_eq_none_iff.mp hn
    simp only [true_iff]
    intro hm
    have := this n hm
    simp at this

/-- The number of a tool is its place in the list, counted from 1 (the first of that name): `names[k]` is the tool numbered `k + 1`. -/
theorem toolNumber_get {names : List String} {n : String} {k : Nat} (h : toolNumber names n = k + 1) : names[k]? = some n := by
  unfold toolNumber at h
  split at h
  · rename_i i hi
    have hk : i = k := by omega
    subst hk
    obtain ⟨h1, h2, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    have h3 : names[i] = n := by simpa using h2
    rw [List.getElem?_eq_getElem h1, h3]
  · omega

theorem toolNumber_le (names : List String) (n : String) : toolNumber names n ≤ names.length := by
  unfold toolNumber
  split
  · rename_i i hi
    obtain ⟨h1, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    omega
  · omega

/-- **The machine's call ids are consecutive from `base`**, one per call found, so they are distinct (what a well-formed batch needs, `Turn.batchOk`). -/
theorem replyCalls_ids (base : Nat) (found : List (Nat × Bool × Option Nat)) :
    (replyCalls base found).map (·.id) = (List.range found.length).map (base + ·) := by
  unfold replyCalls
  apply List.ext_getElem <;> simp [mkCall]

theorem replyCalls_nodup (base : Nat) (found : List (Nat × Bool × Option Nat)) : ((replyCalls base found).map (·.id)).Nodup := by
  rw [replyCalls_ids]
  exact (List.nodup_range).map (f := (base + ·)) (fun a b h => by simp at h; omega)

theorem replyCalls_length (base : Nat) (found : List (Nat × Bool × Option Nat)) : (replyCalls base found).length = found.length := by
  simp [replyCalls]

/-- **A call the machine lets run was well marked.** In every run's profile (`profileOf`, `n` tools), a call that passes the machine's own check
(`Turn.refusal`) names one of the role's tools and has stored arguments (a non-zero handle). -/
theorem refusal_none_fits (w r a f b c n g : Nat) (hist : List (ToolName × Nat)) (ok : Bool) (call : ToolCall)
    (h : System.refusal (profileOf w r a f b c n g) hist ok call = none) : 1 ≤ call.tool ∧ call.tool ≤ n ∧ call.args ≠ 0 := by
  simp only [System.refusal, profileOf] at h
  split at h <;> try (simp at h; done)
  split at h <;> try (simp at h; done)
  by_cases hk : (decide (1 ≤ call.tool) && decide (call.tool ≤ n)) = true
  · have hk' : 1 ≤ call.tool ∧ call.tool ≤ n := by simpa using hk
    by_cases h2 : call.args = 0
    · simp [hk, h2] at h
    · exact ⟨hk'.1, hk'.2, h2⟩
  · have hk0 : (decide (1 ≤ call.tool) && decide (call.tool ≤ n)) = false := by simpa using hk
    simp [hk0] at h

/-- **What the handler marks, the machine refuses.** A call whose tool does not exist or whose arguments were not stored (`argsOk` false) is
refused in every profile, so it never runs: the handler's `0` and the machine's check are one convention. -/
theorem unfit_call_refused (w r a f b c n g : Nat) (hist : List (ToolName × Nat)) (ok : Bool) (base i tool : Nat) (stored : Option Nat)
    (aok : Bool) (hbad : aok = false ∨ tool = 0 ∨ n < tool) :
    System.refusal (profileOf w r a f b c n g) hist ok (mkCall base i tool aok stored) ≠ none := by
  intro h
  have := refusal_none_fits w r a f b c n g hist ok _ h
  obtain ⟨h1, h2, h3⟩ := this
  have h1' : 1 ≤ tool := h1
  have h2' : tool ≤ n := h2
  have h3' : (if aok = true then stored.getD 0 else 0) ≠ 0 := h3
  rcases hbad with hb | hb | hb
  · subst hb; simp at h3'
  · omega
  · omega

/-- A call with a tool the role has, found by name (`toolNumber`), is in range. -/
theorem toolNumber_in_range (names : List String) (n : String) (hn : n ∈ names) : 1 ≤ toolNumber names n ∧ toolNumber names n ≤ names.length := by
  refine ⟨?_, toolNumber_le names n⟩
  have : toolNumber names n ≠ 0 := fun h0 => (toolNumber_zero_iff names n).mp h0 hn
  omega

/-! ### The cut-off reply -/

/-- The events of a cut-off reply: a steer naming the stored note, then the reply, marked truncated. -/
theorem cutoff_events (reply : SEvent) (h n : Nat) : replyEvents reply true (some (.ref h n)) = [.deliver .owner ⟨1, .ref h n⟩, reply] := rfl

/-- A reply that was not cut off is the reply alone. -/
theorem uncut_events (reply : SEvent) (note : Option Payload) : replyEvents reply false note = [reply] := by
  cases note <;> rfl

/-- **A cut-off reply runs no tool**: the machine refuses every call of a truncated reply, as bad arguments. -/
theorem cutoff_runs_no_tool (p : Profile) (hist : List (ToolName × Nat)) (calls : List ToolCall) (call : ToolCall) :
    System.refusal p hist (batchOk calls true) call = some .badArgs := by
  simp [System.refusal, batchOk]

/-- An agent waiting on an ordinary model call: not cancelled, not the last call, not a compaction request. -/
def Awaiting (a : Agent) : Prop := a.phase = .awaitLlm ∧ a.cancelled = false ∧ a.req.final = false ∧ a.req.handoff = false

/-- A delivery to a waiting agent changes none of that (the input is buffered, or refused). -/
theorem deliver_awaiting (a : Agent) (e : Envelope) (h : Awaiting a) :
    Awaiting (agentStepH (fun _ => false) a (.deliver e)).1 ∧ (agentStepH (fun _ => false) a (.deliver e)).1.parent = a.parent := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [agentStepH, agentStep, h1, Awaiting]
  split <;> try split <;> try split
  all_goals exact ⟨⟨by first | rfl | exact h1, h2, h3, h4⟩, rfl⟩

theorem injectAll_awaiting (ps : List Payload) : ∀ (a : Agent), Awaiting a → Awaiting (injectAll a ps) := by
  induction ps with
  | nil => intro a h; simpa [injectAll] using h
  | cons x xs ih =>
    intro a h
    simp only [injectAll, List.foldl_cons]
    have hd := deliver_awaiting a ⟨a.parent, x⟩ h
    have := ih _ hd.1
    simpa [injectAll] using this

/-- **A reply to an ordinary call does not end the run when it must continue**: when the reply asks to continue, or a steer is waiting. -/
theorem reply_continues (continues : Payload → Bool) (s : Agent) (x : Payload) (u : Nat) (hw : Awaiting s)
    (hc : continues x = true ∨ s.pending ≠ []) : (agentStepH continues s (.sys (.llmReply x u))).1.phase ≠ .done := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hws : s.wouldStop continues x = false := by
    rcases hc with hc | hc
    · simp [Agent.wouldStop, hc]
    · simp [Agent.wouldStop, List.isEmpty_eq_false_iff.mpr hc]
  simp only [agentStepH, h1, h2, h4, ↓reduceIte, true_and, Bool.false_eq_true]
  simp only [agentStep, h1, h2, h3, hws]
  simp [Agent.issue, Agent.failWith]
  split <;> simp

/-- The reply of a cut-off turn, taken by the machine after the steer: `runEvents` feeds events one by one. -/
def runEvents (p : Profile) (t : Turn) (es : List SEvent) : Turn := es.foldl (fun t e => (turnStep p t e).1) t

/-- A steer from the commissioner, within the cap, is buffered. -/
theorem deliver_steer (a : Agent) (e : Envelope) (h : Awaiting a) (hs : e.sender = a.parent) (hz : e.payload.size ≤ a.admitCap) :
    (agentStepH (fun _ => false) a (.deliver e)).1.pending ≠ [] := by
  obtain ⟨h1, _, _, _⟩ := h
  simp [agentStepH, agentStep, h1, hs, hz]

/-- **A cut-off reply never ends the run.** In any state of the machine waiting on an ordinary call, the events of a cut-off reply (the steer from the
agent's commissioner, then the reply marked truncated, with any calls) leave the agent not done: the steer is buffered ahead of the reply, so the reply
is a turn that continues, whichever way the machine takes it (the calls are all refused and the turn continues; or no call is made and the verifier or
the loop sees a reply with a steer waiting). The steer must be admitted: `hsz`. -/
theorem cutoff_never_finish (p : Profile) (t : Turn) (x : Payload) (u : Nat) (calls : List ToolCall) (h n : Nat)
    (hheld : t.held = none) (hw : Awaiting t.agent) (hpar : t.agent.parent = 1) (hsz : n ≤ t.agent.admitCap) :
    (runEvents p t (replyEvents (.llmReply x u calls true) true (some (.ref h n)))).agent.phase ≠ .done := by
  have hd := deliver_awaiting t.agent ⟨1, .ref h n⟩ hw
  have hp := deliver_steer t.agent ⟨1, .ref h n⟩ hw hpar.symm (by simpa [Payload.size] using hsz)
  simp only [runEvents, replyEvents, List.foldl_cons, List.foldl_nil, turnStep, delegate]
  generalize agentStepH (fun _ => false) t.agent (.deliver ⟨1, .ref h n⟩) = r at hd hp
  obtain ⟨hdw, _⟩ := hd
  simp only [hheld, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  split
  · -- the calls are all refused (the reply is truncated), so the turn settles at once and goes on
    have hnone : (calls.filter fun c => (System.refusal p t.hist (batchOk calls true) c).isNone) = [] := by
      simp [cutoff_runs_no_tool]
    simp only [hnone, List.isEmpty_nil, ↓reduceIte, Turn.settle]
    have := reply_continues (fun _ => true) (injectAll r.1 (orderedResults calls (calls.filterMap fun c => (System.refusal p t.hist (batchOk calls true) c).map fun o => (⟨c.id, o⟩, refusalPayload o)))) x u
      (injectAll_awaiting _ _ hdw) (Or.inl rfl)
    exact this
  · split
    · intro hdone; have := hdw.1; simp_all
    · exact reply_continues (fun _ => false) r.1 x u hdw (Or.inr hp)

end LungSpec.Reply
