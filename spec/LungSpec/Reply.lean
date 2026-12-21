import LeanJson.Compat
import LungSpec.Stored
import LungSpec.RoleGuard
import LungSpec.Turn
import LungSpec.Policy
import LungSpec.CallNumbers
import LungSpec.SpendRun
import LungSpec.WireReply
import LungSpec.CallProgress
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

/-- **With the typed-outcome contract** (`keep`: the profile has a finish tool, `Profile.finishTool ≠ 0`) the final call keeps its tools: the model may still make its edit, and must end with a `finish`. No tool is
withdrawn on it (a request that drops the tools breaks the cache and lost the edit); a compaction request still offers none. -/
def toolsOffK (keep : Bool) (r : LlmReq) : Bool := (r.final && !keep) || r.handoff

/-- What the model is shown on the final call under the contract: a tail of this request only (never in the context), from the machine's state. -/
def finalEditText : String :=
  "This is your last call. If you have not made the edit the task asks for, make your best edit now with the python tool. Then call `finish` with your outcome: done, done_with_assumptions (state each assumption), " ++
  "blocked (its kind and why) or needs_clarification (the question, and what you would do if no one answers). There is no further call."

/-- `requestTail` under the contract: the final call's tail is `finalEditText`. -/
def requestTailK (keep : Bool) (r : LlmReq) (summaryPrompt handoffPrompt index : String) : Option String :=
  if r.handoff then some ((if r.summary then summaryPrompt else handoffPrompt) ++ index)
  else if r.final then some (if keep then finalEditText else lastCallText)
  else none

theorem toolsOffK_false (r : LlmReq) : toolsOffK false r = toolsOff r := by simp [toolsOffK, toolsOff]

theorem requestTailK_false (r : LlmReq) (a b c : String) : requestTailK false r a b c = requestTail r a b c := by simp [requestTailK, requestTail]

/-- **The last call keeps its tools** under the contract: a final request that is not a compaction offers them. -/
theorem final_keeps_tools (r : LlmReq) (_hf : r.final = true) (hh : r.handoff = false) : toolsOffK true r = false := by simp [toolsOffK, hh]

/-- The compaction request offers none, contract or not. -/
theorem handoff_no_tools (keep : Bool) (r : LlmReq) (hh : r.handoff = true) : toolsOffK keep r = true := by simp [toolsOffK, hh]

/-! ## The reply -/

/-- The calls of a reply that count: none on the final call or a compaction request. -/
def admitCalls {α : Type} (r : LlmReq) (calls : Array α) : Array α := if toolsOff r then #[] else calls

/-- The calls of a reply that count, under the contract (`toolsOffK`). -/
def admitCallsK {α : Type} (keep : Bool) (r : LlmReq) (calls : Array α) : Array α := if toolsOffK keep r then #[] else calls

theorem admitCallsK_false {α : Type} (r : LlmReq) (cs : Array α) : admitCallsK false r cs = admitCalls r cs := by simp [admitCallsK, admitCalls, toolsOffK_false]

/-- **The final call's calls count under the contract**: its tools were offered, so what it calls is run (the machine runs a final reply's calls when the profile has a finish tool). -/
theorem admitCallsK_final {α : Type} (r : LlmReq) (hh : r.handoff = false) (cs : Array α) : admitCallsK true r cs = cs := by simp [admitCallsK, toolsOffK, hh]

/-- The longest a compaction note may be, in characters: three eighths of the limit it is given (the machine's prompt limit, `Limits.ctxLimit`: a fixed number, the window only a ceiling over it), less the instruction's three. -/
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
  have hn : toolTurn p t [] = false := by simp [toolTurn]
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
    simp only [hnone, List.isEmpty_nil, ↓reduceIte]
    rw [Turn.settleOr_of_not_ends (Turn.endsRun_false_of_got p _ (by
      intro g hg
      simp only [List.mem_filterMap, Option.map_eq_some_iff] at hg
      obtain ⟨c, _, o, ho, rfl⟩ := hg
      exact refusal_not_ok p _ _ c o ho))]
    simp only [Turn.settle]
    have := reply_continues (fun _ => true) (injectAll r.1 (orderedResults calls (calls.filterMap fun c => (System.refusal p t.hist (batchOk calls true) c).map fun o => (⟨c.id, o⟩, refusalPayload o)))) x u
      (injectAll_awaiting _ _ hdw) (Or.inl rfl)
    exact this
  · split
    · intro hdone; have := hdw.1; simp_all
    · exact reply_continues (fun _ => false) r.1 x u hdw (Or.inr hp)

end LungSpec.Reply

/-! ## What one model call decides, as functions (decision 0007: the driver performs, the spec decides; glue E1)

`Lung.Interp.callModel` and `storeCalls` (impl/Lung/ModelCall.lean) performed one call to the provider and, in the middle of it, decided: whether the request extends the
previous one and what it counts as a cache break, whether it fits the prompt limit, how long to wait before sending it, what the closing message is (and the handle index
it carries), which messages the provider is shown, whether the call is made on the agent's initiative, what each outcome says and becomes, whether the served model drifted,
what a cut-off reply tells the agent, and which of a reply's calls carry arguments that may run. All of that is here, pure and total (with `LungSpec.Reply`, which decided the
reply's shape before); the handler reads the world, calls the provider (a boundary: the wire body, the transport, the decoding of the reply) and performs what is returned.

* **The request** (`intake`): it is recorded as the next one to extend (`intake_next`); a silent cache break (it neither extends the previous request nor carries a higher
  epoch) is named, and only then (`intake_warn_iff`); breaks are counted exactly when the epoch rises (`intake_breaks`); a request that does not fit the window is refused
  as an overflow failure and not sent (`intake_refused_iff`, `intake_refused_failed`); a wait is asked for only when the request has a delay (`intake_delay_iff`) and is
  bounded (`sleepMs_le`).
* **The messages** (`requestMsgs`): the system text, the rendered context, and the closing message if there is one (`requestMsgs_closing`); a call is made on the agent's
  initiative (`agentInitiated`) unless the last message is the user's, which a closing message always is (`agentInitiated_closing`).
* **The outcomes** (`providerFailed`, `badReply`, `driftNote`, `usageLine`, `cutNote`, `finish`): a failure is one `llmFailed` event (`providerFailed_events`); a reply the provider
  served under another model is named (`driftNote_iff`), an unreported model is not drift (`driftNote_unreported`); a cut-off reply's note is the spec's constant
  (`cutNote_iff`) and the reply's events are `replyEvents` (`finish_events`).
* **The calls of a reply** (`callCheck`): the tool's number, whether its arguments may run and the text to store, from the tool list's names and the tools' schema verdicts
  (`callCheck_ok_iff`); the text is stored only for a call that may run (`callCheck_text_iff`), and every other call is refused by the machine in every profile (`callCheck_refused`).

What is **not** proved: that the handler calls these in the order given; the provider, the transport, the decoding of the reply (`Lung.Native.decodeReply`: the vbm-llm and vbm-json pins, `LungSpec.WireReply`) and the
store. `Lung.ModelPlanCheck` pins every word and case against the handler code they replaced. -/
namespace LungSpec.ModelPlan
open LungSpec LungSpec.System LungSpec.Reply
open LungSpec.Stored (Call)
open LungSpec.RoleGuard (profileOf)
open LeanJson.Compat (Json)

/-! ## The request -/

/-- What `intake` finds about a request, given what the previous one left: the words printed, the request as the next one to extend, the break count, the refusal (the log
line and the event) when it does not fit, and the wait asked for. -/
structure Intake where
  say : String
  warn : Option String
  prevCtx : List Block
  prevEpoch : Nat
  breaks : Nat
  refused : Option (String × SEvent)
  delay : Option Nat

/-- The words printed for a silent cache break. -/
def silentBreak : String := "[core] SPEC VIOLATION: silent cache break"

/-- The words printed for a request that does not fit. -/
def overflowSay : String := "[core] request does not fit the prompt limit even after elision; not sent (overflow)"

/-- Does the request extend the previous one (cache coherence, decision 0002)? -/
def extendsPrev (prevCtx : List Block) (r : LlmReq) : Bool := prevCtx.isPrefixOf r.context

/-- Has the cache epoch risen over the previous request's? -/
def epochRose (prevEpoch : Nat) (r : LlmReq) : Bool := decide (r.epoch > prevEpoch)

/-- The request, seen against the window and what the previous request left (its context, its epoch, the breaks counted so far). -/
def intake (window : Nat) (prevCtx : List Block) (prevEpoch breaks : Nat) (r : LlmReq) : Intake :=
  { say := s!"[core] request: {r.context.length} blocks, ~{ctxSize r.context} tokens (window {window}), epoch {r.epoch}, extends previous: {extendsPrev prevCtx r}",
    warn := if !extendsPrev prevCtx r && !epochRose prevEpoch r && prevCtx.length > 0 then some silentBreak else none,
    prevCtx := r.context, prevEpoch := r.epoch, breaks := breaks + (if epochRose prevEpoch r then 1 else 0),
    refused := if ctxSize r.context > window then some (overflowSay, .llmFailed ⟨.overflow, none⟩) else none,
    delay := if r.delayMs > 0 then some r.delayMs else none }

/-- The jitter's bounds, in percent. -/
def jitterLo : Nat := 80
def jitterHi : Nat := 120

/-- How long to wait, in milliseconds, for a delay and a jitter draw: the delay scaled by the draw, never more than the delay or two minutes, whichever is greater. -/
def sleepMs (delay j : Nat) : Nat := min (delay * j / 100) (max delay 120000)

theorem intake_next (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) :
    (intake w c e b r).prevCtx = r.context ∧ (intake w c e b r).prevEpoch = r.epoch := ⟨rfl, rfl⟩

/-- **A silent cache break is named, and only then**: the request neither extends the previous one nor carries a higher epoch, and there was a previous one. -/
theorem intake_warn_iff (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) :
    (intake w c e b r).warn = some silentBreak ↔ (extendsPrev c r = false ∧ epochRose e r = false ∧ c ≠ []) := by
  simp only [intake]
  by_cases h1 : extendsPrev c r = true <;> by_cases h2 : epochRose e r = true <;> by_cases h3 : c = [] <;> simp [h1, h2, h3] <;> simp_all

theorem intake_warn_extends (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) (h : extendsPrev c r = true) : (intake w c e b r).warn = none := by
  simp [intake, h]

theorem intake_warn_epoch (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) (h : r.epoch > e) : (intake w c e b r).warn = none := by
  simp [intake, epochRose, h]

/-- **Breaks are counted exactly when the epoch rises.** -/
theorem intake_breaks (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) :
    (intake w c e b r).breaks = if r.epoch > e then b + 1 else b := by
  simp only [intake, epochRose]
  by_cases h : r.epoch > e <;> simp [h]

theorem intake_breaks_mono (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) : b ≤ (intake w c e b r).breaks := by
  simp only [intake]; omega

/-- **A request that does not fit the window is refused, and only then.** -/
theorem intake_refused_iff (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) :
    (intake w c e b r).refused.isSome = true ↔ w < ctxSize r.context := by
  simp only [intake]
  by_cases h : ctxSize r.context > w <;> simp [h] <;> omega

/-- The refusal is an overflow failure, with no wait asked for by the provider. -/
theorem intake_refused_failed (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) (x : String × SEvent) (h : (intake w c e b r).refused = some x) :
    x.2 = .llmFailed ⟨.overflow, none⟩ := by
  simp only [intake] at h
  split at h
  · simp at h; subst h; rfl
  · simp at h

/-- A wait is asked for exactly when the request has a delay, and it is that delay. -/
theorem intake_delay_iff (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) (d : Nat) :
    (intake w c e b r).delay = some d ↔ r.delayMs = d ∧ 0 < d := by
  simp only [intake]
  by_cases h : r.delayMs > 0 <;> simp [h] <;> omega

/-- The wait is bounded: never more than the delay, or two minutes, whichever is greater. -/
theorem sleepMs_le (d j : Nat) : sleepMs d j ≤ max d 120000 := by
  unfold sleepMs; exact Nat.min_le_right _ _

/-- The jitter is a band of positive width, and the wait it gives never shrinks as the draw grows. -/
theorem sleepMs_jitter (d : Nat) : jitterLo < jitterHi ∧ sleepMs d jitterLo ≤ sleepMs d jitterHi := by
  refine ⟨by decide, ?_⟩
  unfold sleepMs jitterLo jitterHi
  have : d * 80 / 100 ≤ d * 120 / 100 := Nat.div_le_div_right (Nat.mul_le_mul_left d (by decide))
  omega

/-- The refusal's words are the overflow's. -/
theorem intake_refused_say (w : Nat) (c : List Block) (e b : Nat) (r : LlmReq) (x : String × SEvent) (h : (intake w c e b r).refused = some x) : x.1 = overflowSay := by
  simp only [intake] at h
  split at h
  · simp at h; subst h; rfl
  · simp at h

theorem sleepMs_zero (j : Nat) : sleepMs 0 j = 0 := by simp [sleepMs]

/-! ## The messages -/

/-- Messages in the compaction prompts: the note is capped at an eighth of the limit (the verbatim tail takes a quarter). -/
def noteWords (limit : Nat) : Nat := limit / 8 * 3 / 5

/-- The index's entry for a block: its handle and the kind of message it was. -/
def handleEntry : Block → String
  | .user _ p => s!"{p.handle} (user)"
  | .assistant p => s!"{p.handle} (assistant)"
  | .elided _ h => s!"{h} (elided)"

/-- The handles a context indexes, oldest first: every block of it, one entry each, none dropped (a compaction drops none from the index:
a handle the note does not name is one the agent cannot ask for). -/
def handles (ctx : List Block) : List String := ctx.map handleEntry

/-- The words the handle index puts before the handles. -/
def indexHead : String :=
  " The full text of your messages stays stored; cite the handles you may need in your note, and you can read one later with `TOOL recall H`. Handles, oldest first: "

/-- The handles of the messages a compaction is about to drop, appended to the instruction (at the tail, so the cached prefix is untouched): the note can cite them and the
agent can `recall` them later. Every handle of the context is listed; there is no cap. -/
def handleIndex (ctx : List Block) : String :=
  if (handles ctx).isEmpty then "" else indexHead ++ ", ".intercalate (handles ctx) ++ "."

def summaryPrompt (limit : Nat) : String :=
  s!"Keep it under {noteWords limit} words. Summarize the conversation so far for someone who will continue it without seeing it: the task, facts and results established, decisions made, and what remains. Neutral, factual, plain text, no TOOL line."

def handoffPrompt (limit : Nat) : String :=
  s!"Keep it under {noteWords limit} words. Your context is nearly full and will be replaced. Write a handoff note to your future self: the task, what you have learned or done so far (keep key facts, names, numbers and file contents you still need), and what to do next. Plain text, no TOOL line."

/-- The closing message of a request (`requestTail`), with the prompts and the handle index the window and the context give. -/
def closing (window : Nat) (r : LlmReq) : Option String :=
  requestTail r (summaryPrompt window) (handoffPrompt window) (handleIndex r.context)

/-- The closing message under the contract. -/
def closingK (keep : Bool) (window : Nat) (r : LlmReq) : Option String :=
  requestTailK keep r (summaryPrompt window) (handoffPrompt window) (handleIndex r.context)

theorem closingK_false (w : Nat) (r : LlmReq) : closingK false w r = closing w r := by simp [closingK, closing, requestTailK_false]

theorem closingK_final (w : Nat) (r : LlmReq) (h : r.final = true) (h2 : r.handoff = false) : closingK true w r = some finalEditText := by
  simp [closingK, requestTailK, h, h2]

/-- The messages the provider is shown: the system text, the rendered context, the closing message (a user's) if there is one. -/
def requestMsgs (sys : String) (rendered : Array Stored.Msg) (tail : Option String) : Array Stored.Msg :=
  let m := #[Stored.Msg.text "system" sys] ++ rendered
  match tail with
  | some t => m.push (.synthUser t)
  | none => m

/-- The role a message goes out under: plain text under its own, a native assistant turn the assistant's, a tool result the tool's. -/
def wireRole : Stored.Msg → String
  | .text role _ => role
  | .synthUser _ => "user"
  | .asst .. => "assistant"
  | .tool .. => "tool"

/-- The call is made on the agent's initiative (a tool turn, not the user's message) unless the last message is the user's. -/
def agentInitiated (msgs : Array Stored.Msg) : Bool := msgs.back?.map wireRole != some "user"

theorem requestMsgs_closing (sys : String) (rendered : Array Stored.Msg) (t : String) :
    (requestMsgs sys rendered (some t)).back? = some (.synthUser t) := by
  simp [requestMsgs]

theorem requestMsgs_none (sys : String) (rendered : Array Stored.Msg) : requestMsgs sys rendered none = #[Stored.Msg.text "system" sys] ++ rendered := rfl

/-- A closing message is the user's, so the call is not on the agent's initiative. -/
theorem agentInitiated_closing (sys : String) (rendered : Array Stored.Msg) (t : String) :
    agentInitiated (requestMsgs sys rendered (some t)) = false := by
  simp [agentInitiated, requestMsgs_closing, wireRole]

/-- A request with a closing message is a final call or a compaction request, and no other (`requestTail_none`). -/
theorem closing_none_iff (w : Nat) (r : LlmReq) : closing w r = none ↔ r.final = false ∧ r.handoff = false :=
  requestTail_none r _ _ _

theorem noteWords_le (w : Nat) : noteWords w ≤ w := by
  unfold noteWords; omega

/-- **The closing message is the compaction prompt on a handoff request** (the neutral summary or the agent's own note, as the request says, with the handle index), and the
last-call instruction on a final one. -/
theorem closing_handoff (w : Nat) (r : LlmReq) (h : r.handoff = true) :
    closing w r = some ((if r.summary then summaryPrompt w else handoffPrompt w) ++ handleIndex r.context) := by
  simp [closing, requestTail, h]

theorem closing_final (w : Nat) (r : LlmReq) (h : r.final = true) (h2 : r.handoff = false) : closing w r = some lastCallText := by
  simp [closing, requestTail, h, h2]

theorem handleIndex_nil : handleIndex [] = "" := rfl

theorem handles_nil : handles [] = [] := rfl

/-- **Every block of the context is listed**, exactly once: the index keeps no entry back. -/
theorem handles_length (ctx : List Block) : (handles ctx).length = ctx.length := by simp [handles]

theorem handleIndex_all (ctx : List Block) (b : Block) (hb : b ∈ ctx) : handleEntry b ∈ handles ctx :=
  List.mem_map_of_mem hb

/-- **The index words carry the whole list**, oldest first, head and tail and every handle between them. -/
theorem handleIndex_words (ctx : List Block) (h : handles ctx ≠ []) :
    handleIndex ctx = indexHead ++ ", ".intercalate (handles ctx) ++ "." := by
  have h0 : (handles ctx).isEmpty = false := List.isEmpty_eq_false_iff.mpr h
  simp [handleIndex, h0]

/-! ## The outcomes -/

/-- The words printed as the call goes out. -/
def callLine (model : String) (blocks : Nat) : String := s!"[core] LLM call -> {model} ({blocks} blocks)"

/-- What an outcome says (printed) and becomes (events). -/
structure Say where
  say : String
  events : List SEvent

/-- A provider failure, classified: one `llmFailed` event, never thrown. -/
def providerFailed (f : ProviderFailure) (msg : String) : Say := ⟨s!"[core] provider failure ({repr f.cls}): {msg}", [.llmFailed f]⟩

/-- A reply that could not be read is an output failure, with no wait asked for by the provider. -/
def badReply (err : String) : Say := ⟨s!"[core] bad reply: {err}", [.llmFailed ⟨.output, none⟩]⟩

/-- The words printed as the call goes out name the model and the blocks. -/
theorem callLine_eq (m : String) (n : Nat) : callLine m n = s!"[core] LLM call -> {m} ({n} blocks)" := rfl

theorem providerFailed_events (f : ProviderFailure) (m : String) : (providerFailed f m).events = [.llmFailed f] := rfl
theorem badReply_events (e : String) : (badReply e).events = [.llmFailed ⟨.output, none⟩] := rfl

/-- The words printed when the provider served a model other than the configured one (nothing when it served the same, or did not say). -/
def driftNote (configured : String) (served : Option String) : Option String :=
  served.bind fun s => if LungSpec.Policy.sameModel configured s then none else some s!"[drift] configured {configured}, the provider served {s}"

theorem driftNote_unreported (m : String) : driftNote m none = none := rfl

/-- **Drift is reported exactly when the model served is not the one configured** (aliases resolve: `sameModel`). -/
theorem driftNote_iff (m s : String) : (driftNote m (some s)).isSome = true ↔ LungSpec.Policy.sameModel m s = false := by
  simp only [driftNote, Option.bind_some]
  by_cases h : LungSpec.Policy.sameModel m s = true <;> simp [h]

theorem driftNote_same (m : String) : driftNote m (some m) = none := by
  simp [driftNote, LungSpec.Policy.sameModel_refl]

/-- The words printed for the provider's reported usage. -/
def usageLine (promptTokens cachedTokens : Nat) : String := s!"[core] usage: prompt {promptTokens} tokens, cached {cachedTokens}"

theorem usageLine_eq (p c : Nat) : usageLine p c = s!"[core] usage: prompt {p} tokens, cached {c}" := rfl

/-- What a reply the provider cut off tells (the words printed, with the number of calls dropped) and the note the agent is told (stored): nothing when the reply was not cut off. -/
def cutNote (cut : Bool) (calls : Nat) : Option (String × String) :=
  if cut then some (s!"[core] the provider cut the reply off (finish_reason length): {calls} tool call(s) in it are not run", cutOffNote) else none

theorem cutNote_iff (cut : Bool) (n : Nat) : (cutNote cut n).isSome = cut := by
  unfold cutNote; cases cut <;> simp

theorem cutNote_text (n : Nat) : (cutNote true n).map (·.2) = some cutOffNote := rfl

/-- The events of a reply: the reply with its calls, marked truncated when cut off, preceded by the steer that tells the agent (`replyEvents`). `cost` is what the agent is charged, in cost
units, and the machine hands it the number the call's own record carries (`LungSpec.CallNumbers.acceptedWeight`; `CallNumbers.acceptedWeight_reply`: one number) — a reply has no cost of its
own. What `cost` must be is the theorem `CallNumbers.acceptedWeight_reply` (the record's units); what a journal line from elsewhere may say is not checked here. -/
def finish (payload : Payload) (cost : Nat) (calls : List ToolCall) (cut : Bool) (note : Option Payload) : List SEvent :=
  replyEvents (.llmReply payload cost calls cut) cut note

/-- A reply that was not cut off is the reply alone. -/
theorem finish_uncut (p : Payload) (u : Nat) (cs : List ToolCall) (note : Option Payload) : finish p u cs false note = [.llmReply p u cs false] := by
  cases note <;> rfl

/-- A cut-off reply whose note was stored is the steer, then the reply marked truncated. -/
theorem finish_cut (p : Payload) (u : Nat) (cs : List ToolCall) (h n : Nat) :
    finish p u cs true (some (.ref h n)) = [.deliver .owner ⟨1, .ref h n⟩, .llmReply p u cs true] := rfl

/-- The events are those of `replyEvents`: the last event is always the reply. -/
theorem finish_events (p : Payload) (u : Nat) (cs : List ToolCall) (cut : Bool) (note : Option Payload) :
    (finish p u cs cut note).getLast? = some (.llmReply p u cs cut) := by
  unfold finish replyEvents; split <;> simp

/-! ## The calls of a reply -/

/-- The arguments of a call, as JSON: `none` when they do not parse. -/
def argsJson (s : String) : Option Json := (Json.parse s).toOption

/-- What the handler finds for one call of the reply: the tool's number (`toolNumber` over the role's tool names), whether its arguments may run (`argsOk`: the tool exists,
the arguments parse and the tool's schema takes them: `valid slot args` is the verdict of the port in that slot, asked only for a tool that exists), and the text to store
(the arguments, only when they may run). -/
def callCheck (names : List String) (valid : Nat → Json → Bool) (c : Call) : Nat × Bool × Option String :=
  let tool := toolNumber names c.name
  let parsed := argsJson c.args
  let fits := match parsed with | some j => decide (tool ≠ 0) && valid (tool - 1) j | none => false
  let ok := argsOk tool parsed.isSome fits
  (tool, ok, if ok then some c.args else none)

/-- The handle a stored text got (none when the store refused it). -/
def storedHandle : Payload → Option Nat
  | .ref h _ => some h
  | .failure _ => none

/-- The arguments are read as JSON, or not at all. -/
theorem argsJson_some_iff (s : String) : (argsJson s).isSome = true ↔ ∃ j, Json.parse s = .ok j := by
  unfold argsJson
  cases h : Json.parse s <;> simp [Except.toOption]

theorem storedHandle_ref (h n : Nat) : storedHandle (.ref h n) = some h := rfl
theorem storedHandle_failure (k : FailureKind) : storedHandle (.failure k) = none := rfl

theorem callCheck_tool (names : List String) (valid : Nat → Json → Bool) (c : Call) : (callCheck names valid c).1 = toolNumber names c.name := rfl

/-- **A call may run exactly when its tool exists, its arguments parse and the tool's schema takes them.** -/
theorem callCheck_ok_iff (names : List String) (valid : Nat → Json → Bool) (c : Call) :
    (callCheck names valid c).2.1 = true ↔
      toolNumber names c.name ≠ 0 ∧ ∃ j, argsJson c.args = some j ∧ valid (toolNumber names c.name - 1) j = true := by
  unfold callCheck argsOk
  cases hp : argsJson c.args <;> simp

/-- The arguments are stored only for a call that may run, and as the call gave them. -/
theorem callCheck_text_iff (names : List String) (valid : Nat → Json → Bool) (c : Call) :
    (callCheck names valid c).2.2 = if (callCheck names valid c).2.1 then some c.args else none := by
  simp [callCheck]

/-- A call to a tool the role does not have never runs and stores nothing. -/
theorem callCheck_unknown (names : List String) (valid : Nat → Json → Bool) (c : Call) (h : c.name ∉ names) :
    callCheck names valid c = (0, false, none) := by
  have : toolNumber names c.name = 0 := (toolNumber_zero_iff names c.name).mpr h
  simp [callCheck, this, argsOk]

/-- A call that may run names a tool of the role. -/
theorem callCheck_ok_range (names : List String) (valid : Nat → Json → Bool) (c : Call) (h : (callCheck names valid c).2.1 = true) :
    1 ≤ (callCheck names valid c).1 ∧ (callCheck names valid c).1 ≤ names.length := by
  have h0 := (callCheck_ok_iff names valid c).mp h
  have h1 := toolNumber_le names c.name
  simp only [callCheck_tool]
  omega

/-- **What the handler marks, the machine refuses.** A call `callCheck` found unfit, with whatever the store did, is refused in every run's profile: it never runs. -/
theorem callCheck_refused (w r a f b c n g : Nat) (hist : List (ToolName × Nat)) (ok : Bool) (names : List String) (valid : Nat → Json → Bool) (call : Call)
    (base i : Nat) (stored : Option Nat) (hbad : (callCheck names valid call).2.1 = false) :
    System.refusal (profileOf w r a f b c n g) hist ok (mkCall base i (callCheck names valid call).1 (callCheck names valid call).2.1 stored) ≠ none :=
  unfit_call_refused w r a f b c n g hist ok base i _ stored _ (Or.inl hbad)

/-! ## Reply / error / cost outcome plan -/

/-- One call's usage as `LungSpec.Spend.Usage`, without a reported cost (the provider's reported cost is handed separately to `SpendRun.callCost`). -/
def spendUsageOf (u : Option VbmLlm.OpenAI.Usage) : Option Spend.Usage :=
  match u with
  | none => none
  | some x =>
    some { prompt := x.promptTokens.getD 0
           cached := x.cachedTokens.getD 0
           completion := x.completionTokens.getD 0
           reported := none }

/-- The cost of one reply in picodollars when spend settings are present; `none` when spend is off or unpriced. -/
def replyPico (spend : Option SpendRun.Settings) (r : WireReply.Reply) : Option Nat :=
  match spend with
  | none => none
  | some st => (SpendRun.callCost st (spendUsageOf r.usage) r.reportedCost).toOption

/-- The call kind for progress watching (`CallProgress.Kind`), decided from whether a closing message is present. -/
def progressKind (closing : Option String) : CallProgress.Kind :=
  match closing with
  | some _ => .closing
  | none => .turn

theorem progressKind_some (s : String) : progressKind (some s) = .closing := rfl
theorem progressKind_none : progressKind none = .turn := rfl

/-- What `planReply` decides for a decoded reply (`WireReply.Reply`): the call record, the stats increments (pre-summed deltas), log lines, admitted calls, text to store, cut-off note, reasoning record inputs, and accepted weight. -/
structure ReplyAction where
  record : CallNumbers.Rec
  lastUsage : Option VbmLlm.OpenAI.Usage
  lastReported : Option VbmLlm.Amount
  driftDelta : Nat
  callsDelta : Nat
  promptDelta : Nat
  cachedDelta : Nat
  logs : List String
  cut : Bool
  native : Array Call
  storedText : String
  cutNote : Option (String × String)
  reasoning : Option String
  reasoningTokens : Option Nat
  weight : Nat

/-- What `planOutcome` decides for the result of one model call, in an unbranched `Except`: `.error` is a failed call (`record`, `say`, `events`), `.ok` is a decoded reply (`ReplyAction`). Using `Except` avoids a `LungSpec` inductive match in the handler. -/
abbrev CallOutcome := Except (CallNumbers.Rec × String × List SEvent) ReplyAction

/-- Plan the reply/error/cost outcome of one model call from the decoded transport/parse result and the handler's measurements. -/
def planOutcome
    (weigh : Option VbmLlm.OpenAI.Usage → Nat)
    (spend : Option SpendRun.Settings)
    (model : String)
    (outcomes : Bool)
    (ctxLimit : Nat)
    (req : LlmReq)
    (lastEnd tSend tEnd waitMs gateMs wall : Nat)
    (tools : CallNumbers.Tools)
    (result : Except (ProviderFailure × String) (Except String WireReply.Reply)) : CallOutcome :=
  match result with
  | .error (f, msg) =>
    let out := providerFailed f msg
    .error (CallNumbers.callRec weigh none none none lastEnd tSend tEnd waitMs gateMs wall tools, out.say, out.events)
  | .ok (.error err) =>
    let out := badReply err
    .error (CallNumbers.callRec weigh none none none lastEnd tSend tEnd waitMs gateMs wall tools, out.say, out.events)
  | .ok (.ok r) =>
    let pico := replyPico spend r
    let callRecord := CallNumbers.callRec weigh (some (r.usage, r.calls.size)) r.provider pico lastEnd tSend tEnd waitMs gateMs wall tools
    let drift := driftNote model r.served
    let uline := r.cache.map fun (pt, ct) => usageLine pt ct
    let cut := cutOff req r.finish
    let native := admitCallsK outcomes req r.calls
    let txt := storedText (replyText req ctxLimit r.content) native
    let cnote := cutNote cut r.calls.size
    let weight := CallNumbers.acceptedWeight weigh (some (r.usage, r.calls.size))
    .ok {
      record := callRecord
      lastUsage := r.usage
      lastReported := r.reportedCost
      driftDelta := if drift.isSome then 1 else 0
      callsDelta := if r.cache.isSome then 1 else 0
      promptDelta := (r.cache.map (·.1)).getD 0
      cachedDelta := (r.cache.map (·.2)).getD 0
      logs := drift.toList ++ uline.toList
      cut := cut
      native := native
      storedText := txt
      cutNote := cnote
      reasoning := r.reasoning
      reasoningTokens := r.usage.bind (·.reasoningTokens)
      weight := weight
    }

theorem planOutcome_transport_failed
    (weigh : Option VbmLlm.OpenAI.Usage → Nat) (spend : Option SpendRun.Settings)
    (model : String) (outcomes : Bool) (ctxLimit : Nat) (req : LlmReq)
    (lastEnd tSend tEnd waitMs gateMs wall : Nat) (tools : CallNumbers.Tools)
    (f : ProviderFailure) (msg : String) :
    planOutcome weigh spend model outcomes ctxLimit req lastEnd tSend tEnd waitMs gateMs wall tools (.error (f, msg)) =
      .error (CallNumbers.callRec weigh none none none lastEnd tSend tEnd waitMs gateMs wall tools,
        (providerFailed f msg).say, [.llmFailed f]) := rfl

theorem planOutcome_bad_reply
    (weigh : Option VbmLlm.OpenAI.Usage → Nat) (spend : Option SpendRun.Settings)
    (model : String) (outcomes : Bool) (ctxLimit : Nat) (req : LlmReq)
    (lastEnd tSend tEnd waitMs gateMs wall : Nat) (tools : CallNumbers.Tools)
    (err : String) :
    planOutcome weigh spend model outcomes ctxLimit req lastEnd tSend tEnd waitMs gateMs wall tools (.ok (.error err)) =
      .error (CallNumbers.callRec weigh none none none lastEnd tSend tEnd waitMs gateMs wall tools,
        (badReply err).say, [.llmFailed ⟨.output, none⟩]) := rfl

theorem planOutcome_ok_weight
    (weigh : Option VbmLlm.OpenAI.Usage → Nat) (spend : Option SpendRun.Settings)
    (model : String) (outcomes : Bool) (ctxLimit : Nat) (req : LlmReq)
    (lastEnd tSend tEnd waitMs gateMs wall : Nat) (tools : CallNumbers.Tools)
    (r : WireReply.Reply) (act : ReplyAction)
    (h : planOutcome weigh spend model outcomes ctxLimit req lastEnd tSend tEnd waitMs gateMs wall tools (.ok (.ok r)) = .ok act) :
    act.weight = CallNumbers.acceptedWeight weigh (some (r.usage, r.calls.size)) := by
  simp [planOutcome] at h
  subst h
  rfl

theorem replyPico_none (r : WireReply.Reply) : replyPico none r = none := rfl

theorem planOutcome_ok_drift_iff
    (weigh : Option VbmLlm.OpenAI.Usage → Nat) (spend : Option SpendRun.Settings)
    (model : String) (outcomes : Bool) (ctxLimit : Nat) (req : LlmReq)
    (lastEnd tSend tEnd waitMs gateMs wall : Nat) (tools : CallNumbers.Tools)
    (r : WireReply.Reply) (act : ReplyAction)
    (h : planOutcome weigh spend model outcomes ctxLimit req lastEnd tSend tEnd waitMs gateMs wall tools (.ok (.ok r)) = .ok act) :
    (act.driftDelta = 1 ↔ (driftNote model r.served).isSome = true) ∧
      (driftNote model r.served).toList ⊆ act.logs := by
  simp only [planOutcome, Except.ok.injEq] at h
  subst h
  refine ⟨?_, ?_⟩
  · by_cases hd : (driftNote model r.served).isSome <;> simp [hd]
  · intro x hx
    exact List.mem_append_left _ hx

-- Non-vacuity witness: a decoded reply with no spend settings produces `.ok` with `weight = 1`
example (req : LlmReq) (r : WireReply.Reply) :
    ∃ act, planOutcome (fun _ => 1) none "m" false 1000 req 0 0 0 0 0 0 .none (.ok (.ok r)) = .ok act := by
  exact ⟨_, rfl⟩

end LungSpec.ModelPlan
