import LungSpec.Tools
import LungSpec.Actor
/-! # The system definition (decision 0007)

One agent machine. A role is a `Profile` (data); no function here takes a role. The alphabets are closed; every
effect is checked against the profile's policy; the laws a core must meet are *fields* of `Core`, so a core that
lacks one cannot be built. The obligations are the fields of `Core`, the clauses of `HandlerSpec`, and the
statements in `Obligations`; each is named by the rung-fleet prop it discharges (`docs/rung-fleet-props.md` slugs,
with `-` written `_`), and `docs/proof-ledger.md` lists which claims are proved, partial, or open.

This module is a *target*. The existing alphabets in `Actor.lean` (`Event`, `Effect`) have two effect
constructors; the migration (0007 section 8) replaces them with the closed alphabets here. -/
namespace LungSpec.System

/-! ## Channel roles (rung-fleet 2.5, 5.5): who is speaking to a core -/
inductive Channel where
  | owner | peer | observer
  deriving DecidableEq, Repr

/-! ## Profile: everything a role is, as data -/

/-- Limits have **no defaults**: an unbounded agent cannot be constructed (rung-fleet 9.2; R1 measured an idle
host without a quota taking 600 turns a minute). -/
structure Limits where
  window    : Nat   -- the model's context window (tokens), discovered
  reserve   : Nat   -- at or below this much budget the next call is the final, text-only one
  admitCap  : Nat   -- largest input block admitted
  followCap : Nat   -- follow-ups the agent holds at once (its own bound: a steer is never refused because this one is full, decision 0009)
  budget    : Nat   -- cost units for the run
  spendCap  : Nat   -- a hard stop, recorded with its reason
  turnsPerMin : Nat -- pace
  quotaPerHour : Nat
  deriving DecidableEq, Repr

structure Profile where
  id        : Nat                                  -- a name in a table; the machine never matches on it
  reg       : Registry                             -- the tools that exist for this profile, and whether arguments validate
  rules     : List (ToolName → Option Verdict)     -- capability policy (last match wins; no match denies)
  route     : Nat                                  -- model route id (resolved in one place: 9)
  limits    : Limits
  memoryScope : Nat                                -- Prospecta scope id; 0 = none
  kids      : List Nat                             -- profile ids this profile may commission (the tree)
  gateRounds : Nat                                 -- how many times a finish may be refused by the verifier before it is let through; 0 = no gate
  finishTool : ToolName := 0                       -- the tool that ends a run with a typed outcome (`LungSpec.Outcome`); 0 = none (the contract is off). With it the final call keeps its tools.

/-- A profile is well-formed when its spend cap covers its budget and the one grace call. -/
def Profile.Wf (p : Profile) : Prop := p.limits.budget + 1 ≤ p.limits.spendCap

/-! ## The closed alphabets -/

inductive MemOp where
  | read (key : Nat) | write (key : Nat) (payload : Nat)
  deriving DecidableEq, Repr

inductive SEvent where
  | deliver (ch : Channel) (e : Envelope)
  | llmReply (text : Payload) (usage : Nat) (calls : List ToolCall) (truncated : Bool)
  | llmFailed (f : ProviderFailure)
  | toolDone (r : ToolResult) (handle : Nat) (size : Nat)   -- one call's result; `handle` names its (excerpted) text in the store
  | memoryReply (key : Nat) (handle : Nat) (size : Nat)   -- a recalled memory block: `key` names the read it answers, `handle` its (already admitted) text in the store, `size` its estimate; never an instruction (`memory_cannot_prompt`)
  | gateDone (pass : Bool) (handle : Nat) (size : Nat)   -- the verifier's verdict on a finish; on a refusal `handle` names its feedback text
  | tick (now : Nat)
  | cancel

inductive SEffect where
  | send (to : ActorId) (payload : Payload)
  | callLlm (req : LlmReq)
  | runTools (batch : List ToolCall)           -- a batch: parallel where safe, results paired by call id
  | memory (op : MemOp)
  | persist (e : SEvent)                       -- record this input event in the journal; later effects of the step wait for its ack
  | timer (at_ : Nat)
  | commission (profile : Nat) (brief : Nat)   -- start a child core with a profile
  | gate (reply : Payload)                     -- the agent is about to finish with this reply: have it verified first

/-! ## The machine -/

/-- What a profile permits an effect to be, in a given state. The policy check of proof-carrying actions
(`lean4c.md` 5.2). -/
structure Policy (State : Type) where
  permitted : Profile → State → SEffect → Prop

/-- An effect together with the proof that it is permitted: the only way to emit one. -/
def Checked {State : Type} (P : Policy State) (p : Profile) (s : State) : Type :=
  { e : SEffect // P.permitted p s e }

/-- Whether an effect is one that acts on the world on behalf of a prompt (it makes a model call, runs a tool or
starts a child), as opposed to answering or recording. -/
def SEffect.acts : SEffect → Bool
  | .callLlm _ | .runTools _ | .commission _ _ | .gate _ => true
  | _ => false

/-- The one agent core. Every capability is a required field; every law is a proof obligation. -/
structure Core where
  State : Type
  init  : Profile → State
  step  : Profile → State → SEvent → State × List SEffect
  policy : Policy State
  Inv   : Profile → State → Prop
  left  : State → Nat                         -- what is left to spend; it only ever falls
  -- the state machine keeps its invariant, and only ever emits permitted effects
  inv_init  : ∀ p, p.Wf → Inv p (init p)
  left_init : ∀ p, p.Wf → left (init p) ≤ p.limits.spendCap
  inv_step  : ∀ p s e, Inv p s → Inv p (step p s e).1
  effects_permitted : ∀ p s e, Inv p s → ∀ x ∈ (step p s e).2, policy.permitted p s x
  -- rung-fleet `an-observer-cannot-prompt`: a delivery from an observer starts no work
  an_observer_cannot_prompt : ∀ p s env, Inv p s →
    ∀ x ∈ (step p s (.deliver .observer env)).2, x.acts = false
  -- rung-fleet `a-spend-cap-stops-and-says-why` (the part that bounds spending): nothing is ever added back, so
  -- total spend never exceeds the cap the run started under
  left_step : ∀ p s e, Inv p s → left (step p s e).1 ≤ left s
  -- rung-fleet `a-member-cannot-widen-its-own-policy`: a commissioned child's profile is one of the parent's `kids`
  commission_is_a_kid : ∀ p s e, Inv p s →
    ∀ x ∈ (step p s e).2, ∀ q b, x = .commission q b → q ∈ p.kids
  -- a cancel is always honoured: no work is started by the cancelling step
  cancel_starts_nothing : ∀ p s, Inv p s → ∀ x ∈ (step p s .cancel).2, x.acts = false
  -- a recalled memory block is DATA: the step that takes it asks the world for nothing but the record of the event itself (no send, no model call, no tool, no cancel, no child, no gate)
  memory_records_only : ∀ p s k h n, Inv p s → ∀ x ∈ (step p s (.memoryReply k h n)).2, ∃ e, x = .persist e

/-- **A recalled memory cannot prompt** (the memory twin of `an_observer_cannot_prompt`): the step that takes a memory block asks the world for nothing that acts (no model call, no tool, no child, no gate),
so recalled text cannot start work; and it asks for no send and no cancel either (`memory_records_only`), so it cannot steer or stop. Generic over every `Core`. -/
theorem memory_cannot_prompt (C : Core) (p : Profile) (s : C.State) (k h n : Nat) (hi : C.Inv p s) :
    ∀ x ∈ (C.step p s (.memoryReply k h n)).2, x.acts = false := by
  intro x hx
  obtain ⟨e, rfl⟩ := C.memory_records_only p s k h n hi x hx
  rfl

/-! ## The boundary: what each handler promises (L4) -/

/-- What a conforming handler may answer to an effect. The interpreter is the only code outside the proofs; this is
what it is trusted to do. -/
structure HandlerSpec where
  answers : SEffect → SEvent → Prop
  -- `callLlm` is answered by exactly one completion (a reply or a typed failure)
  llm_completes : ∀ r e, answers (.callLlm r) e →
    (∃ t u cs tr, e = .llmReply t u cs tr) ∨ (∃ f, e = .llmFailed f)
  -- a tool batch is answered per call, by that call's id (pairing)
  tools_paired : ∀ b e, answers (.runTools b) e → ∃ r h n, e = .toolDone r h n ∧ ∃ c ∈ b, c.id = r.callId
  -- a memory read is answered by exactly one `memoryReply`, naming that read's key. A provider that is down, slow or garbled is not a missing answer: its typed failure IS the answer, a
  -- block that is one fixed line (`MemoryWire.renderOutcome (.unavailable r)`), so the run goes on and nothing waits on memory
  memory_answers : ∀ k e, answers (.memory (.read k)) e → ∃ h n, e = .memoryReply k h n
  -- a memory write has no answering event: its settlement (retained or not) is a journal fact (`MemoryPlan.Fact`), never an input of the machine
  memory_write_silent : ∀ k v e, ¬ answers (.memory (.write k v)) e

/-- **Non-vacuity**: the clauses of `HandlerSpec` can all hold at once. A handler that answers a model call with a reply or a failure, a tool batch with one result per call id, a memory read with a
`memoryReply` of its key, and a memory write with nothing, is a `HandlerSpec`. -/
noncomputable def exampleHandler : HandlerSpec where
  answers x e := match x, e with
    | .callLlm _, .llmReply .. => True
    | .callLlm _, .llmFailed _ => True
    | .runTools b, .toolDone r _ _ => ∃ c ∈ b, c.id = r.callId
    | .memory (.read k), .memoryReply k' _ _ => k' = k
    | _, _ => False
  llm_completes := fun r e h => by
    cases e <;> simp_all
  tools_paired := fun b e h => by
    cases e <;> simp_all
  memory_answers := fun k e h => by
    cases e <;> simp_all
  memory_write_silent := fun k v e h => by
    cases e <;> simp_all

/-- The memory clause is met by a real answer: the example handler answers the read of key 7 with the block `(handle 3, size 5)`. -/
example : exampleHandler.answers (.memory (.read 7)) (.memoryReply 7 3 5) := rfl

/-! ## Executions -/

/-- Every state the machine can reach from `init` under arbitrary events. (Arbitrary is the safe over-approximation of
"external input or a conforming handler's answer"; the handlers' promises (`HandlerSpec`) and the scheduler's fairness
enter with the liveness obligations, which need them.) -/
inductive Reach (C : Core) (p : Profile) : C.State → Prop where
  | start : Reach C p (C.init p)
  | input {s} (e : SEvent) : Reach C p s → Reach C p (C.step p s e).1

/-! ## The system theorem (stated; proved incrementally) -/

/-- The invariant holds in every reachable state. The remaining clauses of the system theorem (replay reproduces the
state, every commission ends, no unpaired or twice-run tool call, no forbidden channel, liveness) are obligations of
L3 and are registered in the ledger; they are not claimed here. -/
theorem reach_inv (C : Core) (p : Profile) (hp : p.Wf) {s : C.State} (h : Reach C p s) : C.Inv p s := by
  induction h with
  | start => exact C.inv_init p hp
  | input e _ ih => exact C.inv_step p _ e ih

/-- What is left to spend never exceeds the cap, in any reachable state: the cap is never overrun. -/
theorem reach_left_within_cap (C : Core) (p : Profile) (hp : p.Wf) {s : C.State} (h : Reach C p s) :
    C.left s ≤ p.limits.spendCap := by
  induction h with
  | start => exact C.left_init p hp
  | input e h ih => exact Nat.le_trans (C.left_step p _ e (reach_inv C p hp h)) ih

/-! ## Obligations stated but not yet proved (the ledger lists these) -/

/-- rung-fleet `a-spend-cap-stops-and-says-why` (the stop): a model call is only emitted while something is left, except the retry of the
call already in flight after a failure, which spends nothing new. -/
def CallsNeedBudget (C : Core) : Prop :=
  ∀ p s e, C.Inv p s → ∀ x ∈ (C.step p s e).2, ∀ r, x = .callLlm r → (∃ f, e = .llmFailed f) ∨ 0 < C.left s

end LungSpec.System
