module

public import LungSpec.Topology
/-! # The actor core and runtime routing (docs/decisions/0001-direction.md)

An actor is a pure `step : S → Event → S × List Effect`. It *requests* effects; the runtime
performs them. A `send` effect names only the destination and payload: the sender is stamped
by the runtime from the true origin, and delivery is gated by the channel rule.
-/
@[expose] public section

namespace LungSpec

/-- Why a turn stopped without an answer. Closed: every failure has exactly one kind
(mirrors rung's `FailureKind`). -/
inductive FailureKind where
  | contentPolicy | refusal | auth | forbidden | overflow | quota | config | provider
  | doomLoop | interrupted | budgetExhausted
  | providerStall  -- the model route did not answer within the call deadline, twice: the run ends, the worker is freed, the requester may retry later
  | oversized      -- an input exceeded the receiver's admission cap
  | notAccepting   -- the receiver has finished and takes no further input
  | queueFull      -- the receiver's queue for this class of input is full (decision 0009): nothing was taken, the sender may retry
  | off            -- the owner's off switch is set (`LungSpec.Off`): the call was refused before it was sent, and nothing restarts it
  deriving DecidableEq, Repr

/-- What kind of provider failure stopped or interrupted a call (mirrors rung's
`ProviderClass`). -/
inductive ProviderClass where
  | rateLimit | overloaded | transport | timeout | auth | quota | config | refused
  | overflow | invalid | output
  | interrupted   -- the call was lost (crash, shutdown): never retried, it may have been billed
  | off           -- the owner's off switch is set (`LungSpec.Off`): the call was not sent; never retried
  deriving DecidableEq, Repr

/-- A classified provider failure; `retryAfterMs` is the wait the provider asked for. -/
structure ProviderFailure where
  cls : ProviderClass
  retryAfterMs : Option Nat
  deriving DecidableEq, Repr

/-- Message payload: a handle into the out-of-line content store together with its size estimate
(fixed when the content is admitted and immutable after), or a failure report. The two spaces
are disjoint by construction. -/
inductive Payload where
  | ref (handle size : Nat)
  | failure (kind : FailureKind)
  deriving DecidableEq, Repr

/-- Estimated context cost of a payload (tokens). -/
def Payload.size : Payload → Nat
  | .ref _ s => s
  | .failure _ => 0

/-- One immutable block of an agent's context. -/
inductive Block where
  | user (src : ActorId) (payload : Payload)   -- an admitted input, with its stamped sender
  | assistant (payload : Payload)              -- the model's reply
  | elided (user : Bool) (src : Nat)           -- a bulky block replaced by a placeholder (a cache break); `src` is the store handle of its full content, so it can be recalled
  deriving DecidableEq, Repr

instance : Inhabited Block := ⟨.elided true 0⟩

/-- What an elided block costs in context: a one-line placeholder. -/
def elidedSize : Nat := 8

/-- The store handle of a payload's full content (a failure report has none: 0). -/
def Payload.handle : Payload → Nat
  | .ref h _ => h
  | .failure _ => 0

def Block.size : Block → Nat
  | .user _ p => p.size
  | .assistant p => p.size
  | .elided _ _ => elidedSize

/-- One model call as the runtime sees it. `context` is the whole prompt (append-only across an
agent's calls); `final` = the last allowed turn (tools off, text only); `delayMs` = wait before
sending (retry backoff; the runtime adds bounded jitter). -/
structure LlmReq where
  context : List Block
  final   : Bool
  delayMs : Nat
  epoch   : Nat   -- cache epoch: it rises exactly when the prompt may stop extending the previous one
  handoff : Bool := false   -- a compaction request (decision 0004): the reply is a note, not a turn
  summary : Bool := false   -- strategy: a neutral summary (true) or the agent's own forward-looking handoff (false)
  deriving DecidableEq, Repr

/-- How the outside world finishes a call. `usage` is what the call cost in budget units
(tokens); the agent debits at least one unit per reply. -/
inductive Completion where
  | reply (text : Payload) (usage : Nat)
  | failed (f : ProviderFailure)
  deriving DecidableEq, Repr

/-- What an agent may request. Note: no sender field. -/
inductive Effect where
  | send (to : ActorId) (payload : Payload)
  | callLlm (req : LlmReq)

/-- What the runtime hands to an actor. `sender` is stamped by the runtime. -/
structure Envelope where
  sender  : ActorId
  payload : Payload

/-- Why a send was not delivered. Typed, so a sender can tell a forbidden channel from a full
mailbox (and know that a retry of the latter cannot duplicate: nothing was queued). -/
inductive RefuseReason where
  | noChannel   -- the channel rule forbids it
  | full        -- the destination mailbox is at capacity
  deriving DecidableEq, Repr

/-- Events raised by the runtime itself, never by another agent. -/
inductive SysEvent where
  | refused (to : ActorId) (payload : Payload) (reason : RefuseReason)  -- a send of ours was not delivered
  | llmReply (text : Payload) (usage : Nat)
  | llmFailed (f : ProviderFailure)

inductive Event where
  | deliver (e : Envelope)
  | sys (s : SysEvent)
  | cancel      -- the actor was asked to stop (sticky flag in the world, highest priority)

/-- Total update of a function at one point. -/
def upd {β : Type} (f : ActorId → β) (k : ActorId) (v : β) : ActorId → β :=
  fun x => if x = k then v else f x

/-- All actors' private state, mailboxes, runtime-event queues, and the (at most one) LLM
request each actor has in flight. -/
structure World (S : Type) where
  state : ActorId → S
  mail  : ActorId → List Envelope
  sys   : ActorId → List SysEvent
  llm   : ActorId → Option LlmReq
  cancel : ActorId → Bool   -- sticky: set by a cancel request, cleared when the actor handles it

/-- Soundness: every queued envelope came over a channel the rule allows. -/
def Sound {S : Type} (t : Topology) (w : World S) : Prop :=
  ∀ a e, e ∈ w.mail a → MayTalk t e.sender a

/-- Boundedness: no mailbox or runtime-event queue holds more than `cap` entries. -/
def Bounded {S : Type} (cap : Nat) (w : World S) : Prop :=
  (∀ a, (w.mail a).length ≤ cap) ∧ (∀ a, (w.sys a).length ≤ cap)

/-- Queue a refusal notice for `a`. Refusals leave one slot free so a completion always fits;
if even that is full the notice is dropped (an actor flooding itself loses its own notices). -/
def pushRefusal {S : Type} (cap : Nat) (w : World S) (a : ActorId) (s : SysEvent) : World S :=
  if (w.sys a).length + 1 < cap then { w with sys := upd w.sys a (w.sys a ++ [s]) } else w

/-- The runtime performs one effect requested by `origin`. A send is delivered, stamped with
`origin`, iff the channel rule allows it and the destination has room; otherwise the origin is
told (`refused`). An LLM call is accepted if none is in flight; otherwise `llmFailed`. -/
def perform {S : Type} (t : Topology) (cap : Nat) (origin : ActorId) (w : World S) :
    Effect → World S
  | .send to p =>
    if MayTalk t origin to ∧ (w.mail to).length < cap then
      { w with mail := upd w.mail to (w.mail to ++ [⟨origin, p⟩]) }
    else pushRefusal cap w origin (.refused to p (if MayTalk t origin to then .full else .noChannel))
  | .callLlm r =>
    match w.llm origin with
    | none => { w with llm := upd w.llm origin (some r) }
    | some _ => pushRefusal cap w origin (.llmFailed ⟨.config, none⟩)

/-- The outside world finishes `a`'s LLM call (a reply or a classified failure): the
request is cleared and a runtime event is queued. Completion always has room (see
`pushRefusal`'s reserved slot, proven in the loop spec). -/
def llmComplete {S : Type} (cap : Nat) (w : World S) (a : ActorId) (r : Completion) :
    World S :=
  match w.llm a with
  | none => w
  | some _ =>
    let w1 : World S := { w with llm := upd w.llm a none }
    if (w1.sys a).length < cap then
      { w1 with sys := upd w1.sys a (w1.sys a ++
          [match r with | .reply x u => .llmReply x u | .failed f => .llmFailed f]) }
    else w1

/-- Run one actor on its next event: a pending cancel first (it must not wait behind queued work
and cannot be lost to a full queue: it is a flag, not a queue entry), then runtime events, then mail;
no-op if there is none. -/
def runOne {S : Type} (step : S → Event → S × List Effect) (t : Topology) (cap : Nat)
    (w : World S) (a : ActorId) : World S :=
  let run (ev : Event) (w1 : World S) : World S :=
    let r := step (w.state a) ev
    r.2.foldl (perform t cap a) { w1 with state := upd w.state a r.1 }
  if w.cancel a = true then run .cancel { w with cancel := upd w.cancel a false }
  else
    match w.sys a, w.mail a with
    | s :: rest, _ => run (.sys s) { w with sys := upd w.sys a rest }
    | [], e :: rest => run (.deliver e) { w with mail := upd w.mail a rest }
    | [], [] => w

/-- Ask `a` to stop: sets its sticky cancel flag (idempotent; always succeeds). -/
def requestCancel {S : Type} (w : World S) (a : ActorId) : World S :=
  { w with cancel := upd w.cancel a true }

theorem pushRefusal_mail {S : Type} (cap : Nat) (w : World S) (a : ActorId) (s : SysEvent) :
    (pushRefusal cap w a s).mail = w.mail := by
  unfold pushRefusal; split <;> rfl

theorem pushRefusal_bounded {S : Type} {cap : Nat} {w : World S} (hb : Bounded cap w)
    (a : ActorId) (s : SysEvent) : Bounded cap (pushRefusal cap w a s) := by
  unfold pushRefusal
  split
  · rename_i h
    refine ⟨hb.1, fun b => ?_⟩
    simp only [upd]
    by_cases hba : b = a
    · subst hba; simp only [ite_true, List.length_append, List.length_singleton]; omega
    · simpa [hba] using hb.2 b
  · exact hb

/-- A send the channel rule forbids is never queued. -/
theorem perform_refused {S : Type} {t : Topology} {cap : Nat} {a to : ActorId} {p : Payload}
    (w : World S) (h : ¬ MayTalk t a to) : (perform t cap a w (.send to p)).mail = w.mail := by
  simp [perform, h, pushRefusal_mail]

/-- A send to a full mailbox is never queued. -/
theorem perform_full {S : Type} {t : Topology} {cap : Nat} {a to : ActorId} {p : Payload}
    (w : World S) (h : ¬ (w.mail to).length < cap) :
    (perform t cap a w (.send to p)).mail = w.mail := by
  simp [perform, h, pushRefusal_mail]

/-- The origin is told about a refused send (when its notice queue has room). -/
theorem perform_refusal_notified {S : Type} {t : Topology} {cap : Nat} {a to : ActorId}
    {p : Payload} (w : World S) (h : ¬ (MayTalk t a to ∧ (w.mail to).length < cap))
    (hr : (w.sys a).length + 1 < cap) :
    (perform t cap a w (.send to p)).sys a =
      w.sys a ++ [.refused to p (if MayTalk t a to then .full else .noChannel)] := by
  simp only [perform, h, ite_false, pushRefusal, hr, ite_true, upd]

/-- A delivered send is stamped with its true origin and was permitted by the rule. -/
theorem perform_delivers {S : Type} {t : Topology} {cap : Nat} {a to : ActorId} {p : Payload}
    (w : World S) (h : MayTalk t a to) (hr : (w.mail to).length < cap) :
    (perform t cap a w (.send to p)).mail to = w.mail to ++ [⟨a, p⟩] := by
  simp [perform, h, hr, upd]

/-- A send is all-or-nothing: either every mailbox is unchanged (it was refused) or exactly one
envelope, stamped with the origin, was appended to the destination. It can never duplicate. -/
theorem perform_send_all_or_nothing {S : Type} {t : Topology} {cap : Nat} {a to : ActorId}
    {p : Payload} (w : World S) :
    (perform t cap a w (.send to p)).mail = w.mail ∨
    (perform t cap a w (.send to p)).mail = upd w.mail to (w.mail to ++ [⟨a, p⟩]) := by
  by_cases h : MayTalk t a to ∧ (w.mail to).length < cap
  · right; simp [perform, h.1, h.2]
  · left; simp only [perform, h, ite_false, pushRefusal_mail]

theorem perform_sound {S : Type} {t : Topology} {cap : Nat} {a : ActorId} {w : World S}
    (hs : Sound t w) (eff : Effect) : Sound t (perform t cap a w eff) := by
  cases eff with
  | send to p =>
    by_cases h : MayTalk t a to ∧ (w.mail to).length < cap
    · intro b e hb
      simp only [perform, h.1, h.2, and_self, ite_true, upd] at hb
      by_cases hbt : b = to
      · subst hbt
        simp only [ite_true, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact hs b e hb
        · exact h.1
      · simp only [hbt, ite_false] at hb
        exact hs b e hb
    · intro b e hb
      simp only [perform, h, ite_false, pushRefusal_mail] at hb
      exact hs b e hb
  | callLlm p =>
    intro b e hb
    simp only [perform] at hb
    split at hb
    · exact hs b e hb
    · rw [pushRefusal_mail] at hb; exact hs b e hb

/-- Delivery never overfills a mailbox or queue. -/
theorem perform_bounded {S : Type} {t : Topology} {cap : Nat} {a : ActorId} {w : World S}
    (hb : Bounded cap w) (eff : Effect) : Bounded cap (perform t cap a w eff) := by
  cases eff with
  | send to p =>
    by_cases h : MayTalk t a to ∧ (w.mail to).length < cap
    · refine ⟨fun b => ?_, fun b => ?_⟩
      · simp only [perform, h.1, h.2, and_self, ite_true, upd]
        by_cases hbt : b = to
        · subst hbt; simp only [ite_true, List.length_append, List.length_singleton]; omega
        · simpa [hbt] using hb.1 b
      · simp only [perform, h.1, h.2, and_self, ite_true]; exact hb.2 b
    · simp only [perform, h, ite_false]
      exact pushRefusal_bounded hb _ _
  | callLlm p =>
    simp only [perform]
    split
    · exact ⟨hb.1, hb.2⟩
    · exact pushRefusal_bounded hb _ _

theorem foldl_perform_sound {S : Type} {t : Topology} {cap : Nat} {a : ActorId}
    (effs : List Effect) :
    ∀ {w : World S}, Sound t w → Sound t (effs.foldl (perform t cap a) w) := by
  induction effs with
  | nil => intro w hs; exact hs
  | cons eff rest ih => intro w hs; exact ih (perform_sound hs eff)

theorem foldl_perform_bounded {S : Type} {t : Topology} {cap : Nat} {a : ActorId}
    (effs : List Effect) :
    ∀ {w : World S}, Bounded cap w → Bounded cap (effs.foldl (perform t cap a) w) := by
  induction effs with
  | nil => intro w hb; exact hb
  | cons eff rest ih => intro w hb; exact ih (perform_bounded hb eff)

/-- The runtime preserves soundness: whatever an actor's `step` does, every message that ever
sits in a mailbox arrived over an allowed channel with its true sender stamped. -/
theorem runOne_sound {S : Type} (step : S → Event → S × List Effect) {t : Topology}
    {cap : Nat} {w : World S} (hs : Sound t w) (a : ActorId) :
    Sound t (runOne step t cap w a) := by
  unfold runOne
  split
  · apply foldl_perform_sound
    intro b e hb; exact hs b e hb
  · split
    · apply foldl_perform_sound
      intro b e hb; exact hs b e hb
    · rename_i e rest hm
      apply foldl_perform_sound
      intro b e' hb
      simp only [upd] at hb
      by_cases hba : b = a
      · subst hba
        simp only [ite_true] at hb
        exact hs b e' (by rw [hm]; exact List.mem_cons_of_mem _ hb)
      · simp only [hba, ite_false] at hb
        exact hs b e' hb
    · exact hs

/-- The runtime preserves boundedness: no mailbox or queue ever exceeds `cap`. -/
theorem runOne_bounded {S : Type} (step : S → Event → S × List Effect) {t : Topology}
    {cap : Nat} {w : World S} (hb : Bounded cap w) (a : ActorId) :
    Bounded cap (runOne step t cap w a) := by
  unfold runOne
  split
  · apply foldl_perform_bounded
    exact hb
  · split
    · rename_i s rest hs
      apply foldl_perform_bounded
      refine ⟨hb.1, fun b => ?_⟩
      simp only [upd]
      by_cases hba : b = a
      · subst hba
        have := hb.2 b
        rw [hs] at this
        simpa using Nat.le_of_succ_le this
      · simpa [hba] using hb.2 b
    · rename_i e rest hs hm
      apply foldl_perform_bounded
      refine ⟨fun b => ?_, hb.2⟩
      simp only [upd]
      by_cases hba : b = a
      · subst hba
        have := hb.1 b
        rw [hm] at this
        simpa using Nat.le_of_succ_le this
      · simpa [hba] using hb.1 b
    · exact hb

theorem llmComplete_mail {S : Type} (cap : Nat) (w : World S) (a : ActorId) (r : Completion) :
    (llmComplete cap w a r).mail = w.mail := by
  unfold llmComplete; split
  · rfl
  · dsimp only; split <;> rfl

/-- The outside world's completion cannot break soundness or boundedness. -/
theorem llmComplete_sound {S : Type} {t : Topology} {cap : Nat} {w : World S}
    (hs : Sound t w) (a : ActorId) (r : Completion) : Sound t (llmComplete cap w a r) := by
  intro b e hb; rw [llmComplete_mail] at hb; exact hs b e hb

theorem llmComplete_bounded {S : Type} {cap : Nat} {w : World S} (hb : Bounded cap w)
    (a : ActorId) (r : Completion) : Bounded cap (llmComplete cap w a r) := by
  refine ⟨fun b => by rw [llmComplete_mail]; exact hb.1 b, fun b => ?_⟩
  unfold llmComplete
  split
  · exact hb.2 b
  · dsimp only
    split
    · rename_i h
      simp only [upd]
      by_cases hba : b = a
      · subst hba; simp only [ite_true, List.length_append, List.length_singleton]; omega
      · simp only [hba, ite_false]; exact hb.2 b
    · exact hb.2 b

/-! ## Non-vacuity witnesses -/

private def sampleWorld : World Unit where
  state _ := ()
  mail a := if a = 2 then [⟨3, .ref 1 10⟩] else []
  sys _ := []
  llm a := if a = 2 then some { context := [], final := false, delayMs := 0, epoch := 0 } else none
  cancel _ := false

private def fullWorld : World Unit where
  state _ := ()
  mail a := if a = 3 then [⟨2, .ref 1 10⟩] else []
  sys _ := []
  llm _ := none
  cancel _ := false

private def noopStep (_ : Unit) (_ : Event) : Unit × List Effect := ((), [])

/-- Non-vacuity: `Sound skeleton sampleWorld` and `Bounded 2 sampleWorld` hold on a non-empty world. -/
example : Sound skeleton sampleWorld ∧ Bounded 2 sampleWorld := by
  refine ⟨fun a e he => ?_, fun a => ?_, fun a => ?_⟩
  · simp only [sampleWorld] at he
    split at he
    · subst_vars; simp only [List.mem_singleton] at he; subst he; decide
    · simp at he
  · simp only [sampleWorld]; split <;> simp
  · simp [sampleWorld]

/-- Non-vacuity: `perform_refused` and `perform_refusal_notified` hypotheses hold (`4` cannot talk to `5` in `skeleton`). -/
example : ¬ MayTalk skeleton 4 5 ∧ (sampleWorld.sys 4).length + 1 < 2 ∧
    (perform skeleton 2 4 sampleWorld (.send 5 (.ref 2 5))).sys 4 =
      [.refused 5 (.ref 2 5) .noChannel] := by
  refine ⟨by decide, by simp [sampleWorld], ?_⟩
  have h : ¬ MayTalk skeleton 4 5 := by decide
  simp [perform, h, pushRefusal, sampleWorld, upd]

/-- Non-vacuity: `perform_full` hypothesis holds (`fullWorld.mail 3` is at capacity `1`). -/
example : ¬ (fullWorld.mail 3).length < 1 ∧
    (perform skeleton 1 2 fullWorld (.send 3 (.ref 2 5))).mail = fullWorld.mail := by
  refine ⟨by simp [fullWorld], ?_⟩
  simp [perform, fullWorld, pushRefusal]

/-- Non-vacuity: `perform_delivers` hypotheses hold (`2` and `3` are sibling stewards). -/
example : MayTalk skeleton 2 3 ∧ (sampleWorld.mail 3).length < 2 ∧
    (perform skeleton 2 2 sampleWorld (.send 3 (.ref 2 5))).mail 3 = [⟨2, .ref 2 5⟩] := by
  refine ⟨by decide, by simp [sampleWorld], ?_⟩
  have h : MayTalk skeleton 2 3 := by decide
  simp [perform, h, sampleWorld, upd]

/-- Non-vacuity: `runOne` and `llmComplete` preserve `Sound` and `Bounded` on `sampleWorld`. -/
example : Sound skeleton (runOne noopStep skeleton 2 sampleWorld 2) ∧
    Bounded 2 (llmComplete 2 sampleWorld 2 (.reply (.ref 9 4) 1)) := by
  have hs : Sound skeleton sampleWorld := by
    intro a e he
    simp only [sampleWorld] at he
    split at he
    · subst_vars; simp only [List.mem_singleton] at he; subst he; decide
    · simp at he
  have hb : Bounded 2 sampleWorld := by
    refine ⟨fun a => ?_, fun a => ?_⟩
    · simp only [sampleWorld]; split <;> simp
    · simp [sampleWorld]
  exact ⟨runOne_sound noopStep hs 2, llmComplete_bounded hb 2 (.reply (.ref 9 4) 1)⟩

end LungSpec

end