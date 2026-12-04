import LungSpec.InboxIntake
import LungSpec.Persist
/-! # The host loop, as a pure step (decision 0007: the driver shrinks to handlers)

The interpreter's loop used to hold its ordering in code: poll the inbox, put what it accepted ahead of the queue, take the first
event, run the machine, record the input before anything else, acknowledge the inbox item after the record, hand model calls and
tool batches to their handlers, queue what they answer at the back. `hostStep` is that, pure. It returns the **actions** the
interpreter must perform, in order, and the interpreter does nothing else; "journal before effect" and "acknowledge after record"
become theorems about the action list, and the interpreter's whole obligation is to perform the list in order. -/
namespace LungSpec.System
open LungSpec

/-- What the interpreter performs. -/
inductive HostAct where
  | record (e : SEvent) (src : Option String)   -- write the input event (and the inbox id it accepts) to the journal
  | ack (id : String)                           -- let the inbox forget an item
  | callLlm (r : LlmReq)
  | runTools (b : List ToolCall)
  | report (p : Payload)                        -- the agent's word to its commissioner
  | gate (reply : Payload)                      -- have the verifier judge this finish

def HostAct.isRecord : HostAct → Bool
  | .record .. => true
  | _ => false

/-- The actions for one step's effects. The step's first effect is the record of its input (`journaled`); the item it admits is
acknowledged right after it. -/
def actsOf (src : Option String) : List SEffect → List HostAct
  | [] => []
  | .persist ev :: rest => HostAct.record ev src :: (match src with | some i => [HostAct.ack i] | none => []) ++ actsOf src rest
  | .callLlm r :: rest => HostAct.callLlm r :: actsOf src rest
  | .runTools b :: rest => HostAct.runTools b :: actsOf src rest
  | .send _ p :: rest => HostAct.report p :: actsOf src rest
  | .gate r :: rest => HostAct.gate r :: actsOf src rest
  | _ :: rest => actsOf src rest

structure Host where
  turn  : Turn
  queue : List (SEvent × Option String)      -- events to process, each with the inbox id it admits, if any

/-- The journaled turn machine's step, written directly. It is `(journaled turnCore).step` (`hostTurn_eq`), but a plain function: going through the
`Core` record made the compiler fetch the step out of a closure at run time (an indirect call per step) because it cannot see through a structure
built by `journaled`. -/
def hostTurn (p : Profile) (t : Turn) (e : SEvent) : Turn × List SEffect :=
  let r := turnStep p t e
  (r.1, SEffect.persist e :: r.2)

theorem hostTurn_eq (p : Profile) (t : Turn) (e : SEvent) : hostTurn p t e = (journaled turnCore).step p t e := rfl

/-- Recovery's replay of the journaled turn machine, written directly (`replayHost_eq`): the same fold as `replay (journaled turnCore)` without the `Core` record. -/
def replayHost (p : Profile) (es : List SEvent) : Turn :=
  es.foldl (fun t e => (hostTurn p t e).1) { agent := agentInit p }

theorem replayHost_eq (p : Profile) (es : List SEvent) : replayHost p es = replay (journaled turnCore) p es := rfl

/-- One iteration: freshly admitted inbox events go ahead of the queue; the first event is run through the journaled machine. -/
def hostStep (p : Profile) (h : Host) (fresh : List (SEvent × Option String)) : Option (Host × List HostAct) :=
  match fresh ++ h.queue with
  | [] => none
  | (e, src) :: rest =>
    let r := hostTurn p h.turn e
    some ({ turn := r.1, queue := rest }, actsOf src r.2)

/-- What the handlers answered goes to the back of the queue. -/
def Host.enqueue (h : Host) (es : List (SEvent × Option String)) : Host := { h with queue := h.queue ++ es }

theorem hostStep_split (p : Profile) (h h' : Host) (fresh : List (SEvent × Option String)) (acts : List HostAct)
    (hs : hostStep p h fresh = some (h', acts)) :
    ∃ e src rest, fresh ++ h.queue = (e, src) :: rest ∧ h'.queue = rest ∧
      h'.turn = (turnStep p h.turn e).1 ∧
      acts = HostAct.record e src :: (match src with | some i => [HostAct.ack i] | none => []) ++ actsOf src (turnStep p h.turn e).2 := by
  unfold hostStep at hs
  split at hs
  · simp at hs
  · rename_i e src rest hq
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨e, src, rest, hq, rfl, rfl, by simp only [hostTurn, actsOf]⟩

/-- **Nothing is lost or repeated.** The event taken, and the new queue, are exactly the old queue with the fresh events in front. -/
theorem hostStep_queue (p : Profile) (h h' : Host) (fresh : List (SEvent × Option String)) (acts : List HostAct)
    (hs : hostStep p h fresh = some (h', acts)) :
    ∃ e src, fresh ++ h.queue = (e, src) :: h'.queue := by
  obtain ⟨e, src, rest, hq, hq', _⟩ := hostStep_split p h h' fresh acts hs
  exact ⟨e, src, by rw [hq, hq']⟩

/-- **A steer goes ahead of what is already queued.** With fresh events, the one taken is the first fresh event, so an input from the
inbox is buffered before a model reply that was waiting. -/
theorem hostStep_fresh_first (p : Profile) (h h' : Host) (f : SEvent × Option String) (fs : List (SEvent × Option String))
    (acts : List HostAct) (hs : hostStep p h (f :: fs) = some (h', acts)) :
    acts.head? = some (HostAct.record f.1 f.2) := by
  obtain ⟨e, src, rest, hq, _, _, ha⟩ := hostStep_split p h h' _ acts hs
  obtain ⟨e0, s0⟩ := f
  have : (e0, s0) :: (fs ++ h.queue) = (e, src) :: rest := by simpa using hq
  simp only [List.cons.injEq, Prod.mk.injEq] at this
  obtain ⟨⟨rfl, rfl⟩, _⟩ := this
  subst ha
  simp

/-- **Journal before effect, as a theorem.** The first action of every step is the record of its input. -/
theorem hostStep_record_first (p : Profile) (h h' : Host) (fresh : List (SEvent × Option String)) (acts : List HostAct)
    (hs : hostStep p h fresh = some (h', acts)) :
    ∃ e src, acts.head? = some (HostAct.record e src) ∧ fresh ++ h.queue = (e, src) :: h'.queue := by
  obtain ⟨e, src, rest, hq, hq', _, ha⟩ := hostStep_split p h h' fresh acts hs
  exact ⟨e, src, by subst ha; simp, by rw [hq, hq']⟩

/-- **Acknowledge after record.** The inbox item an event admits is acknowledged immediately after the record that holds its id, and
no other item is ever acknowledged. -/
theorem hostStep_ack (p : Profile) (h h' : Host) (fresh : List (SEvent × Option String)) (acts : List HostAct)
    (hs : hostStep p h fresh = some (h', acts)) :
    ∃ e src, acts.head? = some (HostAct.record e src) ∧
      (∀ i, src = some i → (acts.drop 1).head? = some (HostAct.ack i)) := by
  obtain ⟨e, src, rest, hq, hq', _, ha⟩ := hostStep_split p h h' fresh acts hs
  refine ⟨e, src, by subst ha; simp, ?_⟩
  intro i hi
  subst ha hi
  simp

/-- **A spilled follow-up is journaled and accepted, never refused.** When the hot follow-up buffer
is full, the delivery is *recorded first* (so replay reproduces the exact `spilled` handle list), its
inbox item is acknowledged after the record, the handle is appended to `follow.spilled`, and no
`queueFull` refusal is reported. -/
theorem spill_is_journaled (p : Profile) (h : Host) (fresh : List (SEvent × Option String)) (ch : Channel) (hch : ch ≠ .observer)
    (e : Envelope) (src : Option String) (rest : List (SEvent × Option String))
    (hq : fresh ++ h.queue = (.deliver ch e, src) :: rest)
    (hph : h.turn.agent.phase = .awaitLlm) (hs : e.payload.size ≤ h.turn.agent.admitCap) (hp : e.sender ≠ h.turn.agent.parent)
    (hfull : ¬ (h.turn.agent.follow.hot.length < h.turn.agent.follow.hotCap ∧ h.turn.agent.follow.spilled.isEmpty)) :
    ∃ h', hostStep p h fresh = some (h',
      HostAct.record (.deliver ch e) src :: (src.elim [] fun i => [HostAct.ack i])) ∧
      h'.queue = rest ∧
      h'.turn.agent.follow.spilled = h.turn.agent.follow.spilled ++ [e.payload.handle] := by
  unfold hostStep
  rw [hq]
  have ⟨hsp, _, heff⟩ := followup_spills_when_full p h.turn ch hch e hph hs hp hfull
  refine ⟨{ turn := (turnStep p h.turn (.deliver ch e)).1, queue := rest }, ?_, rfl, hsp⟩
  simp only [hostTurn, heff, actsOf]
  cases src <;> simp

theorem actsOf_no_record (src : Option String) : ∀ (effs : List SEffect), (∀ x ∈ effs, ∀ ev, x ≠ SEffect.persist ev) →
    ∀ a ∈ actsOf src effs, a.isRecord = false := by
  intro effs
  induction effs with
  | nil => intro _ a ha; simp [actsOf] at ha
  | cons x xs ih =>
    intro hno a ha
    have hrest : ∀ y ∈ xs, ∀ ev, y ≠ SEffect.persist ev := fun y hy => hno y (List.mem_cons_of_mem _ hy)
    cases x with
    | persist ev => exact absurd rfl (hno _ (by simp) ev)
    | send to p' => simp only [actsOf, List.mem_cons] at ha; rcases ha with rfl | ha; rfl; exact ih hrest a ha
    | callLlm r => simp only [actsOf, List.mem_cons] at ha; rcases ha with rfl | ha; rfl; exact ih hrest a ha
    | runTools b => simp only [actsOf, List.mem_cons] at ha; rcases ha with rfl | ha; rfl; exact ih hrest a ha
    | memory op => simp only [actsOf] at ha; exact ih hrest a ha
    | timer t => simp only [actsOf] at ha; exact ih hrest a ha
    | commission q b => simp only [actsOf] at ha; exact ih hrest a ha
    | gate r => simp only [actsOf, List.mem_cons] at ha; rcases ha with rfl | ha; rfl; exact ih hrest a ha

/-- **Exactly one record per step**, so the journal holds each processed event once. -/
theorem hostStep_one_record (p : Profile) (h h' : Host) (fresh : List (SEvent × Option String)) (acts : List HostAct)
    (hs : hostStep p h fresh = some (h', acts)) : (acts.filter HostAct.isRecord).length = 1 := by
  obtain ⟨e, src, rest, hq, hq', _, ha⟩ := hostStep_split p h h' fresh acts hs
  have hno : ∀ x ∈ (turnStep p h.turn e).2, ∀ ev, x ≠ SEffect.persist ev := by
    intro x hx ev hxe
    rcases turnStep_effOk p h.turn e x hx with ⟨a, b, rfl⟩ | ⟨r, rfl⟩ | ⟨b, rfl, _⟩ | ⟨r, rfl, _⟩ <;> cases hxe
  have hrec := actsOf_no_record src _ hno
  have hnil : ((actsOf src (turnStep p h.turn e).2).filter HostAct.isRecord) = [] :=
    List.filter_eq_nil_iff.mpr (fun a ha => by simp [hrec a ha])
  subst ha
  cases src with
  | none =>
    dsimp only
    rw [List.cons_append, List.nil_append, List.filter_cons_of_pos (by simp [HostAct.isRecord])]
    simp [hnil]
  | some i =>
    dsimp only
    rw [List.cons_append, List.cons_append, List.nil_append, List.filter_cons_of_pos (by simp [HostAct.isRecord]),
      List.filter_cons_of_neg (by simp [HostAct.isRecord])]
    simp [hnil]

/-! ## The recorded events determine the state, through the driver's own loop -/

/-- The turn is the machine replayed over the recorded events. -/
def Consistent (p : Profile) (log : List SEvent) (h : Host) : Prop :=
  replay turnCore p log = h.turn

theorem replay_snoc (C : Core) (p : Profile) (log : List SEvent) (e : SEvent) :
    replay C p (log ++ [e]) = (C.step p (replay C p log) e).1 := by
  simp [replay, List.foldl_append]

/-- **Recovery is exact for the loop as well.** Each step records exactly the event it processed, and the state after it is the
machine replayed over the log with that event added. So from any consistent start, the log the interpreter writes replays to the state
the interpreter holds: recovery needs nothing from the queue or the handlers. -/
theorem hostStep_consistent (p : Profile) (h h' : Host) (log : List SEvent) (fresh : List (SEvent × Option String))
    (acts : List HostAct) (hs : hostStep p h fresh = some (h', acts)) (hc : Consistent p log h) :
    ∃ e src, acts.head? = some (HostAct.record e src) ∧ Consistent p (log ++ [e]) h' := by
  obtain ⟨e, src, rest, hq, hq', ht, ha⟩ := hostStep_split p h h' fresh acts hs
  refine ⟨e, src, by subst ha; simp, ?_⟩
  unfold Consistent at hc ⊢
  rw [replay_snoc, hc, ht]
  rfl

end LungSpec.System
