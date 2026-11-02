import LungSpec.Turn
/-! # The journal as a port, and journal-before-effect by construction (decision 0007, sections 8 and 11)

`LogPort` is the contract any journal backend (a file with a hash chain, SQLite, a replicated log, a ledger) promises; the
theorems below hold for **every** backend that keeps it. `journaled C` is any core with the one extra duty that makes recovery
possible: every step's first effect is to record the input event, and the step's other effects wait for that record's
acknowledgement (a promise of the interpreter, stated in `HandlerSpec`). Recovery is then a fold of the machine over the log. -/
namespace LungSpec.System
open LungSpec

/-- The journal port's contract. A log is read as the events appended, in order. -/
structure LogPort where
  Log   : Type
  empty : Log
  append : Log → SEvent → Log           -- returns when the entry is durable (the acknowledgement)
  read  : Log → List SEvent
  crash : Log → Log                     -- power loss between operations
  head  : Log → Nat                     -- a digest that binds the whole prefix
  read_empty  : read empty = []
  append_read : ∀ l e, read (append l e) = read l ++ [e]            -- total order, nothing else added or lost
  durable     : ∀ l, read (crash l) = read l                        -- an acknowledged entry survives a crash
  head_binds  : ∀ l m, head l = head m → read l = read m            -- the backend's integrity claim (for a hash chain: collision resistance, an assumption of the implementation)

/-- Any core, journaled: the first effect of every step records the input event. -/
def journaled (C : Core) : Core where
  State := C.State
  init := C.init
  step p s e := ((C.step p s e).1, SEffect.persist e :: (C.step p s e).2)
  policy := { permitted := fun p s x => match x with | .persist _ => True | _ => C.policy.permitted p s x }
  Inv := C.Inv
  left := C.left
  inv_init := C.inv_init
  left_init := C.left_init
  inv_step := C.inv_step
  effects_permitted := fun p s e h x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · trivial
    · have := C.effects_permitted p s e h x hx
      cases x <;> first | exact this | trivial
  an_observer_cannot_prompt := fun p s env h x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact C.an_observer_cannot_prompt p s env h x hx
  left_step := C.left_step
  commission_is_a_kid := fun p s e h x hx q b hxb => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · cases hxb
    · exact C.commission_is_a_kid p s e h x hx q b hxb
  cancel_starts_nothing := fun p s h x hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact C.cancel_starts_nothing p s h x hx

/-- **Journal-before-effect.** The first effect of every step is the record of its input. -/
theorem journaled_persists_first (C : Core) (p : Profile) (s : C.State) (e : SEvent) :
    ((journaled C).step p s e).2.head? = some (SEffect.persist e) := rfl

/-- The journal records the whole input, and the wrapper changes nothing else: the same state, the same effects after it. -/
theorem journaled_step_state (C : Core) (p : Profile) (s : C.State) (e : SEvent) :
    ((journaled C).step p s e).1 = (C.step p s e).1 := rfl

theorem journaled_step_effects (C : Core) (p : Profile) (s : C.State) (e : SEvent) :
    ((journaled C).step p s e).2 = SEffect.persist e :: (C.step p s e).2 := rfl

/-! ## Recovery is a fold -/

/-- The state the machine reaches from its start by taking these events in order. -/
def replay (C : Core) (p : Profile) (es : List SEvent) : C.State :=
  es.foldl (fun s e => (C.step p s e).1) (C.init p)

def logAll (L : LogPort) (es : List SEvent) : L.Log := es.foldl L.append L.empty

theorem read_logAll (L : LogPort) (es : List SEvent) : L.read (logAll L es) = es := by
  suffices ∀ (l : L.Log) (es : List SEvent), L.read (es.foldl L.append l) = L.read l ++ es by
    simpa [logAll, L.read_empty] using this L.empty es
  intro l es
  induction es generalizing l with
  | nil => simp
  | cons e es ih => simp [List.foldl_cons, ih, L.append_read]

/-- **Recovery reproduces the live state.** Whatever backend, once every event has been acknowledged, a crash and a replay of
what the log returns reach exactly the state the running machine had. -/
theorem recover_eq (L : LogPort) (C : Core) (p : Profile) (es : List SEvent) :
    replay C p (L.read (L.crash (logAll L es))) = replay C p es := by
  rw [L.durable, read_logAll]

/-- The journaled machine reaches the same states as the bare one, so recovery of either is the same fold. -/
theorem journaled_replay (C : Core) (p : Profile) (es : List SEvent) :
    replay (journaled C) p es = replay C p es := rfl

/-- Two logs with the same head are the same log (integrity), so a verified head pins the state a replay reaches. -/
theorem head_pins_state (L : LogPort) (C : Core) (p : Profile) (l m : L.Log) (h : L.head l = L.head m) :
    replay C p (L.read l) = replay C p (L.read m) := by
  rw [L.head_binds l m h]

/-- The system theorem still holds for the journaled machine (it is a `Core`). -/
theorem journaled_inv_reach (C : Core) (p : Profile) (hp : p.Wf) {s : C.State} (h : Reach (journaled C) p s) :
    C.Inv p s := reach_inv (journaled C) p hp h

/-- And so does the spend cap. -/
theorem journaled_left_within_cap (C : Core) (p : Profile) (hp : p.Wf) {s : C.State} (h : Reach (journaled C) p s) :
    C.left s ≤ p.limits.spendCap := reach_left_within_cap (journaled C) p hp h

/-! ## What recovery injects -/

/-- Nothing may wait on a call that died with the process. Recovery cancels the turn and fails each call that never answered
(`h`, `n` name the stored text that says so), or fails the model call that was in flight as `interrupted`: never re-issued, it
may have been billed. The settled turn then reports, it does not continue. -/
def Turn.settleEvents (t : Turn) (h n : Nat) : List SEvent :=
  if t.held.isSome then
    SEvent.cancel :: (t.batch.filter fun c => !(t.got.any (·.1.callId == c.id))).map fun c => SEvent.toolDone ⟨c.id, .failed⟩ h n
  else if t.agent.phase = .awaitLlm then [SEvent.llmFailed ⟨.interrupted, none⟩]
  else []

end LungSpec.System
