/-! # LungSpec.Pool: the work pool's item states, the fold of the queue log, the per-host claim step and the port laws.
Design: the work-pool report (revision 2, sections 4-16). Locked specification, UNWIRED: no `impl/` module imports it; the host agent's
dispatcher is later a handler of `choose` and of the port's `appendIf`. Total functions, an illegal event changes nothing. -/
namespace LungSpec.Pool

abbrev ItemId := Nat
abbrev HostId := Nat
abbrev Key    := String   -- a serialisation key: "file:spec/LungSpec/Wake.lean", "chain:approval-17", "lander:lung"
abbrev Label  := String   -- a capability: "lean", "gpu", "docker": an item NEEDS labels, a host HAS them

inductive Class | docs | impl | spec | tightening | loosening | trustedC | infra | scout
  deriving DecidableEq, Repr

structure Item where
  id         : ItemId
  project    : Nat
  cls        : Class         -- DECLARED class: an upper bound the diff must stay under
  priority   : Nat           -- bigger is more urgent
  enqueuedAt : Nat   -- the tick it was enqueued at
  keys       : List Key      -- serialisation keys (declared, plus the named files)
  deps       : List ItemId   -- every one must be `landed` before this runs
  weight     : Nat           -- in the unit of `Quals.capacity`
  needs      : List Label    -- capabilities the host must have; no credential is a qualification
  retries    : Nat           -- how many times a lost run is started again
  deriving DecidableEq, Repr

/-- What a host IS: stable, recorded in the queue. -/
structure Quals where
  id       : HostId
  capacity : Nat
  labels   : List Label
  draining : Bool := false
  deriving DecidableEq, Repr

/-- What a host reads about itself NOW: transient, never recorded, never makes an item unplaceable (a full disk is a guard, not an exclusion). -/
structure Local where
  now          : Nat             -- the tick, as this host reads it
  off          : Bool := false   -- `~/.lung/pool.off`
  loadPermille : Nat
  diskFreeGb   : Nat
  memFreeGb    : Nat

structure Params where
  quantum   : Nat   -- ticks of waiting worth one priority point (read as at least 1)
  patience  : Nat   -- ticks an item waits before a host stops deferring it to a lighter peer
  loadCeil  : Nat
  diskFloor : Nat
  memFloor  : Nat

/-- The transient guard of one host: pure in the host's own facts. -/
def ready (pr : Params) (me : Quals) (lc : Local) : Bool :=
  !lc.off && !me.draining && lc.loadPermille < pr.loadCeil && pr.diskFloor ≤ lc.diskFreeGb && pr.memFloor ≤ lc.memFreeGb

/-- The stable qualification: every needed label, and the item could ever fit. -/
def qualified (h : Quals) (it : Item) : Bool := it.needs.all (· ∈ h.labels) && it.weight ≤ h.capacity

inductive Gate | feasible | verifier | classCheck | validator | approval | lander
  deriving DecidableEq, Repr

def required : Class → List Gate
  | .scout => [.feasible, .classCheck]
  | .docs  => [.feasible, .verifier, .classCheck, .lander]
  | .impl  => [.feasible, .verifier, .classCheck, .validator, .lander]
  | .spec | .tightening | .infra | .loosening | .trustedC => [.feasible, .verifier, .classCheck, .validator, .approval, .lander]

structure Evidence where passed : List Gate deriving DecidableEq, Repr

def nextGate (c : Class) (ev : Evidence) : Option Gate := (required c).find? (· ∉ ev.passed)

inductive BlockKind | readOnlyPath | protectedPath | redBase | classExceeded | conflict | budget
  | lost | depFailed | unplaceable | gateFailed (g : Gate)
  deriving DecidableEq, Repr

/-- The typed outcome. `lost` is written by the host agent's own finally (dead beat) or by `reclaim`, never by a worker. -/
inductive Outcome
  | done (diff : Nat) | doneWithAssumptions (diff : Nat) | blocked (k : BlockKind) | needsClarification | lost
  deriving DecidableEq, Repr

/-- The holder: no lease, no expiry; a claim stands until its host reports or administration reclaims it. -/
structure Held where host : HostId deriving DecidableEq, Repr

inductive State
  | pending
  | claimed (w : Held)
  | running (w : Held)
  | gated   (w : Held) (ev : Evidence)
  | landed  (ev : Evidence)
  | blocked (k : BlockKind)
  | needsClarification
  | cancelled
  deriving DecidableEq, Repr

def State.holder? : State → Option Held
  | .claimed w | .running w | .gated w _ => some w
  | _ => none

def State.terminal : State → Bool
  | .landed _ | .blocked _ | .needsClarification | .cancelled => true
  | _ => false

structure Entry where
  item   : Item
  state  : State
  left   : Nat                 -- retries left
  lostOn : List HostId := []   -- hosts that lost it: they defer it to others for a while
  deriving DecidableEq, Repr

/-- The queue as a fold of the log; `ver` is the log's length, the version a compare-and-swap is taken against. -/
structure Queue where
  ver      : Nat
  registry : List Quals
  entries  : List Entry

def Queue.empty : Queue := ⟨0, [], []⟩

def Queue.find? (q : Queue) (id : ItemId) : Option Entry := q.entries.find? (·.item.id == id)
def Queue.host? (q : Queue) (h : HostId) : Option Quals := q.registry.find? (·.id == h)
def Queue.holder? (q : Queue) (id : ItemId) : Option HostId := (q.find? id).bind fun e => e.state.holder?.map (·.host)
def Queue.stateOf (q : Queue) (id : ItemId) : Option State := (q.find? id).map (·.state)
def Queue.landedIds (q : Queue) : List ItemId :=
  q.entries.filterMap fun e => match e.state with | .landed _ => some e.item.id | _ => none
def Queue.depsMet (q : Queue) (it : Item) : Bool := it.deps.all (· ∈ q.landedIds)
def Queue.heldKeys (q : Queue) : List Key := (q.entries.filter (·.state.holder?.isSome)).flatMap (·.item.keys)
def Queue.keysFree (q : Queue) (it : Item) : Bool := it.keys.all (· ∉ q.heldKeys)
/-- Weight host `h` carries, counted from the claims in the log (so every host computes the same number for every host). -/
def Queue.used (q : Queue) (h : HostId) : Nat :=
  (q.entries.map fun e => if e.state.holder?.map (·.host) == some h then e.item.weight else 0).sum
/-- Room on host `h` for `it` by what the queue records (the host's own load is the claimant's guard, not here). -/
def Queue.fitsNow (q : Queue) (h : Quals) (it : Item) : Bool := !h.draining && q.used h.id + it.weight ≤ h.capacity
/-- Can host `h` claim this entry now? The step re-checks it, so a stale or hostile claimant cannot break an invariant. -/
def Queue.canClaim (q : Queue) (e : Entry) (h : Quals) : Bool :=
  e.state == .pending && q.depsMet e.item && q.keysFree e.item && qualified h e.item && q.fitsNow h e.item

inductive Event
  | enqueue (i : Item)
  | register (h : Quals)
  | claim (id : ItemId) (h : HostId)
  | start (id : ItemId) (h : HostId)
  | report (id : ItemId) (h : HostId) (o : Outcome)
  | gate (id : ItemId) (h : HostId) (g : Gate) (ok : Bool)
  | reclaim (id : ItemId)
  | cancel (id : ItemId)
  | drain (h : HostId)
  | sweep
  deriving Repr

def Queue.set (q : Queue) (id : ItemId) (f : Entry → Entry) : Queue :=
  { q with entries := q.entries.map fun e => if e.item.id == id then f e else e }

/-- A lost run: back to pending while retries remain (remembering where), else blocked. -/
def Entry.lose (e : Entry) (h : HostId) : Entry :=
  if e.left > 0 then { e with state := .pending, left := e.left - 1, lostOn := h :: e.lostOn } else { e with state := .blocked .lost }

/-- Sweep: a pending item whose dependency can never land, or that NO REGISTERED HOST COULD EVER QUALIFY FOR, is blocked with a typed reason.
Load, disk and the off switch are not inputs: a transient guard never blocks an item. -/
def Queue.sweepEntry (q : Queue) (e : Entry) : Entry :=
  if e.state != .pending then e
  else if e.item.deps.any (fun d => match q.find? d with
            | some d' => d'.state.terminal && !(match d'.state with | .landed _ => true | _ => false)
            | none => true) then { e with state := .blocked .depFailed }
  else if !(q.registry.any fun H => qualified H e.item) then { e with state := .blocked .unplaceable }
  else e

def Queue.sweep (q : Queue) : Queue := { q with entries := q.entries.map q.sweepEntry }

def stepCore (q : Queue) : Event → Queue
  | .enqueue i =>
      if q.entries.any (·.item.id == i.id) then q else { q with entries := q.entries ++ [⟨i, .pending, i.retries, []⟩] }
  | .register H =>
      match q.host? H.id with
      | none   => { q with registry := q.registry ++ [H] }
      | some _ => if q.used H.id ≤ H.capacity then { q with registry := q.registry.map fun H' => if H'.id == H.id then H else H' } else q
  | .claim id h =>
      match q.find? id, q.host? h with
      | some e, some H => if q.canClaim e H then q.set id fun e => { e with state := .claimed ⟨h⟩ } else q
      | _, _ => q
  | .start id h =>
      match q.find? id with
      | some ⟨_, .claimed w, _, _⟩ => if w.host == h then q.set id fun e => { e with state := .running w } else q
      | _ => q
  | .report id h o =>
      match q.find? id with
      | some ⟨_, .running w, _, _⟩ =>
          if w.host != h then q else
          match o with
          | .done _ | .doneWithAssumptions _ => q.set id fun e => { e with state := .gated w ⟨[]⟩ }
          | .blocked k          => q.set id fun e => { e with state := .blocked k }
          | .needsClarification => q.set id fun e => { e with state := .needsClarification }
          | .lost               => q.set id fun e => e.lose h
      | some ⟨_, .claimed w, _, _⟩ =>   -- the worktree could not be made: only a loss can be reported from here
          if w.host == h && o == .lost then q.set id fun e => e.lose h else q
      | _ => q
  | .gate id h g ok =>
      match q.find? id with
      | some ⟨it, .gated w ev, _, _⟩ =>
          if w.host != h || nextGate it.cls ev != some g then q
          else if !ok then q.set id fun e => { e with state := .blocked (.gateFailed g) }
          else
            let ev' : Evidence := ⟨ev.passed ++ [g]⟩
            if (nextGate it.cls ev').isNone then q.set id fun e => { e with state := .landed ev' }
            else q.set id fun e => { e with state := .gated w ev' }
      | _ => q
  | .reclaim id =>
      match q.find? id with
      | some e => match e.state.holder? with
          | some w => q.set id fun e => e.lose w.host
          | none => q
      | none => q
  | .cancel id =>
      match q.find? id with
      | some e => if e.state.terminal then q else q.set id fun e => { e with state := .cancelled }
      | none => q
  | .drain h => { q with registry := q.registry.map fun H => if H.id == h then { H with draining := true } else H }
  | .sweep => q.sweep

/-- Every appended event takes one position in the log, legal or not. -/
def step (q : Queue) (e : Event) : Queue := { stepCore q e with ver := q.ver + 1 }

def run (q : Queue) (es : List Event) : Queue := es.foldl step q

theorem ver_run (q : Queue) (es : List Event) : (run q es).ver = q.ver + es.length := by
  induction es generalizing q with
  | nil => simp [run]
  | cons e es ih =>
    have := ih (step q e)
    simp [run, step] at this ⊢
    omega

/-! ## Scenarios as examples (the acceptance tests of the design, closed by evaluation) -/
def hq (i : Nat) (labels : List Label := []) : Quals := ⟨i, 4, labels, false⟩
def item (i : Nat) (prio : Nat := 1) (keys : List Key := []) (deps : List ItemId := []) (needs : List Label := []) : Item :=
  ⟨i, 0, .impl, prio, 0, keys, deps, 1, needs, 1⟩
def mk (hosts : List Quals) (items : List Item) : Queue := run Queue.empty (hosts.map Event.register ++ items.map Event.enqueue)
def holders (q : Queue) (ids : List ItemId) : List (Option HostId) := ids.map q.holder?


/-- "a claim race": two hosts claim one item; the first in the log wins, the second changes nothing. -/
example : (run (mk [hq 1, hq 2] [item 1]) [Event.claim 1 1, Event.claim 1 2]).holder? 1 = some 1 := by decide
/-- "unqualified claim": a claim by a host without the label changes nothing, whoever sends it. -/
example : (run (mk [hq 1, hq 2 ["lean"]] [item 1 1 [] [] ["lean"]]) [Event.claim 1 1]).holder? 1 = none := by decide
/-- "capacity": a fifth unit of weight on a host of capacity 4 is refused by the step even if the claimant is wrong. -/
example : (run (mk [hq 1] ((List.range 5).map (item ∘ (· + 1)))) ((List.range 5).map fun i => Event.claim (i + 1) 1)).used 1 = 4 := by decide
/-- "unplaceable": an item needing a label no registered host has is blocked at the next sweep, with no model call. -/
example : ((run (mk [hq 1] [item 1 1 [] [] ["gpu"]]) [Event.sweep]).stateOf 1) = some (.blocked .unplaceable) := by decide
/-- "landed only through the gates": an `impl` item the holder reports done lands after its five gates in order; a gate out of order changes nothing. -/
example : let q := run (mk [hq 1] [item 1]) [Event.claim 1 1, Event.start 1 1, Event.report 1 1 (.done 3)]
          ((run q [Event.gate 1 1 .lander true]).stateOf 1, (run q ((required .impl).map fun g => Event.gate 1 1 g true)).stateOf 1)
            = (some (.gated ⟨1⟩ ⟨[]⟩), some (.landed ⟨required .impl⟩)) := by decide


/-! ## The claim: what one host's dispatcher does. A pure function of the queue, this host's qualifications and its own load. -/

def eff (pr : Params) (now : Nat) (it : Item) : Nat := it.priority + (now - it.enqueuedAt) / max 1 pr.quantum

/-- Total order on items: effective priority (high first), then the older, then the smaller id. -/
def prec (pr : Params) (now : Nat) (a b : Item) : Bool :=
  eff pr now b < eff pr now a ||
  (eff pr now a == eff pr now b && (a.enqueuedAt < b.enqueuedAt || (a.enqueuedAt == b.enqueuedAt && a.id < b.id)))

def best? {α : Type} (lt : α → α → Bool) : List α → Option α
  | []      => none
  | x :: xs => some (xs.foldl (fun m y => if lt y m then y else m) x)

/-- Load carried, in permille of capacity, by what the queue records. -/
def Queue.wrank (q : Queue) (h : Quals) : Nat := q.used h.id * 1000 / max 1 h.capacity

/-- Leveling, a SOFT rule: is there a registered peer (not one that lost the item) that would take it and is lighter (or as light with a smaller id)? -/
def Queue.lighterPeer (q : Queue) (me : Quals) (e : Entry) : Bool :=
  q.registry.any fun H => H.id != me.id && H.id ∉ e.lostOn && !H.draining && qualified H e.item && q.fitsNow H e.item &&
    (q.wrank H < q.wrank me || (q.wrank H == q.wrank me && H.id < me.id))

/-- Defer to a lighter peer, or to anyone after this host lost the item, but only for `patience` ticks: then any qualified ready host claims. -/
def Queue.deferred (pr : Params) (now : Nat) (q : Queue) (me : Quals) (e : Entry) : Bool :=
  now < e.item.enqueuedAt + pr.patience && (q.lighterPeer me e || me.id ∈ e.lostOn)

/-- THE STEP OF THE PER-HOST DISPATCHER: nothing while the host's transient guard says no, else the best claimable, not deferred item this host
is qualified for. No central dispatcher: every host calls this on its own copy of the queue, then `Port.claimOver`. -/
def choose (pr : Params) (q : Queue) (me : Quals) (lc : Local) : Option ItemId :=
  if !ready pr me lc then none
  else (best? (prec pr lc.now) ((q.entries.filter fun e => q.canClaim e me && !q.deferred pr lc.now me e).map (·.item))).map (·.id)

def pr₀ : Params := ⟨10, 5, 750, 20, 8⟩
def lc₀ (now : Nat := 0) : Local := ⟨now, false, 100, 100, 30⟩   -- an idle host with room
/-- One round: each host's own dispatcher, in host order, chooses and (the claim is accepted) claims. -/
def round (pr : Params) (L : HostId → Local) (q : Queue) : Queue :=
  q.registry.foldl (fun q H => match choose pr q H (L H.id) with | none => q | some id => step q (.claim id H.id)) q

/-- "spread": six items, three equal idle hosts, each running ITS OWN dispatcher: two each, in a fixed order. -/
example : holders (round pr₀ (fun _ => lc₀) (round pr₀ (fun _ => lc₀) (mk [hq 1, hq 2, hq 3] ((List.range 6).map (item ∘ (· + 1)))))) [1,2,3,4,5,6]
    = [some 1, some 2, some 3, some 1, some 2, some 3] := by decide
/-- "serialise": two items with one key are never held at once, even by different hosts. -/
example : holders (round pr₀ (fun _ => lc₀) (mk [hq 1, hq 2] [item 1 1 ["file:scripts/land-direct"], item 2 1 ["file:scripts/land-direct"]])) [1, 2]
    = [some 1, none] := by decide
/-- "dependency": the second item waits for the first to land. -/
example : holders (round pr₀ (fun _ => lc₀) (mk [hq 1] [item 1, item 2 1 [] [1]])) [1, 2] = [some 1, none] := by decide
/-- "needs lean": a host without the label chooses nothing; the host with it takes the item. -/
example : (choose pr₀ (mk [hq 1, hq 2 ["lean"]] [item 1 1 [] [] ["lean"]]) (hq 1) lc₀,
           choose pr₀ (mk [hq 1, hq 2 ["lean"]] [item 1 1 [] [] ["lean"]]) (hq 2 ["lean"]) lc₀) = (none, some 1) := by decide
/-- "a full disk is not an exclusion": below the floor the host claims nothing now, the sweep does NOT block the item, and with room it claims it. -/
example : let q := mk [hq 1] [item 1]
          let full : Local := ⟨0, false, 100, 5, 30⟩
          (choose pr₀ q (hq 1) full, (run q [Event.sweep]).stateOf 1, choose pr₀ q (hq 1) lc₀) = (none, some .pending, some 1) := by decide
/-- "host dies for good": administration reclaims, the item is pending again, the dead host defers it and another host takes it. -/
example : let q := run (mk [hq 1, hq 2] [item 1]) [Event.claim 1 1, Event.start 1 1, Event.reclaim 1]
          (q.stateOf 1, choose pr₀ q (hq 1) (lc₀ 1), choose pr₀ q (hq 2) (lc₀ 1)) = (some .pending, none, some 1) := by decide

theorem quantum_pos (n : Nat) : 0 < max 1 n := Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)

/-- (g) NO STARVATION. Aging: waiting raises effective priority without bound. -/
theorem eff_unbounded (pr : Params) (it : Item) (B : Nat) : ∃ t, B ≤ eff pr t it := by
  refine ⟨it.enqueuedAt + B * max 1 pr.quantum, ?_⟩
  unfold eff
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (quantum_pos _)]
  omega

/-- A later arrival that comes after the aging bound (`maxPriority` quanta) never ranks ahead of an item already waiting: after that bound
only items that arrived before it can precede it, so none starves. -/
theorem no_overtake_after_aging (pr : Params) (maxPriority : Nat) (a b : Item) (t : Nat)
    (hp : b.priority ≤ maxPriority) (hlate : a.enqueuedAt < b.enqueuedAt) (hgap : a.enqueuedAt + maxPriority * max 1 pr.quantum ≤ b.enqueuedAt)
    (hb : b.enqueuedAt ≤ t) : prec pr t b a = false := by
  have hQ := quantum_pos pr.quantum
  have hef : eff pr t b ≤ eff pr t a := by
    unfold eff
    obtain ⟨Q, hQe⟩ : ∃ Q, Q = max 1 pr.quantum := ⟨_, rfl⟩
    rw [← hQe] at hQ hgap ⊢
    clear hQe
    have h3 : (t - b.enqueuedAt + maxPriority * Q) / Q ≤ (t - a.enqueuedAt) / Q := Nat.div_le_div_right (by omega)
    rw [Nat.add_mul_div_right _ _ hQ] at h3
    omega
  simp only [prec, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq]
  exact ⟨by omega, Or.inr ⟨by omega, Or.inl (by omega)⟩⟩


/-! ## The queue port: an abstract store with swappable implementations (a git repo, a database). Its laws are the conformance suite. -/
structure Port where
  S            : Type
  empty        : S
  log          : S → List Event                     -- the total order every reader sees
  appendIf     : S → Nat → Event → Option S         -- COMPARE-AND-SWAP: append iff the log is still `v` long; `none` = stale, read again
  empty_log    : log empty = []
  append_log   : ∀ s v e s', appendIf s v e = some s' → log s' = log s ++ [e]
  cas_fresh    : ∀ s v e s', appendIf s v e = some s' → v = (log s).length
  cas_stale    : ∀ s v e, v ≠ (log s).length → appendIf s v e = none
  cas_complete : ∀ s e, ∃ s', appendIf s (log s).length e = some s'   -- absent faults, a fresh append succeeds

def Port.queue (P : Port) (s : P.S) : Queue := run Queue.empty (P.log s)

/-- The claim is a port operation: append `claim` at the version the choice was made on; `none` = someone appended first, read again. -/
def Port.claimOver (P : Port) (s : P.S) (id : ItemId) (h : HostId) : Option P.S :=
  P.appendIf s (P.queue s).ver (Event.claim id h)

/-- Of two compare-and-swaps taken at one version, at most one wins. -/
theorem cas_one_winner (P : Port) (s s₁ : P.S) (v : Nat) (e₁ e₂ : Event) (h₁ : P.appendIf s v e₁ = some s₁) :
    P.appendIf s₁ v e₂ = none := by
  apply P.cas_stale
  have h1 := P.cas_fresh _ _ _ _ h₁
  have h2 := P.append_log _ _ _ _ h₁
  rw [h2]; simp; omega

/-- All readers of one log fold to one queue. -/
theorem readers_agree (P : Port) (s s' : P.S) (h : P.log s = P.log s') : P.queue s = P.queue s' := by simp [Port.queue, h]

/-- The version a claimant reads is the log position: a claim taken on a stale version is refused by the port. -/
theorem queue_ver_is_log_length (P : Port) (s : P.S) : (P.queue s).ver = (P.log s).length := by
  simp [Port.queue, ver_run, Queue.empty]

/-! ## Theorems of the step and the claim -/
/-- Whatever sends a claim, the fold accepts it only when the item is pending, its deps landed, its keys are free, and the (registered) host
is qualified with room: so at most one claimant per item, qualification and serialisation hold for every event sequence. -/
theorem claim_accepted (q : Queue) (id : ItemId) (h : HostId) (hc : (step q (.claim id h)).entries ≠ q.entries) :
    ∃ e H, q.find? id = some e ∧ q.host? h = some H ∧ q.canClaim e H = true := by
  unfold step stepCore at hc
  cases hf : q.find? id with
  | none => simp [hf] at hc
  | some e =>
    cases hh : q.host? h with
    | none => simp [hf, hh] at hc
    | some H =>
      by_cases hk : q.canClaim e H = true
      · exact ⟨e, H, rfl, rfl, hk⟩
      · simp [hf, hh, hk] at hc

theorem claim_only_from_pending (q : Queue) (id : ItemId) (h : HostId) (e : Entry) (he : q.find? id = some e)
    (hc : (step q (.claim id h)).entries ≠ q.entries) : e.state = .pending := by
  obtain ⟨e', H, hf, -, hk⟩ := claim_accepted q id h hc
  rw [he] at hf; cases hf
  simp [Queue.canClaim] at hk; exact hk.1.1.1.1

theorem claim_requires_qualified (q : Queue) (id : ItemId) (h : HostId) (e : Entry) (he : q.find? id = some e)
    (hc : (step q (.claim id h)).entries ≠ q.entries) :
    ∃ H, q.host? h = some H ∧ qualified H e.item = true ∧ q.fitsNow H e.item = true := by
  obtain ⟨e', H, hf, hH, hk⟩ := claim_accepted q id h hc
  rw [he] at hf; cases hf
  simp [Queue.canClaim] at hk
  exact ⟨H, hH, hk.1.2, hk.2⟩

theorem claim_needs_keys_free (q : Queue) (id : ItemId) (h : HostId) (e : Entry) (he : q.find? id = some e)
    (hc : (step q (.claim id h)).entries ≠ q.entries) : q.keysFree e.item = true := by
  obtain ⟨e', H, hf, -, hk⟩ := claim_accepted q id h hc
  rw [he] at hf; cases hf
  simp [Queue.canClaim] at hk; exact hk.1.1.2

/-- The step does not look at the host's load, disk or off switch: those are the claimant's own transient guard. -/
theorem guard_is_local (pr : Params) (q : Queue) (me : Quals) (lc : Local) (h : ready pr me lc = false) : choose pr q me lc = none := by
  simp [choose, h]

theorem holder_stable_under_claim (q : Queue) (id : ItemId) (h : HostId) (hh : (q.holder? id).isSome) :
    (step q (.claim id h)).holder? id = q.holder? id := by
  have : (stepCore q (.claim id h)).entries = q.entries := by
    refine Classical.byContradiction fun hc => ?_
    unfold Queue.holder? at hh
    cases hf : q.find? id with
    | none => simp [hf] at hh
    | some e =>
      have := claim_only_from_pending q id h e hf hc
      simp [hf, this, State.holder?] at hh
  simp [Queue.holder?, Queue.find?, step, this]

/-! ## What `choose` returns, and the queue's well-formedness -/
def WellFormed (q : Queue) : Prop := (q.entries.map (·.item.id)).Nodup ∧ (q.registry.map (·.id)).Nodup

theorem inj_of_nodup_map {α β : Type} (f : α → β) {l : List α} (h : (l.map f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hi : f a = f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd ⟨b, hb', hi.symm⟩ h.1
    · exact absurd ⟨a, ha', hi⟩ h.1
    · exact ih h.2 ha' hb'

theorem Queue.find?_some {q : Queue} {id : ItemId} {e : Entry} (h : q.find? id = some e) : e ∈ q.entries ∧ e.item.id = id :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩


theorem best?_mem {α : Type} (lt : α → α → Bool) (l : List α) (m : α) (h : best? lt l = some m) : m ∈ l := by
  have key : ∀ (xs : List α) (x : α), xs.foldl (fun m y => if lt y m then y else m) x ∈ x :: xs := by
    intro xs
    induction xs with
    | nil => intro x; simp
    | cons y ys ih =>
      intro x
      have := ih (if lt y x then y else x)
      simp only [List.foldl_cons]
      by_cases hl : lt y x = true
      · simp [hl] at this ⊢; exact Or.inr this
      · simp [hl] at this ⊢
        rcases this with h | h <;> simp [h]
  cases l with
  | nil => simp [best?] at h
  | cons x xs => simp only [best?, Option.some.injEq] at h; subst h; exact key xs x

theorem best?_isSome {α : Type} (lt : α → α → Bool) (l : List α) (x : α) (hx : x ∈ l) : (best? lt l).isSome = true := by
  cases l with
  | nil => simp at hx
  | cons y ys => simp [best?]

theorem find?_of_mem {q : Queue} (hw : WellFormed q) {e : Entry} (he : e ∈ q.entries) : q.find? e.item.id = some e := by
  cases hf : q.find? e.item.id with
  | none => exact absurd (List.find?_eq_none.1 hf e he) (by simp)
  | some x =>
    obtain ⟨hm, hi⟩ := Queue.find?_some hf
    rw [inj_of_nodup_map (·.item.id) hw.1 hm he hi]

/-- What `choose` returns, unpacked: a ready host, and an entry that is claimable by it and not deferred. -/
theorem choose_entry (pr : Params) (q : Queue) (me : Quals) (lc : Local) (id : ItemId) (hw : WellFormed q) (h : choose pr q me lc = some id) :
    ready pr me lc = true ∧ ∃ e, q.find? id = some e ∧ q.canClaim e me = true ∧ q.deferred pr lc.now me e = false := by
  unfold choose at h
  split at h
  · simp at h
  · rename_i hr
    refine ⟨by simpa using hr, ?_⟩
    obtain ⟨it, hit, rfl⟩ := Option.map_eq_some_iff.1 h
    have := best?_mem _ _ _ hit
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 this
    obtain ⟨he', hp⟩ := List.mem_filter.1 he
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨e, find?_of_mem hw he', hp.1, hp.2⟩

theorem choose_requires_qualified (pr : Params) (q : Queue) (me : Quals) (lc : Local) (id : ItemId) (hw : WellFormed q)
    (h : choose pr q me lc = some id) : ∃ e, q.find? id = some e ∧ qualified me e.item = true := by
  obtain ⟨-, e, hf, hc, -⟩ := choose_entry pr q me lc id hw h
  simp [Queue.canClaim] at hc
  exact ⟨e, hf, hc.1.2⟩

theorem find?_set (q : Queue) (id : ItemId) (f : Entry → Entry) (hf : ∀ x, (f x).item = x.item) (e : Entry) (hfind : q.find? id = some e) :
    (q.set id f).find? id = some (f e) := by
  have hi := (Queue.find?_some hfind).2
  have : ((fun e' : Entry => e'.item.id == id) ∘ fun e' : Entry => if e'.item.id == id then f e' else e') = fun e' => e'.item.id == id := by
    funext e'; by_cases t : e'.item.id = id <;> simp [t, hf]
  simp only [Queue.set, Queue.find?, List.find?_map, this]
  have hfind' : q.entries.find? (fun e' => e'.item.id == id) = some e := hfind
  simp [hfind', hi]

/-- (f) What `choose` returns is a claim the step accepts: the host named is then the holder. -/
theorem choose_is_accepted (pr : Params) (q : Queue) (me : Quals) (lc : Local) (id : ItemId) (hw : WellFormed q)
    (hme : q.host? me.id = some me) (h : choose pr q me lc = some id) :
    ready pr me lc = true ∧ (step q (.claim id me.id)).holder? id = some me.id := by
  obtain ⟨hr, e, hf, hc, -⟩ := choose_entry pr q me lc id hw h
  refine ⟨hr, ?_⟩
  have hs : (step q (.claim id me.id)).entries = (q.set id (fun e => { e with state := .claimed ⟨me.id⟩ })).entries := by
    simp [step, stepCore, hf, hme, hc]
  have hfind : (step q (.claim id me.id)).find? id = some { e with state := .claimed ⟨me.id⟩ } := by
    have := find?_set q id (fun e => { e with state := .claimed ⟨me.id⟩ }) (fun _ => rfl) e hf
    simpa only [Queue.find?, hs] using this
  simp [Queue.holder?, hfind, State.holder?]

theorem choose_defers_to_lighter_peer (pr : Params) (q : Queue) (me : Quals) (lc : Local) (id : ItemId) (e : Entry) (hw : WellFormed q)
    (h : choose pr q me lc = some id) (he : q.find? id = some e) (young : lc.now < e.item.enqueuedAt + pr.patience) :
    q.lighterPeer me e = false := by
  obtain ⟨-, e', hf, -, hd⟩ := choose_entry pr q me lc id hw h
  rw [he] at hf; cases hf
  simp [Queue.deferred, young] at hd
  exact hd.1

theorem patience_bounds_deferral (pr : Params) (q : Queue) (me : Quals) (lc : Local) (e : Entry) (he : e ∈ q.entries)
    (hr : ready pr me lc = true) (hc : q.canClaim e me = true) (old : e.item.enqueuedAt + pr.patience ≤ lc.now) :
    (choose pr q me lc).isSome = true := by
  unfold choose
  simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, Option.isSome_map]
  apply best?_isSome _ _ e.item
  refine List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, ?_⟩, rfl⟩
  have : ¬ lc.now < e.item.enqueuedAt + pr.patience := Nat.not_lt.2 old
  simp [hc, Queue.deferred, this]


/-! ## Invariants: for every event sequence, even one the port's compare-and-swap would have refused -/
def CapacityOk (q : Queue) : Prop := ∀ H ∈ q.registry, q.used H.id ≤ H.capacity
def KeysExclusive (q : Queue) : Prop :=
  ∀ e₁ ∈ q.entries, ∀ e₂ ∈ q.entries, e₁.state.holder?.isSome → e₂.state.holder?.isSome → e₁.item.id ≠ e₂.item.id →
    ∀ k ∈ e₁.item.keys, k ∉ e₂.item.keys

inductive Reachable : Queue → Prop
  | init : Reachable Queue.empty
  | next {q} (e : Event) : Reachable q → Reachable (step q e)

/-- An entry whose state is `landed` carries exactly the required gates; one in `gated` carries a proper prefix of them. -/
def Entry.gatesOk (e : Entry) : Prop :=
  match e.state with
  | .landed ev => ev.passed = required e.item.cls
  | .gated _ ev => ∃ k, k < (required e.item.cls).length ∧ ev.passed = (required e.item.cls).take k
  | _ => True

structure Inv (q : Queue) : Prop where
  wf    : WellFormed q
  held  : ∀ e ∈ q.entries, ∀ w, e.state.holder? = some w → ∃ H ∈ q.registry, H.id = w.host   -- only registered hosts hold
  cap   : CapacityOk q
  keys  : KeysExclusive q
  gates : ∀ e ∈ q.entries, e.gatesOk

theorem sum_le {α : Type} (l : List α) (f f' : α → Nat) (h : ∀ x ∈ l, f x ≤ f' x) : (l.map f).sum ≤ (l.map f').sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)); have := h x List.mem_cons_self; omega

/-- A step that rewrites entries without ever giving one a holder it did not have (and keeps the item) keeps every invariant. -/
def Evolves (e e' : Entry) : Prop := e'.item = e.item ∧ (e'.state.holder? = none ∨ e'.state.holder? = e.state.holder?)

theorem inv_map (q : Queue) (g : Entry → Entry) (hq : Inv q) (hg : ∀ e ∈ q.entries, Evolves e (g e))
    (hok : ∀ e ∈ q.entries, e.gatesOk → (g e).gatesOk) : Inv { q with entries := q.entries.map g } := by
  have used_le : ∀ h, ({ q with entries := q.entries.map g } : Queue).used h ≤ q.used h := by
    intro h
    simp only [Queue.used, List.map_map]
    apply sum_le
    intro e he
    obtain ⟨hi, hh⟩ := hg e he
    simp only [Function.comp, hi]
    rcases hh with hh | hh <;> simp [hh]
  refine ⟨⟨?_, hq.wf.2⟩, ?_, fun H hH => Nat.le_trans (used_le _) (hq.cap H hH), ?_, ?_⟩
  · have := hq.wf.1; simp only [List.map_map]
    have e : (List.map ((fun x => x.item.id) ∘ g) q.entries) = q.entries.map (·.item.id) :=
      List.map_congr_left fun a ha => by simp [Function.comp, (hg a ha).1]
    simpa [e] using this
  · intro e' he' w hw
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    obtain ⟨-, hh⟩ := hg e he
    rcases hh with hh | hh
    · simp [hh] at hw
    · exact hq.held e he w (hh ▸ hw)
  · intro e₁' h₁' e₂' h₂' s₁ s₂ hne k hk
    obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.1 h₁'
    obtain ⟨e₂, he₂, rfl⟩ := List.mem_map.1 h₂'
    obtain ⟨i₁, hh₁⟩ := hg e₁ he₁
    obtain ⟨i₂, hh₂⟩ := hg e₂ he₂
    have s₁' : e₁.state.holder?.isSome := by rcases hh₁ with h | h <;> simp_all
    have s₂' : e₂.state.holder?.isSome := by rcases hh₂ with h | h <;> simp_all
    rw [i₁, i₂] at hne; rw [i₁] at hk; rw [i₂]
    exact hq.keys e₁ he₁ e₂ he₂ s₁' s₂' hne k hk
  · intro e' he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
    exact hok e he (hq.gates e he)

theorem Queue.host?_some {q : Queue} {h : HostId} {H : Quals} (hh : q.host? h = some H) : H ∈ q.registry ∧ H.id = h :=
  ⟨List.mem_of_find?_eq_some hh, by simpa using List.find?_some hh⟩

theorem inv_set (q : Queue) (id : ItemId) (f : Entry → Entry) (hq : Inv q)
    (hf : ∀ e ∈ q.entries, e.item.id = id → Evolves e (f e))
    (hok : ∀ e ∈ q.entries, e.item.id = id → e.gatesOk → (f e).gatesOk) : Inv (q.set id f) := by
  refine inv_map q _ hq (fun e he => ?_) (fun e he hg => ?_)
  · by_cases h : e.item.id = id
    · simpa [h] using hf e he h
    · simp [h]; exact ⟨rfl, Or.inr rfl⟩
  · by_cases h : e.item.id = id
    · simpa [h] using hok e he h hg
    · simpa [h] using hg

theorem used_zero (q : Queue) (h : HostId) (hn : ∀ e ∈ q.entries, e.state.holder?.map (·.host) ≠ some h) : q.used h = 0 := by
  unfold Queue.used
  generalize q.entries = l at hn
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun e he => hn e (List.mem_cons_of_mem _ he))]
    simp [hn x List.mem_cons_self]

theorem inv_enqueue (q : Queue) (i : Item) (hq : Inv q) (hn : ¬ q.entries.any (·.item.id == i.id) = true) :
    Inv { q with entries := q.entries ++ [⟨i, .pending, i.retries, []⟩] } := by
  have hu : ∀ h, ({ q with entries := q.entries ++ [⟨i, .pending, i.retries, []⟩] } : Queue).used h = q.used h := by
    intro h; simp [Queue.used, List.sum_append, State.holder?]
  refine ⟨⟨?_, hq.wf.2⟩, ?_, fun H hH => by rw [hu]; exact hq.cap H hH, ?_, ?_⟩
  · have := hq.wf.1
    simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons]
    refine ⟨this, by simp, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    intro hab; simp at hn; exact hn _ hx hab
  · intro e he w hw
    rcases List.mem_append.1 he with he | he
    · exact hq.held e he w hw
    · simp at he; subst he; simp [State.holder?] at hw
  · intro e₁ h₁ e₂ h₂ s₁ s₂ hne k hk
    rcases List.mem_append.1 h₁ with h₁ | h₁ <;> rcases List.mem_append.1 h₂ with h₂ | h₂
    · exact hq.keys e₁ h₁ e₂ h₂ s₁ s₂ hne k hk
    · simp at h₂; subst h₂; simp [State.holder?] at s₂
    · simp at h₁; subst h₁; simp [State.holder?] at s₁
    · simp at h₁; subst h₁; simp [State.holder?] at s₁
  · intro e he
    rcases List.mem_append.1 he with he | he
    · exact hq.gates e he
    · simp at he; subst he; simp [Entry.gatesOk]


theorem inv_regmap (q : Queue) (g : Quals → Quals) (hq : Inv q) (hid : ∀ H ∈ q.registry, (g H).id = H.id)
    (hcap : ∀ H ∈ q.registry, q.used (g H).id ≤ (g H).capacity) : Inv { q with registry := q.registry.map g } := by
  refine ⟨⟨hq.wf.1, ?_⟩, ?_, ?_, hq.keys, hq.gates⟩
  · have := hq.wf.2; simp only [List.map_map]
    have e : List.map ((·.id) ∘ g) q.registry = q.registry.map (·.id) := List.map_congr_left fun a ha => by simp [Function.comp, hid a ha]
    simpa [e] using this
  · intro e he w hw
    obtain ⟨H, hH, hi⟩ := hq.held e he w hw
    exact ⟨g H, List.mem_map.2 ⟨H, hH, rfl⟩, by rw [hid H hH, hi]⟩
  · intro H' hH'
    obtain ⟨H, hH, rfl⟩ := List.mem_map.1 hH'
    exact hcap H hH

theorem inv_register (q : Queue) (H : Quals) (hq : Inv q) : Inv (stepCore q (.register H)) := by
  simp only [stepCore]
  cases hh : q.host? H.id with
  | none =>
    have hnot : ∀ H' ∈ q.registry, H'.id ≠ H.id := fun H' h' he => by
      have := List.find?_eq_none.1 hh H' h'; simp [he] at this
    refine ⟨⟨hq.wf.1, ?_⟩, ?_, ?_, hq.keys, hq.gates⟩
    · have := hq.wf.2
      simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons]
      refine ⟨this, by simp, fun a ha b hb => ?_⟩
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      simp only [List.mem_singleton] at hb; subst hb; exact hnot x hx
    · intro e he w hw
      obtain ⟨H', hH', hi⟩ := hq.held e he w hw
      exact ⟨H', List.mem_append_left _ hH', hi⟩
    · intro H' hH'
      rcases List.mem_append.1 hH' with h' | h'
      · exact hq.cap H' h'
      · simp at h'; subst h'
        rw [used_zero]; · exact Nat.zero_le _
        intro e he hne
        cases hh : e.state.holder? with
        | none => simp [hh] at hne
        | some w =>
          simp [hh] at hne
          obtain ⟨H'', hH'', hi⟩ := hq.held e he w hh
          exact hnot H'' hH'' (hi.trans hne)
  | some H₀ =>
    simp only
    split
    · rename_i hu
      exact inv_regmap q (fun H' => if H'.id == H.id then H else H') hq
        (fun H' _ => by split <;> simp_all) (fun H' hH' => by split <;> first | exact hu | exact hq.cap H' hH')
    · exact hq

theorem inv_drain (q : Queue) (h : HostId) (hq : Inv q) : Inv (stepCore q (.drain h)) :=
  inv_regmap q (fun H => if H.id == h then { H with draining := true } else H) hq
    (fun H _ => by by_cases c : H.id == h <;> simp [c]) (fun H hH => by by_cases c : H.id == h <;> simp [c] <;> exact hq.cap H hH)

theorem sweepEntry_cases (q : Queue) (e : Entry) : q.sweepEntry e = e ∨ (e.state = .pending ∧ ∃ k, q.sweepEntry e = { e with state := .blocked k }) := by
  unfold Queue.sweepEntry
  split
  · left; rfl
  · rename_i h
    simp at h
    split
    · right; exact ⟨h, _, rfl⟩
    · split
      · right; exact ⟨h, _, rfl⟩
      · left; rfl

theorem inv_sweep (q : Queue) (hq : Inv q) : Inv (stepCore q .sweep) := by
  simp only [stepCore, Queue.sweep]
  refine inv_map q _ hq (fun e _ => ?_) (fun e _ hg => ?_)
  · rcases sweepEntry_cases q e with h | ⟨-, k, h⟩ <;> rw [h]
    · exact ⟨rfl, Or.inr rfl⟩
    · exact ⟨rfl, Or.inl rfl⟩
  · rcases sweepEntry_cases q e with h | ⟨-, k, h⟩ <;> rw [h]
    · exact hg
    · simp [Entry.gatesOk]

theorem sum_update (id : ItemId) (F : Entry → Entry) (c : Entry → Nat) :
    ∀ (l : List Entry) (e0 : Entry), e0 ∈ l → e0.item.id = id → (l.map (·.item.id)).Nodup →
    (l.map fun e => c (if e.item.id == id then F e else e)).sum + c e0 = (l.map c).sum + c (F e0)
  | [], e0, hm, _, _ => by simp at hm
  | x :: xs, e0, hm, hi, hn => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.sum_cons] at hn ⊢
    rcases List.mem_cons.1 hm with rfl | hm'
    · have : (xs.map fun e => c (if e.item.id == id then F e else e)) = xs.map c := List.map_congr_left fun y hy => by
        have : y.item.id ≠ id := fun hh => hn.1 ⟨y, hy, hh.trans hi.symm⟩
        simp [this]
      rw [this]; simp [hi]; omega
    · have hx : x.item.id ≠ id := fun hh => hn.1 ⟨e0, hm', hi.trans hh.symm⟩
      have := sum_update id F c xs e0 hm' hi hn.2
      simp [hx] at this ⊢; omega

theorem keysFree_disjoint (q : Queue) (it : Item) (hk : q.keysFree it = true) (e : Entry) (he : e ∈ q.entries)
    (hh : e.state.holder?.isSome) : ∀ k ∈ it.keys, k ∉ e.item.keys := by
  intro k hk' hke
  simp only [Queue.keysFree, List.all_eq_true] at hk
  have := hk k hk'
  simp only [Queue.heldKeys, List.mem_flatMap, List.mem_filter] at this
  simp at this
  exact this e he hh hke

theorem inv_claim (q : Queue) (id : ItemId) (h : HostId) (hq : Inv q) : Inv (stepCore q (.claim id h)) := by
  simp only [stepCore]
  cases hf : q.find? id with
  | none => simpa using hq
  | some e =>
    cases hH : q.host? h with
    | none => simpa using hq
    | some H =>
      simp only
      split
      · rename_i hk
        obtain ⟨he, hei⟩ := Queue.find?_some hf
        obtain ⟨hHm, hHi⟩ := Queue.host?_some hH
        simp only [Queue.canClaim, Bool.and_eq_true, beq_iff_eq] at hk
        obtain ⟨⟨⟨⟨hp, -⟩, hkf⟩, -⟩, hfit⟩ := hk
        simp only [Queue.fitsNow, Bool.and_eq_true, decide_eq_true_eq] at hfit
        have hp' : e.state.holder? = none := by simp [hp, State.holder?]
        have used' : ∀ k, (q.set id fun e => { e with state := .claimed ⟨h⟩ }).used k = q.used k + (if h == k then e.item.weight else 0) := by
          intro k
          have := sum_update id (fun e => { e with state := .claimed ⟨h⟩ }) (fun e => if e.state.holder?.map (·.host) == some k then e.item.weight else 0)
            q.entries e he hei hq.wf.1
          have h0 : (if e.state.holder?.map (·.host) == some k then e.item.weight else 0) = 0 := by simp [hp']
          have h1 : (if ({ e with state := State.claimed ⟨h⟩ } : Entry).state.holder?.map (·.host) == some k then e.item.weight else 0)
              = if h == k then e.item.weight else 0 := by simp [State.holder?]
          rw [h0, h1] at this
          simp only [Queue.set, Queue.used, List.map_map, Function.comp_def]
          omega
        refine ⟨⟨?_, hq.wf.2⟩, ?_, ?_, ?_, ?_⟩
        · have e1 : (List.map (fun x => x.item.id) (q.set id fun e => { e with state := .claimed ⟨h⟩ }).entries) = q.entries.map (·.item.id) := by
            simp only [Queue.set, List.map_map, Function.comp_def]
            exact List.map_congr_left fun a _ => by by_cases t : a.item.id = id <;> simp [t]
          rw [e1]; exact hq.wf.1
        · intro e' he' w hw
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he'
          by_cases t : x.item.id = id
          · simp [t, State.holder?] at hw; exact ⟨H, hHm, by rw [hHi, ← hw]⟩
          · simp [t] at hw; exact hq.held x hx w hw
        · intro H' hH'
          rw [used']
          by_cases c : h == H'.id
          · have : H' = H := inj_of_nodup_map (·.id) hq.wf.2 hH' hHm (by simp at c; rw [hHi]; exact c.symm)
            subst this; simp at c; simp [c] at hfit ⊢; omega
          · simp [c]; exact hq.cap H' hH'
        · intro e₁' h₁' e₂' h₂' s₁ s₂ hne k hk'
          obtain ⟨x₁, hx₁, rfl⟩ := List.mem_map.1 h₁'
          obtain ⟨x₂, hx₂, rfl⟩ := List.mem_map.1 h₂'
          by_cases t₁ : x₁.item.id = id <;> by_cases t₂ : x₂.item.id = id
          · exact absurd (by simp [t₁, t₂]) hne
          · simp [t₁] at hk'; simp [t₂] at s₂ ⊢
            rw [inj_of_nodup_map (·.item.id) hq.wf.1 hx₁ he (t₁.trans hei.symm)] at hk'
            exact keysFree_disjoint q e.item hkf x₂ hx₂ s₂ k hk'
          · simp [t₂] at ⊢
            simp [t₁] at hk' s₁
            have := keysFree_disjoint q e.item hkf x₁ hx₁ s₁
            rw [inj_of_nodup_map (·.item.id) hq.wf.1 hx₂ he (t₂.trans hei.symm)]
            intro hh; exact this k hh hk'
          · simp [t₁, t₂] at hk' s₁ s₂ hne ⊢
            exact hq.keys x₁ hx₁ x₂ hx₂ (by simpa using s₁) (by simpa using s₂) hne k hk'
        · intro e' he'
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he'
          by_cases t : x.item.id = id
          · simp [t, Entry.gatesOk]
          · simpa [t] using hq.gates x hx
      · exact hq

theorem inv_found (q : Queue) (id : ItemId) (f : Entry → Entry) (e0 : Entry) (hq : Inv q) (hf : q.find? id = some e0)
    (hEv : Evolves e0 (f e0)) (hok : e0.gatesOk → (f e0).gatesOk) : Inv (q.set id f) := by
  obtain ⟨hm, hi⟩ := Queue.find?_some hf
  have : ∀ e ∈ q.entries, e.item.id = id → e = e0 := fun e he h => inj_of_nodup_map (·.item.id) hq.wf.1 he hm (h.trans hi.symm)
  exact inv_set q id f hq (fun e he h => by rw [this e he h]; exact hEv) (fun e he h => by rw [this e he h]; exact hok)

theorem required_pos (c : Class) : 0 < (required c).length := by cases c <;> decide
theorem required_lt (c : Class) : (required c).length < 7 := by cases c <;> decide
theorem nextGate_take (c : Class) : ∀ k, k < 7 → nextGate c ⟨(required c).take k⟩ = (required c)[k]? := by cases c <;> decide

theorem gate_progress (c : Class) (ev : Evidence) (g : Gate) (hok : ∃ k, k < (required c).length ∧ ev.passed = (required c).take k)
    (hn : nextGate c ev = some g) :
    ∃ k, k < (required c).length ∧ (⟨ev.passed ++ [g]⟩ : Evidence) = ⟨(required c).take (k + 1)⟩ ∧ nextGate c ⟨ev.passed ++ [g]⟩ = (required c)[k + 1]? := by
  obtain ⟨k, hk, hp⟩ := hok
  have hlt := required_lt c
  have h1 : ev = ⟨(required c).take k⟩ := by cases ev; simp_all
  rw [h1, nextGate_take c k (by omega)] at hn
  have h2 : (⟨ev.passed ++ [g]⟩ : Evidence) = ⟨(required c).take (k + 1)⟩ := by
    rw [hp, List.take_add_one, hn]; rfl
  exact ⟨k, hk, h2, by rw [h2]; exact nextGate_take c (k + 1) (by omega)⟩

theorem lose_evolves (e : Entry) (h : HostId) : Evolves e (e.lose h) ∧ (e.gatesOk → (e.lose h).gatesOk) := by
  unfold Entry.lose; split <;> simp [Evolves, Entry.gatesOk, State.holder?]

theorem inv_stepCore (q : Queue) (hq : Inv q) : ∀ ev, Inv (stepCore q ev)
  | .enqueue i => by
    simp only [stepCore]; split
    · exact hq
    · exact inv_enqueue q i hq ‹_›
  | .register H => inv_register q H hq
  | .claim id h => inv_claim q id h hq
  | .start id h => by
    simp only [stepCore]; split
    · split
      · exact inv_found q id _ _ hq ‹_› ⟨rfl, Or.inr rfl⟩ (by simp [Entry.gatesOk])
      · exact hq
    · exact hq
  | .report id h o => by
    simp only [stepCore]; split
    · split
      · exact hq
      · split
        · exact inv_found q id _ _ hq ‹_› ⟨rfl, Or.inr rfl⟩ (fun _ => ⟨0, required_pos _, rfl⟩)
        · exact inv_found q id _ _ hq ‹_› ⟨rfl, Or.inr rfl⟩ (fun _ => ⟨0, required_pos _, rfl⟩)
        · exact inv_found q id _ _ hq ‹_› ⟨rfl, Or.inl rfl⟩ (by simp [Entry.gatesOk])
        · exact inv_found q id _ _ hq ‹_› ⟨rfl, Or.inl rfl⟩ (by simp [Entry.gatesOk])
        · exact inv_found q id _ _ hq ‹_› (lose_evolves _ _).1 (lose_evolves _ _).2
    · split
      · exact inv_found q id _ _ hq ‹_› (lose_evolves _ _).1 (lose_evolves _ _).2
      · exact hq
    · exact hq
  | .gate id h g ok => by
    simp only [stepCore]; split
    · rename_i it w ev l lo hf
      split
      · exact hq
      · rename_i hn
        split
        · exact inv_found q id _ _ hq hf ⟨rfl, Or.inl rfl⟩ (by simp [Entry.gatesOk])
        · have hgo : ∃ k, k < (required it.cls).length ∧ ev.passed = (required it.cls).take k := hq.gates _ (Queue.find?_some hf).1
          have hn' : nextGate it.cls ev = some g := by simp at hn; exact hn.2
          obtain ⟨k, hk, h2, h3⟩ := gate_progress it.cls ev g hgo hn'
          have h2' : ev.passed ++ [g] = (required it.cls).take (k + 1) := congrArg Evidence.passed h2
          split
          · rename_i hnone
            rw [h3] at hnone
            have : (required it.cls).length ≤ k + 1 := by simpa [List.getElem?_eq_none_iff] using hnone
            exact inv_found q id _ _ hq hf ⟨rfl, Or.inl rfl⟩ (fun _ => by
              show ev.passed ++ [g] = required it.cls
              rw [h2']; exact List.take_of_length_le this)
          · rename_i hsome
            rw [h3] at hsome
            have : k + 1 < (required it.cls).length := by simpa [List.getElem?_eq_none_iff] using hsome
            exact inv_found q id _ _ hq hf ⟨rfl, Or.inr rfl⟩ (fun _ => ⟨k + 1, this, h2'⟩)
    · exact hq
  | .reclaim id => by
    simp only [stepCore]; split
    · rename_i e hf
      split
      · exact inv_found q id _ _ hq hf (lose_evolves _ _).1 (lose_evolves _ _).2
      · exact hq
    · exact hq
  | .cancel id => by
    simp only [stepCore]; split
    · split
      · exact hq
      · exact inv_found q id _ _ hq ‹_› ⟨rfl, Or.inl rfl⟩ (by simp [Entry.gatesOk])
    · exact hq
  | .drain h => inv_drain q h hq
  | .sweep => inv_sweep q hq

theorem inv_empty : Inv Queue.empty :=
  ⟨⟨by simp [Queue.empty], by simp [Queue.empty]⟩, by simp [Queue.empty], by simp [CapacityOk, Queue.empty],
   by simp [KeysExclusive, Queue.empty], by simp [Queue.empty]⟩

theorem reachable_inv {q : Queue} (h : Reachable q) : Inv q := by
  induction h with
  | init => exact inv_empty
  | next e _ ih => have := inv_stepCore _ ih e; exact ⟨this.wf, this.held, this.cap, this.keys, this.gates⟩

/-- (a) AT MOST ONE CLAIMANT PER ITEM, for every event sequence (so even if the store gave no compare-and-swap at all): one entry per id. -/
theorem well_formed {q : Queue} (h : Reachable q) : WellFormed q := (reachable_inv h).wf

/-- (c) A host's carried weight never exceeds its capacity, for every event sequence, not only the dispatchers'. -/
theorem capacity_never_exceeded {q : Queue} (h : Reachable q) : CapacityOk q := (reachable_inv h).cap

/-- (d) Two held items never share a serialisation key, fleet-wide. -/
theorem keys_exclusive {q : Queue} (h : Reachable q) : KeysExclusive q := (reachable_inv h).keys

/-- (e) LANDED ONLY THROUGH EVERY REQUIRED GATE, in order: a landed item's evidence is exactly its class's pipeline. -/
theorem landed_only_through_gates {q : Queue} (h : Reachable q) (e : Entry) (he : e ∈ q.entries) (ev : Evidence)
    (hl : e.state = .landed ev) : ev.passed = required e.item.cls := by
  have := (reachable_inv h).gates e he
  simpa [Entry.gatesOk, hl] using this


/-! ## Determinism: `choose` reads the queue as a set (entries and registry up to order), so every host computing it from one log agrees. -/
theorem prec_trans (pr : Params) (now : Nat) (a b c : Item) (h₁ : prec pr now a b = true) (h₂ : prec pr now b c = true) : prec pr now a c = true := by
  simp only [prec, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  dsimp only [ItemId] at *
  omega

theorem prec_asym (pr : Params) (now : Nat) (a b : Item) (h₁ : prec pr now a b = true) (h₂ : prec pr now b a = true) : False := by
  simp only [prec, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at *
  dsimp only [ItemId] at *
  omega

theorem prec_total (pr : Params) (now : Nat) (a b : Item) (h : a.id ≠ b.id) : prec pr now a b = true ∨ prec pr now b a = true := by
  simp only [prec, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  dsimp only [ItemId] at *
  omega

theorem foldl_min {α : Type} (lt : α → α → Bool) (S : List α) (htr : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, lt a b = true → lt b c = true → lt a c = true)
    (htot : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → lt a b = true ∨ lt b a = true) :
    ∀ (xs : List α) (m : α), m ∈ S → (∀ x ∈ xs, x ∈ S) →
      (xs.foldl (fun m y => if lt y m then y else m) m ∈ S) ∧
      ∀ z ∈ m :: xs, z = xs.foldl (fun m y => if lt y m then y else m) m ∨ lt (xs.foldl (fun m y => if lt y m then y else m) m) z = true := by
  intro xs
  induction xs with
  | nil => intro m hm _; simp [hm]
  | cons y ys ih =>
    intro m hm hys
    have hy : y ∈ S := hys y List.mem_cons_self
    have hys' : ∀ x ∈ ys, x ∈ S := fun x hx => hys x (List.mem_cons_of_mem _ hx)
    simp only [List.foldl_cons]
    by_cases hl : lt y m = true
    · simp only [hl, ite_true]
      obtain ⟨hr, hmin⟩ := ih y hy hys'
      refine ⟨hr, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · rcases hmin y List.mem_cons_self with h | h
        · exact Or.inr (h ▸ hl)
        · exact Or.inr (htr _ hr _ hy _ hm h hl)
      · exact hmin z hz
    · simp only [hl, Bool.false_eq_true, ite_false]
      obtain ⟨hr, hmin⟩ := ih m hm hys'
      refine ⟨hr, fun z hz => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hmin z List.mem_cons_self
      · rcases List.mem_cons.1 hz with rfl | hz
        · by_cases hym : z = m
          · exact hmin z (hym ▸ List.mem_cons_self)
          · have hmy : lt m z = true := by
              rcases htot z hy m hm hym with h | h
              · exact absurd h hl
              · exact h
            rcases hmin m List.mem_cons_self with h | h
            · exact Or.inr (h ▸ hmy)
            · exact Or.inr (htr _ hr _ hm _ hy h hmy)
        · exact hmin z (List.mem_cons_of_mem _ hz)

theorem best?_perm {α : Type} (lt : α → α → Bool) {l l' : List α} (hp : l.Perm l')
    (htr : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, lt a b = true → lt b c = true → lt a c = true)
    (hasym : ∀ a ∈ l, ∀ b ∈ l, lt a b = true → lt b a = true → False)
    (htot : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → lt a b = true ∨ lt b a = true) : best? lt l = best? lt l' := by
  have htr' : ∀ a ∈ l', ∀ b ∈ l', ∀ c ∈ l', lt a b = true → lt b c = true → lt a c = true :=
    fun a ha b hb c hc => htr a (hp.mem_iff.2 ha) b (hp.mem_iff.2 hb) c (hp.mem_iff.2 hc)
  have htot' : ∀ a ∈ l', ∀ b ∈ l', a ≠ b → lt a b = true ∨ lt b a = true :=
    fun a ha b hb => htot a (hp.mem_iff.2 ha) b (hp.mem_iff.2 hb)
  cases hl : l with
  | nil => rw [hl] at hp; rw [hp.symm.eq_nil]
  | cons x xs =>
    cases hl' : l' with
    | nil => rw [hl, hl'] at hp; exact absurd hp.length_eq (by simp)
    | cons x' xs' =>
      subst hl; subst hl'
      obtain ⟨hr, hmin⟩ := foldl_min lt (x :: xs) htr htot xs x List.mem_cons_self (fun a ha => List.mem_cons_of_mem _ ha)
      obtain ⟨hr', hmin'⟩ := foldl_min lt (x' :: xs') htr' htot' xs' x' List.mem_cons_self (fun a ha => List.mem_cons_of_mem _ ha)
      simp only [best?, Option.some.injEq]
      generalize xs.foldl (fun m y => if lt y m then y else m) x = r at *
      generalize xs'.foldl (fun m y => if lt y m then y else m) x' = r' at *
      by_cases h : r = r'
      · exact h
      · exfalso
        have h1 := hmin r' (hp.mem_iff.2 hr')
        have h2 := hmin' r (hp.mem_iff.1 hr)
        rcases h1 with h1 | h1
        · exact h h1.symm
        · rcases h2 with h2 | h2
          · exact h h2
          · exact hasym r hr r' (hp.mem_iff.2 hr') h1 h2

theorem used_perm (q r : Queue) (he : q.entries.Perm r.entries) (h : HostId) : q.used h = r.used h :=
  (List.Perm.map _ he).sum_nat

theorem canClaim_perm (q r : Queue) (he : q.entries.Perm r.entries) (e : Entry) (h : Quals) : q.canClaim e h = r.canClaim e h := by
  have hl : ∀ x, x ∈ q.landedIds ↔ x ∈ r.landedIds := fun x => (List.Perm.filterMap _ he).mem_iff
  have hk : ∀ k, k ∈ q.heldKeys ↔ k ∈ r.heldKeys := fun k => by simp [Queue.heldKeys, List.mem_flatMap, List.mem_filter, he.mem_iff]
  simp only [Queue.canClaim, Queue.depsMet, Queue.keysFree, Queue.fitsNow, used_perm q r he]
  have h1 : (e.item.deps.all (· ∈ q.landedIds)) = (e.item.deps.all (· ∈ r.landedIds)) := by simp [hl]
  have h2 : (e.item.keys.all (· ∉ q.heldKeys)) = (e.item.keys.all (· ∉ r.heldKeys)) := by simp [hk]
  rw [h1, h2]

theorem deferred_perm (pr : Params) (now : Nat) (q r : Queue) (he : q.entries.Perm r.entries) (hh : q.registry.Perm r.registry)
    (me : Quals) (e : Entry) : q.deferred pr now me e = r.deferred pr now me e := by
  have : q.lighterPeer me e = r.lighterPeer me e := by
    simp only [Queue.lighterPeer, Queue.fitsNow, Queue.wrank, used_perm q r he]
    exact hh.any_eq
  simp only [Queue.deferred, this]

/-- DETERMINISM: the choice depends on what is in the queue and the registry, never on the order they are listed in. -/
theorem choose_deterministic (pr : Params) (q r : Queue) (me : Quals) (lc : Local) (he : q.entries.Perm r.entries)
    (hh : q.registry.Perm r.registry) (hq : (q.entries.map (·.item.id)).Nodup) : choose pr q me lc = choose pr r me lc := by
  unfold choose
  by_cases hr : (!ready pr me lc) = true
  · simp [hr]
  · simp only [hr, Bool.false_eq_true, ite_false]
    have hP : (fun e : Entry => q.canClaim e me && !q.deferred pr lc.now me e) = (fun e : Entry => r.canClaim e me && !r.deferred pr lc.now me e) := by
      funext e; rw [canClaim_perm q r he, deferred_perm pr lc.now q r he hh]
    have hperm : ((q.entries.filter fun e => q.canClaim e me && !q.deferred pr lc.now me e).map (·.item)).Perm
        ((r.entries.filter fun e => r.canClaim e me && !r.deferred pr lc.now me e).map (·.item)) := by
      rw [← hP]; exact (he.filter _).map _
    have hd : ∀ a ∈ ((q.entries.filter fun e => q.canClaim e me && !q.deferred pr lc.now me e).map (·.item)),
        ∀ b ∈ ((q.entries.filter fun e => q.canClaim e me && !q.deferred pr lc.now me e).map (·.item)), a ≠ b → a.id ≠ b.id := by
      intro a ha b hb hne hid
      obtain ⟨e₁, h₁, rfl⟩ := List.mem_map.1 ha
      obtain ⟨e₂, h₂, rfl⟩ := List.mem_map.1 hb
      exact hne (by rw [inj_of_nodup_map (·.item.id) hq (List.mem_filter.1 h₁).1 (List.mem_filter.1 h₂).1 hid])
    rw [best?_perm (prec pr lc.now) hperm (fun a _ b _ c _ => prec_trans pr lc.now a b c) (fun a _ b _ => prec_asym pr lc.now a b)
      (fun a ha b hb hne => prec_total pr lc.now a b (hd a ha b hb hne))]

end LungSpec.Pool
