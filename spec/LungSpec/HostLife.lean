/-! # LungSpec.HostLife: one lifecycle for every host (decision 0033)

STATUS: the pure spec of the host lifecycle (decision 0033 §1), UNWIRED: no `impl/` module imports it
and no other `spec/` module imports it either (the aggregator lists it; the lander regenerates the
aggregator). A later, separate change wires it.

Decision 0033 decides that there is ONE lifecycle for every host: a FIXED host (declared, permanent)
is an ELASTIC host (leased from a provider) with no TTL and a manual provider. It starts `ready`, it
can drain and be unhealthy, and it can NEVER terminate; the declared set is the floor, so a scale-down
returns to it. This module is the state machine and the fleet arithmetic of that sentence, and nothing
else: no I/O, no clock (the tick `now` is passed in), no provider name, no float, no heuristic, and no
default for any limit (`Policy` carries the one number and it is the caller's DATA).

Two properties are the point, and each is a theorem below. **A fixed host never terminates** (the
declared floor cannot be scaled away by a bug in the controller), and **an elastic host can always be
driven to `gone`** (a TTL is a hard lifetime, so a dead controller leaks nothing): the second is
`no_leak_of_expired` (and its general form `no_leak_of_elastic`), and it holds whatever the host holds,
because `forceTerminate` is accepted in every phase but `gone` and the running count is cleared when the
provider reports the machine destroyed.

Every `(phase, event)` pair that no rule names is REJECTED (`step` answers `none`): a transition the
spec does not intend cannot be performed by mistake, the caller keeps the host unchanged and must
decide again. -/
namespace LungSpec.HostLife

/-- What a host IS. A FIXED host is declared and permanent (one of the fleet's own machines, or any
machine a person names in the declaration); an ELASTIC host is leased from a provider and may leave.
The kind is not a role and not a capability: it says only who can take the host away. -/
inductive Kind where
  | fixed
  | elastic
  deriving DecidableEq, Repr

/-- Where a host is in its life. `requested` (the controller decided on it), `provisioning` (the
provider is making it), `bootstrapping` (it exists, and the pool-host conformance check is the only
thing between it and work), `ready` (conformant: it may claim), `unhealthy` (its heartbeat is lost: it
may not claim, and it finishes what it holds), `draining` (no new work, its items finish),
`terminating` (the machine is being destroyed; its items are lost and re-queue), `gone` (destroyed),
`failed` (it never became usable, or it became unusable while holding nothing). -/
inductive Phase where
  | requested
  | provisioning
  | bootstrapping
  | ready
  | unhealthy
  | draining
  | terminating
  | gone
  | failed
  deriving DecidableEq, Repr

/-- A host, as typed data. `running` is the number of items in flight on it (the pool's leases);
`born` is the tick its hard lifetime runs from (the declaration tick of a fixed host, the tick the
provider reported the machine for an elastic one); `ttl` is a HARD lifetime in ticks from `born`, none
for a fixed host and allowed to be none for an elastic one (`expired` then never holds: the number is
policy data, never defaulted here). -/
structure Host where
  id : String
  kind : Kind
  phase : Phase
  running : Nat
  born : Nat
  ttl : Option Nat
  deriving DecidableEq, Repr

/-- What can happen to a host. Each is a TYPED report (decision 0033 §5: signals are typed data,
never log text): the provider's status, the pool-host conformance check, the queue's heartbeat, an
item's life, the controller's decision. -/
inductive Event where
  /-- The provider reports the machine: that the provision call was accepted (from `requested`) or
  that the machine exists (from `provisioning`). The Provision port is idempotent, so a repeated
  report is the same event. -/
  | provisioned
  /-- The pool-host conformance check ran: `true` conformant, `false` not. -/
  | booted (passed : Bool)
  | heartbeatLost
  | heartbeatBack
  /-- An item starts on the host. -/
  | claim
  /-- An item ends on the host. -/
  | done
  /-- The controller takes no new work on the host (the pool's off switch, with its items finishing). -/
  | drain
  /-- A drained FIXED host goes back to `ready` (a fixed host is the floor: it is never destroyed). -/
  | resume
  /-- Graceful end: an empty, draining, elastic host is destroyed. -/
  | terminate
  /-- The controller's fuse or the host's TTL: the machine is destroyed now, items or not. -/
  | forceTerminate
  /-- The provider reports the machine is destroyed. -/
  | gone
  /-- A report that the host is not usable. -/
  | fail
  deriving DecidableEq, Repr

/-- An item ended: one fewer in flight, and never below zero (a `done` on a host that holds nothing is
rejected, because an item that is not running cannot end). -/
def itemDone (h : Host) : Option Host :=
  match h.running with
  | 0 => none
  | k + 1 => some { h with running := k }

/-- A drained FIXED host returns to `ready`. An elastic host in `draining` is on its way out and has
no way back: the declared set is the floor, and an elastic host is not part of it. -/
def resumed (h : Host) : Option Host :=
  match h.kind with
  | .fixed => some { h with phase := .ready }
  | .elastic => none

/-- Graceful `terminate`: an ELASTIC host, `draining`, with nothing in flight. A fixed host has no
graceful end at all. -/
def terminated (h : Host) : Option Host :=
  match h.kind, h.running with
  | .elastic, 0 => some { h with phase := .terminating }
  | _, _ => none

/-- `forceTerminate`: the controller's fuse or the host's TTL. Valid for an ELASTIC host in every phase
but `gone`, holding items or not; a fixed host is never destroyed by a fuse, and the items a host holds
are not touched here (they lapse and re-queue, and `lostOnForce` reads how many). -/
def forced (h : Host) : Option Host :=
  match h.kind, h.phase with
  | .elastic, .gone => none
  | .elastic, _ => some { h with phase := .terminating }
  | .fixed, _ => none

/-- The provider reports the machine destroyed: `terminating` becomes `gone`, and the running count is
cleared, because nothing runs on a machine that is gone. The count was readable while the host was
`terminating` (`lostOnForce`): those leases lapse and re-queue as the pool's `lost` outcome. A fixed
host is never gone. -/
def destroyed (h : Host) : Option Host :=
  match h.kind with
  | .elastic => some { h with phase := .gone, running := 0 }
  | .fixed => none

/-- A report that the host is not usable, accepted only while it holds NO item. A host with items in
flight is not written off by a report: it is drained, or force-terminated, so that every item it holds
is accounted for (`lostOnForce`) instead of vanishing with the host. -/
def failedFrom (h : Host) : Option Host :=
  match h.running with
  | 0 => some { h with phase := .failed }
  | _ => none

/-- One step of a host's life, at tick `now`. `none` is a REJECTED transition: the host is unchanged by
the caller, which must decide again (a rejected step is a question about the controller's state, never
a transition to be guessed). Every pair below is matched explicitly, so each equation reduces by `rfl`.

THE RULES (decision 0033; every `(phase, event)` pair not listed here is rejected):

* `provisioned` takes `requested` to `provisioning` (the provider accepted the call) and `provisioning`
  to `bootstrapping` (the machine exists). The second sets `born := now`, so an elastic host's hard
  lifetime runs from the tick the machine exists.
* the pool-host conformance check: `booted true` takes `bootstrapping` to `ready`, `booted false` takes
  it to `failed`. Nothing else boots, so a host that failed the check never becomes claimable.
* `claim` is accepted in `ready` only, and it increments `running`.
* `done` decrements `running`, is accepted where an item can be running (`ready`, `unhealthy`,
  `draining`) and only when `running > 0`. It is NOT accepted on a `terminating` host: that host's
  items were lost when it was destroyed, and the count is cleared when the provider reports the
  machine `gone`, so a `done` there would claim an item outlived its machine.
* `heartbeatLost` takes `ready` to `unhealthy`; `heartbeatBack` takes `unhealthy` back to `ready`.
  Whether the host still conforms after the loss (the conformance recheck) is the caller's business.
* `drain` takes `ready` or `unhealthy` to `draining`; `resume` takes a FIXED host in `draining` to
  `ready` and is rejected for an elastic one.
* `terminate` is accepted only for an ELASTIC host in `draining` with `running = 0`.
* `forceTerminate` is accepted for an ELASTIC host in any phase but `gone`, whatever it holds, and it is
  the only transition that reaches `terminating` while items are in flight.
* `gone` takes an ELASTIC host in `terminating` to `gone`.
* a FIXED host rejects `terminate`, `forceTerminate` and `gone`: it never terminates.
* `fail` takes any phase but `failed` and `gone` to `failed`, only while `running = 0`. -/
def step (now : Nat) (h : Host) (e : Event) : Option Host :=
  match h.phase, e with
  -- the provider reports the machine
  | .requested, .provisioned => some { h with phase := .provisioning }
  | .provisioning, .provisioned => some { h with phase := .bootstrapping, born := now }
  -- the pool-host conformance check
  | .bootstrapping, .booted true => some { h with phase := .ready }
  | .bootstrapping, .booted false => some { h with phase := .failed }
  -- items
  | .ready, .claim => some { h with running := h.running + 1 }
  | .ready, .done => itemDone h
  | .unhealthy, .done => itemDone h
  | .draining, .done => itemDone h
  -- health
  | .ready, .heartbeatLost => some { h with phase := .unhealthy }
  | .unhealthy, .heartbeatBack => some { h with phase := .ready }
  -- drain, and back for a fixed host
  | .ready, .drain => some { h with phase := .draining }
  | .unhealthy, .drain => some { h with phase := .draining }
  | .draining, .resume => resumed h
  -- the end of an elastic host
  | .draining, .terminate => terminated h
  | _, .forceTerminate => forced h
  | .terminating, .gone => destroyed h
  -- a report that the host is not usable
  | .requested, .fail => failedFrom h
  | .provisioning, .fail => failedFrom h
  | .bootstrapping, .fail => failedFrom h
  | .ready, .fail => failedFrom h
  | .unhealthy, .fail => failedFrom h
  | .draining, .fail => failedFrom h
  | .terminating, .fail => failedFrom h
  | _, _ => none

/-! ## Reachability -/

/-- **`Reach` is the reflexive-transitive closure of `step` at some tick**: a host is reachable from
another when it is that host, or when one accepted report at some `now` leads to a host from which the
rest is reachable. It is an inductive relation, not a list of events, so its induction principle is
what a theorem about every run is proved with (`Reach.invariant`). -/
inductive Reach : Host → Host → Prop where
  | refl (h : Host) : Reach h h
  | head {now : Nat} {e : Event} {a b c : Host} (hs : step now a e = some b) (hr : Reach b c) :
      Reach a c

theorem reach_of_step {now : Nat} {e : Event} {a b : Host} (hs : step now a e = some b) : Reach a b :=
  Reach.head hs (Reach.refl b)

theorem Reach.trans {a b c : Host} (hab : Reach a b) : Reach b c → Reach a c := by
  induction hab with
  | refl => exact fun h => h
  | head hs _ ih => exact fun h => Reach.head hs (ih h)

/-- **The induction principle a run is proved with**: a property every accepted step preserves holds at
the end of every run whose start has it. Every theorem below about "every host reachable from ..." is
this lemma with one invariant. -/
theorem Reach.invariant (P : Host → Prop)
    (hstep : ∀ (now : Nat) (a b : Host) (e : Event), step now a e = some b → P a → P b)
    {h0 h1 : Host} (hr : Reach h0 h1) (h0P : P h0) : P h1 := by
  induction hr with
  | refl => exact h0P
  | head hs _ ih => exact ih (hstep _ _ _ _ hs ‹P _›)

/-! ## The vocabulary the theorems are stated in -/

/-- A host may take a new item: it is `ready`. Nothing else is claimable — a `requested`,
`provisioning` or `bootstrapping` host is not made yet, an `unhealthy` one has lost its heartbeat, a
`draining` or `terminating` one is on its way out, and a `gone` or `failed` one has nothing to run. -/
def claimable (h : Host) : Bool := decide (h.phase = .ready)

theorem claimable_iff (h : Host) : claimable h = true ↔ h.phase = .ready := by
  unfold claimable
  cases hh : decide (h.phase = .ready) <;> simp_all

/-- The items whose leases will lapse and re-queue: the number in flight on the host. Decision 0033 §5
puts the running count in the host's typed status row, so a controller that terminates a host reads it
off the host itself, and it is exactly the number that re-queues as the pool's `lost` outcome. -/
def lostOnForce (h : Host) : Nat := h.running

/-- The phases in which an item can be running: the host serves (it is conformant and may claim), it
has lost its heartbeat but still finishes what it holds, it drains, or it is `terminating` — its items
were lost when the machine was destroyed and are re-queuing, which is why the count is still there to
be read (`lostOnForce`) until the provider reports the machine `gone`. -/
def Serving (p : Phase) : Prop :=
  p = .ready ∨ p = .unhealthy ∨ p = .draining ∨ p = .terminating

/-- A host's hard lifetime has run out: it was born `t` ticks ago or more. `False` for a host with no
TTL (a fixed host, or an elastic one whose policy gives it none), so a host without a TTL never expires
and its end is the controller's decision alone. -/
def expired (now : Nat) (h : Host) : Prop :=
  match h.ttl with
  | some t => h.born + t ≤ now
  | none => False

instance (now : Nat) (h : Host) : Decidable (expired now h) := by
  unfold expired; split <;> infer_instance

theorem expired_iff (now : Nat) (h : Host) : expired now h ↔ ∃ t, h.ttl = some t ∧ h.born + t ≤ now := by
  unfold expired; cases h.ttl <;> simp

theorem not_expired_of_none (now : Nat) (h : Host) (hn : h.ttl = none) : ¬ expired now h := by
  rw [expired_iff]; rintro ⟨t, ht, _⟩; rw [hn] at ht; cases ht

/-- The fleet policy. One number, and it is DATA: how many elastic hosts may be live at once (decision
0033 §6 — a maximum elastic host count, named with the harm it prevents, namely a controller that
provisions without bound and spends without bound). This spec computes no default for it and applies
none: `Policy.maxElastic` is whatever the policy data says. -/
structure Policy where
  maxElastic : Nat
  deriving DecidableEq, Repr

/-- The fleet, as a list: the declared fixed hosts (the floor) plus the elastic ones that exist now. -/
abbrev Fleet := List Host

def isElastic (h : Host) : Bool :=
  match h.kind with
  | .elastic => true
  | .fixed => false

/-- `gone` and `failed` are the phases in which a host is no longer capacity. -/
def isDead (p : Phase) : Bool :=
  match p with
  | .gone => true
  | .failed => true
  | _ => false

/-- The elastic hosts that are live: elastic, and not `gone` or `failed`. A fixed host is never counted
here (it is the floor and needs no lease), and a destroyed one is not counted either (it is gone, and
its provider resource with it). -/
def liveElastic (f : Fleet) : Fleet := f.filter (fun h => isElastic h && !isDead h.phase)

/-- The fleet's capacity for new work: the claimable hosts, counted. -/
def capacity (f : Fleet) : Nat := (f.filter claimable).length

/-- May the controller provision one more elastic host? True iff the live elastic hosts are strictly
below the policy's maximum; `decide` because the comparison is decidable and this is code, not prose. -/
def admitProvision (p : Policy) (f : Fleet) : Bool := decide ((liveElastic f).length < p.maxElastic)

/-! The filter characterisations the fleet arithmetic is proved with. -/

theorem claimable_of_ready {h : Host} (hp : h.phase = .ready) : claimable h = true := by
  simp [claimable, hp]

theorem claimable_not_of_not_ready {h : Host} (hp : h.phase ≠ .ready) : claimable h = false := by
  simp [claimable, hp]

theorem isElastic_fixed {i : String} {p : Phase} {r b : Nat} {t : Option Nat} :
    isElastic ⟨i, .fixed, p, r, b, t⟩ = false := rfl

theorem isElastic_elastic {i : String} {p : Phase} {r b : Nat} {t : Option Nat} :
    isElastic ⟨i, .elastic, p, r, b, t⟩ = true := rfl

theorem isDead_gone : isDead .gone = true := rfl
theorem isDead_failed : isDead .failed = true := rfl

/-! ## (a) A claim lands only on a `ready` host -/

/-- **(a)** A `claim` is accepted only in `ready`: the host that ends up holding a new item was
`ready` when the item started. -/
theorem claim_only_ready (now : Nat) (h h' : Host) (hs : step now h .claim = some h') :
    h.phase = .ready := by
  cases hp : h.phase <;> simp_all [step]

/-- **(a)** And it increments the number of items in flight by one. -/
theorem claim_increments (now : Nat) (h h' : Host) (hs : step now h .claim = some h') :
    h'.running = h.running + 1 := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  cases p <;> simp_all [step]
  subst hs
  rfl

/-- **(a)** Every phase but `ready` rejects `claim` (`step` answers `none`, so the caller keeps the host
unchanged): no item starts on such a host. -/
theorem claim_rejected_outside_ready (now : Nat) (h : Host) (hp : h.phase ≠ .ready) :
    step now h .claim = none := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  cases p <;> simp_all [step]

/-- **(a)**, phase by phase: a `requested`, `provisioning`, `bootstrapping`, `unhealthy`, `draining`,
`terminating`, `gone` or `failed` host rejects `claim`, so it is never given a new item. -/
theorem claim_rejected_by_phase (now : Nat) (h : Host) (hp : h.phase = .requested ∨
    h.phase = .provisioning ∨ h.phase = .bootstrapping ∨ h.phase = .unhealthy ∨
    h.phase = .draining ∨ h.phase = .terminating ∨ h.phase = .gone ∨ h.phase = .failed) :
    step now h .claim = none := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  simp only at hp
  rcases hp with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;> (subst h1; rfl)

/-! ## (b) An item runs only on a host that serves -/

/-- A host either holds nothing, or it is in a serving phase (`ready`, `unhealthy`, `draining`,
`terminating`). Every accepted step preserves it: a claim only happens in `ready`, a `done` leaves the
phase alone, `provisioned` and `booted` are only reachable with nothing in flight, and the transitions
that destroy or fail a host clear the count. The steps are unrolled with `split` rather than
`simp_all`, because a `match` on the whole phase list does not reduce under `simp`. -/
theorem step_zero_or_serving (now : Nat) (h h' : Host) (e : Event) (hs : step now h e = some h')
    (hP : h.running = 0 ∨ Serving h.phase) : h'.running = 0 ∨ Serving h'.phase := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  cases p <;> cases e
  all_goals (try (simp only [step, Option.some.injEq] at hs))
  all_goals (try (simp only [itemDone, resumed, terminated, forced, destroyed, failedFrom] at hs))
  all_goals (try (repeat' (split at hs)))
  all_goals (try (cases hs))
  all_goals (try (subst h'))
  all_goals (try (repeat' (split at hs)))
  all_goals (try (cases hs))
  all_goals (try (subst h'))
  all_goals simp_all [Serving]
  all_goals omega

/-- **(b)** An item never runs on a host that is still being made, or is already gone: from any host
that holds nothing, a non-zero count of items in flight puts the phase in `ready`, `unhealthy`,
`draining` or `terminating`. -/
theorem running_implies_serving_from (h0 : Host) (h : Host) (hzero : h0.running = 0) (hr : Reach h0 h)
    (hpos : h.running > 0) : Serving h.phase := by
  have hP : h.running = 0 ∨ Serving h.phase :=
    Reach.invariant (fun x => x.running = 0 ∨ Serving x.phase)
      (fun now a b e hs hP => step_zero_or_serving now a b e hs hP) hr (Or.inl hzero)
  rcases hP with h1 | h1
  · omega
  · exact h1

/-- **(b)** An item never runs on a host that is still being made or is already gone: for every host
reachable from a host that holds nothing and begins at `requested`, a non-zero count of items in
flight puts the phase in `ready`, `unhealthy`, `draining` or `terminating`.

The start phase is kept because the item names its start. It is not what makes the conclusion true —
the empty count is — so the same proof serves a host that starts in ANY phase
(`running_implies_serving_from`), and the phase hypothesis is read here rather than assumed. -/
theorem running_implies_serving (h0 : Host) (h : Host) (hzero : h0.running = 0)
    (hreq : h0.phase = .requested) (hr : Reach h0 h) (hpos : h.running > 0) : Serving h.phase := by
  obtain ⟨i, k, p, r, b, t⟩ := h0
  simp only at hreq
  subst hreq
  exact running_implies_serving_from ⟨i, k, .requested, r, b, t⟩ h hzero hr hpos

/-- **(b)**, in the negative: from a host that holds nothing, no reachable host is in `requested`,
`provisioning`, `bootstrapping`, `gone` or `failed` while it holds an item. -/
theorem not_running_making_or_gone (h0 : Host) (h : Host) (hzero : h0.running = 0) (hr : Reach h0 h)
    (hp : h.phase = .requested ∨ h.phase = .provisioning ∨ h.phase = .bootstrapping ∨
      h.phase = .gone ∨ h.phase = .failed) : h.running = 0 := by
  by_cases hz : h.running = 0
  · exact hz
  exfalso
  have hpos : h.running > 0 := by omega
  have hs := running_implies_serving_from h0 h hzero hr hpos
  unfold Serving at hs
  rcases hs with h1 | h1 | h1 | h1 <;> rcases hp with h2 | h2 | h2 | h2 | h2 <;>
    rw [h2] at h1 <;> exact absurd h1 (by simp)

/-! ## (c) A fixed host never terminates -/

theorem terminated_fixed (i : String) (p : Phase) (r b : Nat) (t : Option Nat) :
    terminated ⟨i, .fixed, p, r, b, t⟩ = none := rfl

theorem forced_fixed (i : String) (p : Phase) (r b : Nat) (t : Option Nat) :
    forced ⟨i, .fixed, p, r, b, t⟩ = none := rfl

theorem destroyed_fixed (i : String) (p : Phase) (r b : Nat) (t : Option Nat) :
    destroyed ⟨i, .fixed, p, r, b, t⟩ = none := rfl

/-- An accepted step on a FIXED host keeps the kind `fixed` and never puts the host in `terminating`
or `gone`. Nothing else in `step` names those two phases, and the three elastic ends (`terminate`,
`forceTerminate`, `gone`) are all rejected on a fixed host. -/
theorem step_fixed_stays (now : Nat) (h h' : Host) (e : Event) (hs : step now h e = some h')
    (hk : h.kind = .fixed) : h'.kind = .fixed ∧ h'.phase ≠ .terminating ∧ h'.phase ≠ .gone := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  change k = .fixed at hk
  subst hk
  cases p <;> cases e
  all_goals (try (simp only [step, Option.some.injEq] at hs))
  all_goals (try (simp only [itemDone, resumed, terminated, forced, destroyed, failedFrom] at hs))
  all_goals (try (repeat' (split at hs)))
  all_goals (try (cases hs))
  all_goals (try (subst h'))
  all_goals simp_all

/-- **(c) A FIXED HOST NEVER TERMINATES.** For every host reachable from a fixed host, the kind is still
`fixed` and the phase is never `terminating` and never `gone`. A fixed host is the floor of the fleet:
no sequence of reports — the controller's fuse, a TTL, a provider's news — takes it away, so a
scale-down always has somewhere to return to.

"A fixed host" is the host decision 0033 declares: it starts `ready` (`hready`). The hypothesis is on
the start because `Host` is a product type, so a value can be written down in any phase, while what the
decision says — and what `step_fixed_stays` proves with no phase hypothesis at all — is that no STEP
takes a fixed host to `terminating` or `gone`. -/
theorem fixed_never_terminates (h0 : Host) (h : Host) (hk : h0.kind = .fixed)
    (hready : h0.phase = .ready) (hr : Reach h0 h) :
    h.kind = .fixed ∧ h.phase ≠ .terminating ∧ h.phase ≠ .gone :=
  Reach.invariant (fun x => x.kind = .fixed ∧ x.phase ≠ .terminating ∧ x.phase ≠ .gone)
    (fun now a b e hs hP => step_fixed_stays now a b e hs hP.1)
    hr ⟨hk, by rw [hready]; simp, by rw [hready]; simp⟩

/-- **(c)**, from any phase that is not already an end: the same conclusion for a fixed host written
down in any of the phases a fixed host can be in. This is the general form the induction actually
proves. -/
theorem fixed_never_terminates_of_start (h0 : Host) (h : Host) (hk : h0.kind = .fixed)
    (hstart : h0.phase ≠ .terminating ∧ h0.phase ≠ .gone) (hr : Reach h0 h) :
    h.kind = .fixed ∧ h.phase ≠ .terminating ∧ h.phase ≠ .gone :=
  Reach.invariant (fun x => x.kind = .fixed ∧ x.phase ≠ .terminating ∧ x.phase ≠ .gone)
    (fun now a b e hs hP => step_fixed_stays now a b e hs hP.1)
    hr ⟨hk, hstart.1, hstart.2⟩

/-- **(c)**, in the vocabulary of the phases: a fixed host that starts `ready` is never `gone`, so no
provider report removes it from the fleet. -/
theorem fixed_never_gone (h0 : Host) (h : Host) (hk : h0.kind = .fixed) (hready : h0.phase = .ready)
    (hr : Reach h0 h) : h.phase ≠ .gone :=
  (fixed_never_terminates h0 h hk hready hr).2.2

/-! ## (d) Graceful termination is accepted only for an empty host -/

/-- **(d)** A graceful `terminate` is accepted only when the host holds nothing: no item is ever dropped
by a graceful end. -/
theorem terminate_running_zero (now : Nat) (h h' : Host) (hs : step now h .terminate = some h') :
    h.running = 0 := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  cases r <;> cases p <;> cases k <;> simp_all [step, terminated]

/-- **(d)**, the other half: an elastic, draining, empty host IS terminated by it, so the rule is not
vacuous. -/
theorem terminate_draining_empty (now : Nat) (h : Host) (hk : h.kind = .elastic)
    (hp : h.phase = .draining) (hr : h.running = 0) :
    ∃ h', step now h .terminate = some h' ∧ h'.phase = .terminating := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  simp only at hk hp hr
  subst hk; subst hp; subst hr
  exact ⟨_, rfl, rfl⟩

/-- **(d)**, from the other side: a host that holds an item cannot be gracefully terminated at all. -/
theorem terminate_rejected_with_items (now : Nat) (h : Host) (hr : h.running > 0) :
    step now h .terminate = none := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  simp only at hr
  cases r <;> cases p <;> cases k <;> simp_all [step, terminated]

/-! ## (e) `forceTerminate` is the one way to `terminating` with items in flight -/

/-- **(e)** The only transition that reaches `terminating` while items are in flight is
`forceTerminate`: a graceful `terminate` requires an empty host (d), and no other rule names
`terminating`. -/
theorem terminating_with_items_is_force (now : Nat) (h h' : Host) (e : Event)
    (hs : step now h e = some h') (hp : h'.phase = .terminating) (hr : h'.running > 0) :
    e = .forceTerminate := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  cases p <;> cases e
  all_goals (try (simp only [step, Option.some.injEq] at hs))
  all_goals (try (simp only [itemDone, resumed, terminated, forced, destroyed, failedFrom] at hs))
  all_goals (try (repeat' (split at hs)))
  all_goals (try (cases hs))
  all_goals (try (subst h'))
  all_goals simp_all

/-- `forceTerminate` is the `forced` rule on every host: the pattern in `step` for that event is
`forced`, whatever the phase. -/
theorem step_force (now : Nat) (i : String) (k : Kind) (p : Phase) (r b : Nat) (t : Option Nat) :
    step now ⟨i, k, p, r, b, t⟩ .forceTerminate = forced ⟨i, k, p, r, b, t⟩ := by
  cases p <;> rfl

/-- **(e)** `forceTerminate` carries the count of items in flight across the transition: `lostOnForce`
read off the `terminating` host is the number of leases that lapse and re-queue, and it is the count
the host held when the fuse fired. -/
theorem lostOnForce_forced (now : Nat) (h h' : Host) (hs : step now h .forceTerminate = some h') :
    lostOnForce h' = lostOnForce h := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  obtain ⟨i', k', p', r', b', t'⟩ := h'
  rw [step_force] at hs
  cases k <;> cases p <;> simp_all [forced, lostOnForce]

/-- **(e)** And when the provider reports the machine destroyed the count is zero, because nothing runs
on a machine that is gone: the items were lost at the termination and re-queued there, which is why
`lostOnForce` must be read while the host is still `terminating`. -/
theorem lostOnForce_destroyed (now : Nat) (h h' : Host) (hs : step now h .gone = some h') :
    lostOnForce h' = 0 := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  obtain ⟨i', k', p', r', b', t'⟩ := h'
  cases k <;> cases p <;> simp_all [step, destroyed, lostOnForce]

/-- The phase of a host the provider reports destroyed. -/
theorem gone_phase (now : Nat) (h h' : Host) (hs : step now h .gone = some h') : h'.phase = .gone := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  obtain ⟨i', k', p', r', b', t'⟩ := h'
  cases p <;> cases k <;> simp_all [step, destroyed]

/-- The phase of a forced host. -/
theorem forced_phase (now : Nat) (h h' : Host) (hs : step now h .forceTerminate = some h') :
    h'.phase = .terminating := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  obtain ⟨i', k', p', r', b', t'⟩ := h'
  rw [step_force] at hs
  cases k <;> cases p <;> simp_all [forced]

/-- **(e)**, the chain: an elastic host holding `n` items is force-terminated, the `terminating` host
reads `n` lost leases (`lostOnForce`), and the report that it is destroyed clears them. -/
theorem force_losses_every_item (now : Nat) (h h1 h2 : Host) (n : Nat) (hr : h.running = n)
    (hs1 : step now h .forceTerminate = some h1) (hs2 : step now h1 .gone = some h2) :
    lostOnForce h1 = n ∧ lostOnForce h2 = 0 ∧ h2.phase = .gone := by
  have e1 : lostOnForce h1 = lostOnForce h := lostOnForce_forced now h h1 hs1
  refine ⟨?_, lostOnForce_destroyed now h1 h2 hs2, gone_phase now h1 h2 hs2⟩
  simp only [lostOnForce] at e1 ⊢
  omega

/-- A `terminating` ELASTIC host is taken to `gone` by the provider's report: this is the last step of
an elastic host's life. The kind is a hypothesis because a fixed host never terminates at all (`(c)`),
so no fixed host can be the one that takes this step. -/
theorem end_of_terminating (now : Nat) (h : Host) (hk : h.kind = .elastic)
    (hp : h.phase = .terminating) : ∃ h', step now h .gone = some h' ∧ h'.phase = .gone := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  simp only at hk hp
  subst hk
  subst hp
  exact ⟨_, rfl, rfl⟩


/-! ## (f) No leak: a TTL is a hard lifetime -/

/-- **The fuse is always accepted on an elastic host that is not gone**, whatever it holds and in
whatever phase it is. This is the property a dead controller depends on: nothing has to be alive to
decide an elastic host's end. -/
theorem forced_of_elastic (now : Nat) (h : Host) (hk : h.kind = .elastic) (hp : h.phase ≠ .gone) :
    ∃ h', step now h .forceTerminate = some h' ∧ h'.phase = .terminating ∧ h'.kind = .elastic := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  simp only at hk hp
  subst hk
  cases p <;> simp_all [step, forced]

/-- **(f) NO LEAK, the general form.** An ELASTIC host that is not already `gone` can be
force-terminated at `now`, and the report that its machine is destroyed then takes it to `gone`: the
controller can always drive it out of the fleet, so a leaked elastic host is not a state the machine can
be stuck in. Nothing about a TTL is needed for this, which is exactly why a TTL cannot keep a host
alive: the fuse and the report are accepted with whatever the host holds. -/
theorem no_leak_of_elastic (now : Nat) (h : Host) (hk : h.kind = .elastic) (hng : h.phase ≠ .gone) :
    ∃ h1 h2, step now h .forceTerminate = some h1 ∧ h1.phase = .terminating ∧
      step now h1 .gone = some h2 ∧ h2.phase = .gone := by
  obtain ⟨h1, hs1, hp1, hk1⟩ := forced_of_elastic now h hk hng
  obtain ⟨h2, hs2, hp2⟩ := end_of_terminating now h1 hk1 hp1
  exact ⟨h1, h2, hs1, hp1, hs2, hp2⟩

/-- **(f) NO LEAK on a spent TTL.** An elastic host whose hard lifetime has run out (`expired now h`)
and which is not already `gone` can be driven to `gone` at `now`. The TTL is the controller's trigger
and is kept in the statement because it is the condition under which the fuse FIRES; the proof shows
the conclusion holds without it (`no_leak_of_elastic`), so an expired host is the easy case of a
property every elastic host has. -/
theorem no_leak_of_expired (now : Nat) (h : Host) (hk : h.kind = .elastic) (hexp : expired now h)
    (hng : h.phase ≠ .gone) :
    ∃ h1 h2, step now h .forceTerminate = some h1 ∧ h1.phase = .terminating ∧
      step now h1 .gone = some h2 ∧ h2.phase = .gone := by
  -- the hypothesis is read: it says the host HAS a TTL that ran out, which is the condition the fuse
  -- fires on. The general form needs neither the TTL nor the birth tick, so the conclusion follows.
  obtain ⟨t, httl, hle⟩ := (expired_iff now h).mp hexp
  exact no_leak_of_elastic now h hk hng

/-! ## (g) The provision admission is bounded by the policy -/

/-- A host in `liveElastic` is in the fleet, is elastic and is not dead — so the filter cannot be read as
counting a fixed host or a destroyed one. -/
theorem mem_liveElastic {h : Host} {f : Fleet} (hm : h ∈ liveElastic f) :
    h ∈ f ∧ isElastic h = true ∧ isDead h.phase = false := by
  unfold liveElastic at hm
  rw [List.mem_filter] at hm
  exact ⟨hm.1, by simpa using hm.2⟩

/-- `liveElastic` only ever removes hosts: it is a sublist of the fleet. -/
theorem liveElastic_subset (f : Fleet) : liveElastic f ⊆ f := by
  intro h hm
  exact (mem_liveElastic hm).1

/-- **(g)** `admitProvision` true says exactly what it means: the live elastic hosts are strictly below
the policy's maximum. -/
theorem admitProvision_iff (p : Policy) (f : Fleet) :
    admitProvision p f = true ↔ (liveElastic f).length < p.maxElastic := by
  unfold admitProvision
  exact decide_eq_true_iff

/-- **(g)**, the refusing side: `admitProvision` false is exactly "the live elastic hosts are at or past
the maximum". -/
theorem admitProvision_false_iff (p : Policy) (f : Fleet) :
    admitProvision p f = false ↔ ¬ (liveElastic f).length < p.maxElastic := by
  unfold admitProvision
  cases hh : decide ((liveElastic f).length < p.maxElastic) <;> simp_all

/-- A live elastic host conses onto `liveElastic`: it is elastic and not dead, so the filter keeps it. -/
theorem liveElastic_elastic_cons {f : Fleet} {i : String} {p : Phase} {r b : Nat} {t : Option Nat}
    (hd : isDead p = false) :
    liveElastic (⟨i, .elastic, p, r, b, t⟩ :: f) = ⟨i, .elastic, p, r, b, t⟩ :: liveElastic f := by
  unfold liveElastic
  rw [List.filter_cons]
  have hpred : (isElastic ⟨i, .elastic, p, r, b, t⟩ && !isDead (⟨i, .elastic, p, r, b, t⟩ : Host).phase) = true := by
    rw [isElastic_elastic]
    simpa using hd
  rw [hpred]
  rfl

/-- **(g)** The bound holds after a provision: if the policy admits one, then adding an elastic host
that is not dead keeps the live count at most `maxElastic`. A fixed host or a `gone` one cannot be
smuggled in as elastic capacity (`liveElastic` filters both out), which is what makes the number a real
bound on spending rather than on the length of a list. -/
theorem admit_then_provision_bounded (p : Policy) (f : Fleet) (i : String) (ph : Phase)
    (r b : Nat) (t : Option Nat) (hadm : admitProvision p f = true) (hd : isDead ph = false) :
    (liveElastic (⟨i, .elastic, ph, r, b, t⟩ :: f)).length ≤ p.maxElastic := by
  rw [liveElastic_elastic_cons hd, List.length_cons]
  have hlt := (admitProvision_iff p f).mp hadm
  omega

/-! ## (h) Capacity counts exactly the claimable hosts, and a drain never raises it -/

/-- **(h)** A host is in the capacity list exactly when it is in the fleet and is `ready`. -/
theorem mem_capacity_list {h : Host} {f : Fleet} :
    h ∈ f.filter claimable ↔ h ∈ f ∧ h.phase = .ready := by
  rw [List.mem_filter, claimable_iff]

/-- **(h)** Capacity counts exactly the claimable hosts: its value is the length of the claimable
sublist, and that sublist holds exactly the fleet's `ready` hosts — no `unhealthy`, `draining`,
`terminating`, `gone`, `failed` or unmade host is in it, and every `ready` one is. -/
theorem capacity_counts (f : Fleet) :
    capacity f = (f.filter claimable).length ∧ ∀ h : Host, (h ∈ f.filter claimable ↔ h ∈ f ∧ h.phase = .ready) :=
  ⟨rfl, fun _ => mem_capacity_list⟩

/-- **(h)** Nothing but a `ready` host is counted: a host that is not `ready` is not in the capacity
list at all. -/
theorem not_mem_capacity_list {h : Host} {f : Fleet} (hp : h.phase ≠ .ready) :
    h ∉ f.filter claimable := by
  rw [mem_capacity_list]; exact fun hx => hp hx.2

/-- A host that is NOT claimable adds nothing to capacity: a fleet led by it counts no more hosts than the
same fleet led by any host. -/
theorem capacity_cons_le {f : Fleet} {h h' : Host} (hnc : claimable h' = false) :
    capacity (h' :: f) ≤ capacity (h :: f) := by
  unfold capacity
  rw [List.filter_cons, List.filter_cons, hnc]
  cases hh : claimable h <;> simp

/-- **(h)** A `drain` never raises capacity: the host that drains was `ready` or `unhealthy`, and the
drained host is not claimable, so the number of hosts that can take new work does not grow. -/
theorem drain_never_raises_capacity (now : Nat) (h h' : Host) (f : Fleet)
    (hs : step now h .drain = some h') : capacity (h' :: f) ≤ capacity (h :: f) := by
  have h'p : h'.phase = .draining := by
    obtain ⟨i, k, p, r, b, t⟩ := h
    obtain ⟨i', k', p', r', b', t'⟩ := h'
    cases p <;> simp_all [step]
  refine capacity_cons_le ?_
  exact claimable_not_of_not_ready (by rw [h'p]; simp)

/-! ## (i) A failed conformance check never makes a host claimable -/

/-- **(i)** The conformance check that fails is accepted only in `bootstrapping`, and it goes to
`failed`: it never lands in `ready`. -/
theorem booted_false_fails (now : Nat) (h h' : Host) (hs : step now h (.booted false) = some h') :
    h.phase = .bootstrapping ∧ h'.phase = .failed := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  obtain ⟨i', k', p', r', b', t'⟩ := h'
  cases p <;> simp_all [step]

/-- **(i)** So a host the check failed is not claimable. -/
theorem booted_false_not_claimable (now : Nat) (h h' : Host) (hs : step now h (.booted false) = some h') :
    claimable h' = false := by
  have hp := (booted_false_fails now h h' hs).2
  exact claimable_not_of_not_ready (by rw [hp]; simp)

/-- **(i)** A host that a `booted` event leaves `ready` was booted by the check that PASSED: `pass = true`
is the only value that reaches `ready`, so no host the check failed can be claimable by that route. -/
theorem booted_true_of_ready (now : Nat) (h h' : Host) (pass : Bool) (hs : step now h (.booted pass) = some h')
    (h'p : h'.phase = .ready) : pass = true := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  obtain ⟨i', k', p', r', b', t'⟩ := h'
  simp only at h'p
  subst h'p
  cases p <;> cases pass <;> simp_all [step]

/-- From a `failed` host every accepted step lands in `failed`, `terminating` or `gone`: nothing writes
a host back out of `failed`. -/
theorem step_failed_stays (now : Nat) (h h' : Host) (e : Event) (hs : step now h e = some h')
    (hf : h.phase = .failed) : h'.phase = .failed ∨ h'.phase = .terminating ∨ h'.phase = .gone := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  simp only at hf
  subst hf
  obtain ⟨i', k', p', r', b', t'⟩ := h'
  cases e <;> cases k <;> simp_all [step, forced]

/-- From a `terminating` host every accepted step lands in `terminating`, `gone` or `failed`: a host that
is being destroyed never goes back to serving. -/
theorem step_terminating_stays (now : Nat) (h h' : Host) (e : Event) (hs : step now h e = some h')
    (ht : h.phase = .terminating) : h'.phase = .terminating ∨ h'.phase = .gone ∨ h'.phase = .failed := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  simp only at ht
  subst ht
  cases e <;> cases k
  all_goals (try (simp only [step] at hs))
  all_goals (try (simp only [forced, destroyed, failedFrom] at hs))
  all_goals (try (repeat' (split at hs)))
  all_goals (try (cases hs))
  all_goals (try (subst h'))
  all_goals simp_all

/-- A `gone` host takes no step at all: it is destroyed, and every event is rejected. -/
theorem step_gone_none (now : Nat) (h : Host) (e : Event) (hg : h.phase = .gone) :
    step now h e = none := by
  obtain ⟨i, k, p, r, b, t⟩ := h
  simp only at hg
  subst hg
  cases e <;> cases k <;> simp [step, forced]

/-- **(i) A FAILED CONFORMANCE NEVER MAKES A HOST CLAIMABLE.** No host reachable from a host whose
conformance check failed can take a new item: it is `failed`, and from `failed` a host goes only to
`failed`, `terminating` or `gone`, none of which is claimable. -/
theorem failed_never_claimable (h0 : Host) (h : Host) (hf : h0.phase = .failed) (hr : Reach h0 h) :
    claimable h = false := by
  have hP : h.phase = .failed ∨ h.phase = .terminating ∨ h.phase = .gone :=
    Reach.invariant (fun x => x.phase = .failed ∨ x.phase = .terminating ∨ x.phase = .gone)
      (fun now a b e hs hP => by
        rcases hP with h1 | h1 | h1
        · exact step_failed_stays now a b e hs h1
        · rcases step_terminating_stays now a b e hs h1 with h2 | h2 | h2
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h2)
          · exact Or.inl h2
        · rw [step_gone_none now a e h1] at hs; cases hs)
      hr (Or.inl hf)
  rcases hP with h1 | h1 | h1 <;> exact claimable_not_of_not_ready (by rw [h1]; simp)

/-- **(i), stated on the event itself**: a host on which the conformance check FAILED is not claimable,
and neither is any host reachable from it — so no item is ever given to a machine that failed the check. -/
theorem failed_conformance_never_claimable (now : Nat) (h h1 h2 : Host)
    (hs : step now h (.booted false) = some h1) (hr : Reach h1 h2) : claimable h2 = false :=
  failed_never_claimable h1 h2 (booted_false_fails now h h1 hs).2 hr

/-! ## Non-vacuity: every theorem with a hypothesis has a witness, and both lifecycles run end to end -/

/-- A host as decision 0033 DECLARES it: a fixed machine, `ready`, holding nothing, with no TTL. This is
what "the declared set is the floor" starts from. -/
def declared (id : String) : Host := ⟨id, .fixed, .ready, 0, 0, none⟩

/-- A host as the controller REQUESTS it from a provider: elastic, `requested`, holding nothing, with a
hard lifetime of `ttl` ticks from the tick its machine exists. -/
def requestedElastic (id : String) (ttl : Nat) : Host := ⟨id, .elastic, .requested, 0, 0, some ttl⟩

/-- The elastic host of `witness_elastic_full_life`, after it claimed an item and drained: `draining`
with one item in flight, which is the hypothesis shape (b) and (e) talk about. -/
def drainingOne : Host :=
  { id := "e", kind := .elastic, phase := .draining, running := 1, born := 2, ttl := some 9 }

/-- The same host after the controller's fuse: `terminating`, still holding its two items. -/
def terminatingTwo : Host :=
  { id := "e", kind := .elastic, phase := .terminating, running := 2, born := 0, ttl := some 9 }

theorem witness_declared_claimable : claimable (declared "x") = true := rfl

theorem witness_declared_not_gone : (declared "x").phase ≠ .gone := by simp [declared]

/-- **(h)** Capacity counts the `ready` host and not the dead one. -/
theorem witness_capacity_counts : capacity [declared "x", ⟨"e", .elastic, .gone, 0, 0, none⟩] = 1 := rfl

/-- **(f)** A TTL can run out, so the hypothesis of `no_leak_of_expired` can hold. -/
theorem witness_expired_holds : expired 5 ⟨"e", .elastic, .ready, 0, 0, some 5⟩ := by
  show (0 + 5 : Nat) ≤ 5
  omega

/-- A host without a TTL never expires, which is what `expired` says for a fixed host: the absence of a
number is not a default. -/
theorem witness_declared_never_expires (now : Nat) : ¬ expired now (declared "x") :=
  not_expired_of_none now _ rfl

/-- **(g)** Both sides of the admission, on one fleet and one host: a policy of two admits the next
provision, a policy of one refuses it. The number is data, and the comparison is the policy's. -/
theorem witness_admit_both :
    admitProvision ⟨2⟩ [⟨"e", .elastic, .ready, 0, 0, some 9⟩] = true ∧
    admitProvision ⟨1⟩ [⟨"e", .elastic, .ready, 0, 0, some 9⟩] = false :=
  ⟨rfl, rfl⟩

/-- **(g)** An empty fleet is below every maximum, so the `admitProvision` of the first provision holds. -/
theorem witness_admit_empty : admitProvision ⟨1⟩ [] = true := rfl

/-- **A FIXED HOST DRAINED AND RESUMED**: it drains, it is `draining` (then no capacity and no claim),
and `resume` takes it back to exactly the declared host it was. Through all of it the three elastic ends
are rejected, so the declared floor is not scaled away. -/
theorem witness_fixed_drain_resume :
    step 7 (declared "x") .drain = some ⟨"x", .fixed, .draining, 0, 0, none⟩ ∧
    step 8 ⟨"x", .fixed, .draining, 0, 0, none⟩ .resume = some (declared "x") ∧
    capacity [⟨"x", .fixed, .draining, 0, 0, none⟩] = 0 ∧
    step 8 ⟨"x", .fixed, .draining, 0, 0, none⟩ .claim = none ∧
    step 7 (declared "x") .terminate = none ∧
    step 7 (declared "x") .forceTerminate = none ∧
    step 7 (declared "x") .gone = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The fixed host's drain is a REACHABLE transition, and so is its resume: `Reach` is not a one-way
street even for the host that has no end. -/
theorem witness_fixed_reach_drain : Reach (declared "x") ⟨"x", .fixed, .draining, 0, 0, none⟩ := by
  unfold declared
  exact reach_of_step (now := 1) (e := .drain) rfl

theorem witness_fixed_reach_resume : Reach (declared "x") (declared "x") := Reach.refl _

/-- **AN ELASTIC HOST THAT PROVISIONS, BOOTS, CLAIMS, DRAINS AND TERMINATES**: every step of the
lifecycle is accepted and the host ends in `gone`. The `ready` host after the claim holds one item,
which is a witness that (b)'s hypothesis can hold; the draining host with one item is a witness that
(d)'s "only when empty" is a real restriction (`terminate` there is rejected); and the `provisioning`
report sets `born := 2`, so the hard lifetime runs from the tick the machine existed. -/
theorem witness_elastic_full_life :
    step 1 (requestedElastic "e" 9) .provisioned = some ⟨"e", .elastic, .provisioning, 0, 0, some 9⟩ ∧
    step 2 ⟨"e", .elastic, .provisioning, 0, 0, some 9⟩ .provisioned =
      some ⟨"e", .elastic, .bootstrapping, 0, 2, some 9⟩ ∧
    step 3 ⟨"e", .elastic, .bootstrapping, 0, 2, some 9⟩ (.booted true) =
      some ⟨"e", .elastic, .ready, 0, 2, some 9⟩ ∧
    step 4 ⟨"e", .elastic, .ready, 0, 2, some 9⟩ .claim =
      some ⟨"e", .elastic, .ready, 1, 2, some 9⟩ ∧
    step 5 ⟨"e", .elastic, .ready, 1, 2, some 9⟩ .drain = some drainingOne ∧
    step 6 drainingOne .terminate = none ∧
    step 6 drainingOne .done = some ⟨"e", .elastic, .draining, 0, 2, some 9⟩ ∧
    step 7 ⟨"e", .elastic, .draining, 0, 2, some 9⟩ .terminate =
      some ⟨"e", .elastic, .terminating, 0, 2, some 9⟩ ∧
    step 8 ⟨"e", .elastic, .terminating, 0, 2, some 9⟩ .gone =
      some ⟨"e", .elastic, .gone, 0, 2, some 9⟩ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The claim in that life is reachable — the `ready` host holding an item — so (a) is about a host a
run can produce. -/
theorem witness_elastic_reach_claim :
    Reach (requestedElastic "e" 9) ⟨"e", .elastic, .ready, 1, 2, some 9⟩ := by
  unfold requestedElastic
  refine Reach.head (now := 1) (e := .provisioned) (b := ⟨"e", .elastic, .provisioning, 0, 0, some 9⟩) rfl ?_
  refine Reach.head (now := 2) (e := .provisioned) (b := ⟨"e", .elastic, .bootstrapping, 0, 2, some 9⟩) rfl ?_
  refine Reach.head (now := 3) (e := .booted true) (b := ⟨"e", .elastic, .ready, 0, 2, some 9⟩) rfl ?_
  exact reach_of_step (now := 4) (e := .claim) rfl

/-- The whole elastic life is reachable, from `requested` to `gone`. -/
theorem witness_elastic_reach_gone :
    Reach (requestedElastic "e" 9) ⟨"e", .elastic, .gone, 0, 2, some 9⟩ := by
  unfold requestedElastic
  refine Reach.head (now := 1) (e := .provisioned) (b := ⟨"e", .elastic, .provisioning, 0, 0, some 9⟩) rfl ?_
  refine Reach.head (now := 2) (e := .provisioned) (b := ⟨"e", .elastic, .bootstrapping, 0, 2, some 9⟩) rfl ?_
  refine Reach.head (now := 3) (e := .booted true) (b := ⟨"e", .elastic, .ready, 0, 2, some 9⟩) rfl ?_
  refine Reach.head (now := 4) (e := .claim) (b := ⟨"e", .elastic, .ready, 1, 2, some 9⟩) rfl ?_
  refine Reach.head (now := 5) (e := .drain) (b := drainingOne) rfl ?_
  refine Reach.head (now := 6) (e := .done) (b := ⟨"e", .elastic, .draining, 0, 2, some 9⟩) rfl ?_
  refine Reach.head (now := 7) (e := .terminate) (b := ⟨"e", .elastic, .terminating, 0, 2, some 9⟩) rfl ?_
  exact reach_of_step (now := 8) (e := .gone) rfl

/-- **(b)** The exact hypothesis: the host of `witness_elastic_reach_claim` starts `requested`, holds
nothing, and has one item in flight while `draining` — which is `Serving`, so (b) says something about a
host a run produces. -/
theorem witness_running_implies_serving :
    Serving drainingOne.phase ∧ Reach (requestedElastic "e" 9) drainingOne := by
  have hserv : Serving drainingOne.phase := by unfold Serving drainingOne; simp
  refine ⟨hserv, ?_⟩
  unfold requestedElastic
  refine Reach.head (now := 1) (e := .provisioned) (b := ⟨"e", .elastic, .provisioning, 0, 0, some 9⟩) rfl ?_
  refine Reach.head (now := 2) (e := .provisioned) (b := ⟨"e", .elastic, .bootstrapping, 0, 2, some 9⟩) rfl ?_
  refine Reach.head (now := 3) (e := .booted true) (b := ⟨"e", .elastic, .ready, 0, 2, some 9⟩) rfl ?_
  refine Reach.head (now := 4) (e := .claim) (b := ⟨"e", .elastic, .ready, 1, 2, some 9⟩) rfl ?_
  exact reach_of_step (now := 5) (e := .drain) rfl

/-- **(e)** The hypothesis of the force chain can hold: `terminatingTwo` is a `terminating` host holding
two items, and `lostOnForce` reads the two leases off it. -/
theorem witness_force_loses_item :
    lostOnForce terminatingTwo = 2 ∧ lostOnForce ⟨"e", .elastic, .gone, 0, 2, some 9⟩ = 0 :=
  ⟨rfl, rfl⟩

/-- **(f)** The non-vacuity of the whole no-leak chain: the TTL of a requested elastic host runs out at
its birth tick plus its TTL, and at that tick the fuse and the report take the host to `gone`. -/
theorem witness_expired_then_gone :
    expired 9 (requestedElastic "e" 9) ∧
    (end_of_terminating 9 terminatingTwo rfl rfl).choose.phase = .gone := by
  have hexp : expired 9 (requestedElastic "e" 9) := by simp [expired, requestedElastic]
  exact ⟨hexp, (end_of_terminating 9 terminatingTwo rfl rfl).choose_spec.2⟩

/-- **(f)** Spelled out on a host that is not even `draining`: an elastic host whose TTL ran out is
driven from `unhealthy` to `gone` in two reports, with its three items still on it. -/
theorem witness_no_leak :
    expired 12 ⟨"e", .elastic, .unhealthy, 3, 2, some 9⟩ ∧
    ∃ h1 h2, step 12 ⟨"e", .elastic, .unhealthy, 3, 2, some 9⟩ .forceTerminate = some h1 ∧
      h1.phase = .terminating ∧ step 12 h1 .gone = some h2 ∧ h2.phase = .gone := by
  have hexp : expired 12 ⟨"e", .elastic, .unhealthy, 3, 2, some 9⟩ := by simp [expired]
  exact ⟨hexp, no_leak_of_expired 12 _ rfl hexp (by simp)⟩

/-- **(h)** A drain lowers capacity by exactly one: two claimable hosts, then one of them drains. -/
theorem witness_drain_lowers_capacity :
    capacity [declared "x", declared "y"] = 2 ∧
    capacity [⟨"x", .fixed, .draining, 0, 0, none⟩, declared "y"] = 1 :=
  ⟨rfl, rfl⟩

/-- **(b)** An item in flight on a REACHABLE host: the declared host takes one claim, and the hypothesis
of (b) — `running > 0` on a host reachable from one that holds nothing — is met by a host a run
produces, not by a hypothetical one. -/
theorem witness_running_host : ∃ h, Reach (declared "x") h ∧ h.running > 0 :=
  ⟨⟨"x", .fixed, .ready, 1, 0, none⟩,
    by unfold declared; exact reach_of_step (now := 1) (e := .claim) rfl, by simp⟩

/-- **(i)** A failed conformance is reachable from a requested host, so the theorem is not vacuous. -/
theorem witness_failed_reachable :
    Reach (requestedElastic "e" 9) ⟨"e", .elastic, .failed, 0, 2, some 9⟩ := by
  unfold requestedElastic
  refine Reach.head (now := 1) (e := .provisioned) (b := ⟨"e", .elastic, .provisioning, 0, 0, some 9⟩) rfl ?_
  refine Reach.head (now := 2) (e := .provisioned) (b := ⟨"e", .elastic, .bootstrapping, 0, 2, some 9⟩) rfl ?_
  exact reach_of_step (now := 3) (e := .booted false) rfl

/-- **(i)** And that host cannot claim. -/
theorem witness_failed_not_claimable :
    claimable ⟨"e", .elastic, .failed, 0, 2, some 9⟩ = false := rfl

end LungSpec.HostLife
