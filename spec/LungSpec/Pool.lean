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

end LungSpec.Pool
