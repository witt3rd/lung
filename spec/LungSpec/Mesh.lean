module

/-! # The actor mesh: the generic core every agent shares

Every agent is an INSTANCE of a PROFILE. A profile is a class (instructions, model, tools, permissions, class memory: configuration, not code) and may
overlay a base profile. An instance is EPHEMERAL (made for one commission, ends with its outcome; what it learns goes to its class) or DURABLE
(long-lived, its own identity and memory; its learning reaches the class only if the profile says so). A profile is SPAWNABLE (a pool makes a fresh
ephemeral instance of it per commission: a coder) or NAMED (instances are made deliberately, by an actor holding the authority to create: a project's
steward, a being). Any instance may message any instance; a commission to a POOL starts a fresh ephemeral instance of the pool's profile; no profile
is messaged directly. Authority is grants of named actions (the names are configuration); the principal is an instance and holds every action. -/
@[expose] public section

namespace LungSpec.Mesh

inductive Instancing where | spawnable | named deriving DecidableEq, Repr
inductive Lifetime where | ephemeral | durable deriving DecidableEq, Repr

/-- What a run of a profile gets: every field optional, so a profile can overlay a base and say only what differs. `tools`: the capability
sets the runtime builds for the run (configuration names them; the runtime implements them); `instructions`: the profile's instructions (a
path); `readOnly`, `protect`, `network`: what its runs may touch. -/
structure Settings where
  tools        : Option (List String) := none
  instructions : Option String := none
  model        : Option String := none
  budget       : Option Nat := none
  callsPerHour : Option Nat := none
  commissions  : Option Nat := none
  gateRounds   : Option Nat := none
  readOnly     : Option (List String) := none
  protect      : Option (List String) := none
  network      : Option Bool := none
  deriving DecidableEq, Repr

/-- An overlay over a base: field by field, the overlay's value where it has one, else the base's. -/
def Settings.over (o b : Settings) : Settings :=
  { tools := o.tools.or b.tools, instructions := o.instructions.or b.instructions, model := o.model.or b.model, budget := o.budget.or b.budget,
    callsPerHour := o.callsPerHour.or b.callsPerHour, commissions := o.commissions.or b.commissions, gateRounds := o.gateRounds.or b.gateRounds,
    readOnly := o.readOnly.or b.readOnly, protect := o.protect.or b.protect, network := o.network.or b.network }

/-- A class of agents: configuration. `base`: the profile it overlays. -/
structure Profile where
  id : String
  base : Option String
  instancing : Instancing
  learnsToClass : Bool
  settings : Settings := {}
  deriving DecidableEq, Repr

/-- An agent. -/
structure Instance where
  id : String
  profile : String
  lifetime : Lifetime
  deriving DecidableEq, Repr

/-- An addressable queue bound to one profile: a commission to it starts a fresh ephemeral instance of that profile. -/
structure Pool where
  id : String
  profile : String
  deriving DecidableEq, Repr

inductive Address where | inst (id : String) | pool (id : String) deriving DecidableEq, Repr
inductive Kind where | ask | commission | steer | cancel | report deriving DecidableEq, Repr

structure Message where
  src : String
  dst : Address
  kind : Kind
  body : String
  deriving DecidableEq, Repr

structure Mesh where
  principal : String
  profiles  : List Profile
  instances : List Instance
  pools     : List Pool
  grants    : List (String × String)

def Mesh.profile? (m : Mesh) (p : String) : Option Profile := m.profiles.find? (·.id == p)
def Mesh.instance? (m : Mesh) (i : String) : Option Instance := m.instances.find? (·.id == i)
def Mesh.pool? (m : Mesh) (p : String) : Option Pool := m.pools.find? (·.id == p)

/-- Authority: the principal holds every action; any other instance holds what it was granted. -/
def Mesh.may (m : Mesh) (who action : String) : Bool := who == m.principal || m.grants.contains (who, action)

/-- Delivery. To an instance: its inbox, nothing is created. To a pool: a FRESH ephemeral instance of the pool's profile, which must be spawnable
(`fresh`: the id the runtime mints). `none`: no such sender or recipient, a named profile behind the pool, or the id is taken. -/
def Mesh.deliver (m : Mesh) (msg : Message) (fresh : String) : Option (Mesh × String) :=
  if m.instance? msg.src = none then none else
  match msg.dst with
  | .inst i => if m.instance? i = none then none else some (m, i)
  | .pool p =>
    match m.pool? p with
    | none => none
    | some pl =>
      match m.profile? pl.profile with
      | none => none
      | some pr =>
        if pr.instancing = .spawnable ∧ m.instance? fresh = none then
          some ({ m with instances := ⟨fresh, pl.profile, .ephemeral⟩ :: m.instances }, fresh)
        else none

/-- Creating a named, durable instance (a steward for a project, a being) is a deliberate act: the creator holds `create`, the profile is named,
the id is new. -/
def Mesh.create (m : Mesh) (creator id profile : String) : Option Mesh :=
  match m.profile? profile with
  | none => none
  | some pr =>
    if m.may creator "create" = true ∧ pr.instancing = .named ∧ m.instance? id = none then
      some { m with instances := ⟨id, profile, .durable⟩ :: m.instances }
    else none

inductive Scope where | profile (id : String) | inst (id : String) deriving DecidableEq, Repr

/-- Where an instance's learning goes: an ephemeral one teaches its class; a durable one keeps its own, and teaches its class only if the profile
says so. -/
def Mesh.learnsInto (m : Mesh) (i : Instance) : List Scope :=
  match i.lifetime with
  | .ephemeral => [.profile i.profile]
  | .durable => .inst i.id :: (if (m.profile? i.profile).any (·.learnsToClass) then [.profile i.profile] else [])

/-- A profile's overlay chain, most specific first, at most `fuel` long: resolution always ends, even over a cyclic configuration. -/
def Mesh.chain (m : Mesh) (p : String) : Nat → List Profile
  | 0 => []
  | n + 1 => match m.profile? p with
    | none => []
    | some pr => pr :: (match pr.base with | none => [] | some b => m.chain b n)

/-- **A profile's effective settings**: its overlay chain merged, the most specific profile winning field by field. -/
def Mesh.settings (m : Mesh) (p : String) : Settings :=
  (m.chain p (m.profiles.length + 1)).foldr (fun pr acc => pr.settings.over acc) {}

/-- Who a run is: a durable (or already made) instance by id, or a commission to a pool, with the fresh id the runtime minted. -/
inductive Who where | inst (id : String) | pool (pool fresh : String) deriving DecidableEq, Repr

/-- What a run boots as: the instance, its effective settings, and its own state directory (by id: no project numbers, no role directories). -/
structure Boot where
  inst : Instance
  settings : Settings
  stateDir : String
  deriving DecidableEq, Repr

/-- An instance's state directory, under lung's home (`LUNG_HOME`, default `~/.lung`): a pool run's home is its scratch, so its state goes with it. -/
def stateDirOf (home id : String) : String := home ++ "/instances/" ++ id

/-- **Booting a run**: an instance the mesh has, or a fresh ephemeral instance of a pool's spawnable profile; anything else is refused, in words. -/
def Mesh.boot (m : Mesh) (home : String) : Who → Except String Boot
  | .inst i =>
    match m.instance? i with
    | none => .error s!"no instance {i} in the mesh"
    | some x => .ok { inst := x, settings := m.settings x.profile, stateDir := stateDirOf home i }
  | .pool p f =>
    match m.pool? p with
    | none => .error s!"no pool {p} in the mesh"
    | some pl =>
      match m.profile? pl.profile with
      | none => .error s!"pool {p} names no profile in the mesh"
      | some pr =>
        if pr.instancing = .spawnable ∧ m.instance? f = none then
          .ok { inst := ⟨f, pl.profile, .ephemeral⟩, settings := m.settings pl.profile, stateDir := stateDirOf home f }
        else .error s!"pool {p} cannot start {f}: its profile is not spawnable, or the id is taken"

/-! ## The laws -/

/-- The principal holds every action. -/
theorem principal_may (m : Mesh) (a : String) : m.may m.principal a = true := by simp [Mesh.may]

/-- **Any to any**: there is no topology rule; any instance's message reaches any instance, and creates nothing. -/
theorem deliver_any_to_any (m : Mesh) (src i f b : String) (k : Kind) (hs : m.instance? src ≠ none) (hi : m.instance? i ≠ none) :
    m.deliver ⟨src, .inst i, k, b⟩ f = some (m, i) := by
  simp [Mesh.deliver, hs, hi]

/-- A message to an instance creates nothing and reaches exactly it. -/
theorem deliver_inst {m m' : Mesh} {msg : Message} {f r i : String} (hd : msg.dst = .inst i) (h : m.deliver msg f = some (m', r)) :
    m' = m ∧ r = i := by
  unfold Mesh.deliver at h
  rw [hd] at h
  by_cases hs : m.instance? msg.src = none <;> by_cases hi : m.instance? i = none <;> simp_all

/-- **A commission to a pool starts a fresh ephemeral instance of a spawnable profile**, and nothing else changes. -/
theorem deliver_pool {m m' : Mesh} {msg : Message} {f r p : String} (hd : msg.dst = .pool p) (h : m.deliver msg f = some (m', r)) :
    r = f ∧ m.instance? f = none ∧ ∃ pl pr, m.pool? p = some pl ∧ m.profile? pl.profile = some pr ∧ pr.instancing = .spawnable ∧
      m' = { m with instances := ⟨f, pl.profile, .ephemeral⟩ :: m.instances } := by
  unfold Mesh.deliver at h
  rw [hd] at h
  by_cases hs : m.instance? msg.src = none
  · simp [hs] at h
  · simp only [hs, ite_false] at h
    cases hp : m.pool? p with
    | none => simp [hp] at h
    | some pl =>
      cases hr : m.profile? pl.profile with
      | none => simp [hp, hr] at h
      | some pr =>
        simp only [hp, hr] at h
        by_cases hc : pr.instancing = .spawnable ∧ m.instance? f = none
        · simp only [hc, and_self, ite_true, Option.some.injEq, Prod.mk.injEq] at h
          exact ⟨h.2.symm, hc.2, pl, pr, rfl, hr, hc.1, h.1.symm⟩
        · simp [hc] at h

/-- **A named profile is never spawned by a message**: a pool bound to it delivers nothing. -/
theorem named_never_spawned {m : Mesh} {msg : Message} {f p : String} {pl : Pool} {pr : Profile} (hd : msg.dst = .pool p)
    (hp : m.pool? p = some pl) (hr : m.profile? pl.profile = some pr) (hn : pr.instancing = .named) : m.deliver msg f = none := by
  unfold Mesh.deliver
  rw [hd]
  by_cases hs : m.instance? msg.src = none <;> simp [hs, hp, hr, hn]

/-- **Creating a named instance needs the `create` authority**, a named profile and a new id; it adds exactly one durable instance. -/
theorem create_sound {m m' : Mesh} {c i p : String} (h : m.create c i p = some m') :
    m.may c "create" = true ∧ m.instance? i = none ∧ ∃ pr, m.profile? p = some pr ∧ pr.instancing = .named ∧
      m' = { m with instances := ⟨i, p, .durable⟩ :: m.instances } := by
  unfold Mesh.create at h
  cases hr : m.profile? p with
  | none => simp [hr] at h
  | some pr =>
    simp only [hr] at h
    by_cases hc : m.may c "create" = true ∧ pr.instancing = .named ∧ m.instance? i = none
    · simp only [hc, and_self, ite_true, Option.some.injEq] at h
      exact ⟨hc.1, hc.2.2, pr, rfl, hc.2.1, h.symm⟩
    · simp [hc] at h

/-- An ephemeral instance's learning goes to its class only. -/
theorem learns_ephemeral (m : Mesh) (i : Instance) (h : i.lifetime = .ephemeral) : m.learnsInto i = [.profile i.profile] := by
  simp [Mesh.learnsInto, h]

/-- A durable instance always keeps its own learning. -/
theorem learns_durable_own (m : Mesh) (i : Instance) (h : i.lifetime = .durable) : Scope.inst i.id ∈ m.learnsInto i := by
  simp [Mesh.learnsInto, h]

/-- Overlay resolution always ends: the chain is never longer than its fuel. -/
theorem chain_bounded (m : Mesh) (p : String) (n : Nat) : (m.chain p n).length ≤ n := by
  induction n generalizing p with
  | zero => simp [Mesh.chain]
  | succ n ih =>
    simp only [Mesh.chain]
    cases m.profile? p with
    | none => simp
    | some pr =>
      cases hb : pr.base with
      | none => simp [hb]
      | some b => simp only [hb, List.length_cons]; exact Nat.succ_le_succ (ih b)

/-- An empty overlay changes nothing; the merge is associative (overlays of overlays). -/
theorem over_empty (b : Settings) : Settings.over {} b = b := by
  cases b; simp [Settings.over]

theorem over_assoc (a b c : Settings) : (a.over b).over c = a.over (b.over c) := by
  cases a; cases b; cases c; simp [Settings.over, Option.or_assoc]

/-- **A profile's own setting wins over its base**: whatever the chain below says, a field the profile sets is the field its runs get. -/
theorem settings_own {m : Mesh} {p : String} {pr : Profile} {t : List String} (hp : m.profile? p = some pr) (ht : pr.settings.tools = some t) :
    (m.settings p).tools = some t := by
  simp [Mesh.settings, Mesh.chain, hp, Settings.over, ht]

/-- **A named instance boots only if the mesh has it**, with its own profile's settings and its own state directory. -/
theorem boot_inst {m : Mesh} {home i : String} {b : Boot} (h : m.boot home (.inst i) = .ok b) :
    m.instance? i = some b.inst ∧ b.settings = m.settings b.inst.profile ∧ b.stateDir = stateDirOf home i := by
  unfold Mesh.boot at h
  cases hx : m.instance? i with
  | none => simp [hx] at h
  | some x => simp only [hx, Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl⟩

/-- **A pool boots only a fresh ephemeral instance of a spawnable profile**: never a being, never an instance that exists. -/
theorem boot_pool {m : Mesh} {home p f : String} {b : Boot} (h : m.boot home (.pool p f) = .ok b) :
    b.inst.id = f ∧ b.inst.lifetime = .ephemeral ∧ m.instance? f = none ∧
      ∃ pl pr, m.pool? p = some pl ∧ m.profile? pl.profile = some pr ∧ pr.instancing = .spawnable ∧ b.inst.profile = pl.profile := by
  unfold Mesh.boot at h
  cases hp : m.pool? p with
  | none => simp [hp] at h
  | some pl =>
    cases hr : m.profile? pl.profile with
    | none => simp [hp, hr] at h
    | some pr =>
      simp only [hp, hr] at h
      by_cases hc : pr.instancing = .spawnable ∧ m.instance? f = none
      · simp only [hc, and_self, ite_true, Except.ok.injEq] at h
        subst h
        exact ⟨rfl, rfl, hc.2, pl, pr, rfl, hr, hc.1, rfl⟩
      · simp [hc] at h

/-! ## Non-vacuity witnesses -/

private def sampleBase : Profile :=
  { id := "base", base := none, instancing := .spawnable, learnsToClass := false,
    settings := { model := some "m-base", budget := some 100 } }

private def sampleCoder : Profile :=
  { id := "coder", base := some "base", instancing := .spawnable, learnsToClass := true,
    settings := { tools := some ["read", "edit"] } }

private def sampleSteward : Profile :=
  { id := "steward", base := none, instancing := .named, learnsToClass := false,
    settings := { tools := some ["plan"] } }

private def sampleMesh : Mesh :=
  { principal := "root"
    profiles := [sampleCoder, sampleBase, sampleSteward]
    instances := [⟨"root", "steward", .durable⟩, ⟨"w1", "coder", .ephemeral⟩]
    pools := [⟨"coders", "coder"⟩, ⟨"stewards", "steward"⟩]
    grants := [("w1", "read")] }

/-- Non-vacuity: `deliver_any_to_any` and `deliver_inst` hypotheses hold on `sampleMesh`. -/
example : sampleMesh.instance? "root" ≠ none ∧ sampleMesh.instance? "w1" ≠ none ∧
    sampleMesh.deliver ⟨"root", .inst "w1", .ask, "hi"⟩ "w2" = some (sampleMesh, "w1") := by
  simp [sampleMesh, Mesh.instance?, Mesh.deliver]

/-- Non-vacuity: `deliver_pool` hypotheses hold for a spawnable pool and fresh id. -/
example : (sampleMesh.deliver ⟨"root", .pool "coders", .commission, "go"⟩ "w2").isSome = true := by
  decide

/-- Non-vacuity: `named_never_spawned` hypotheses hold for a pool bound to a named profile. -/
example : sampleMesh.pool? "stewards" = some ⟨"stewards", "steward"⟩ ∧
    sampleMesh.profile? "steward" = some sampleSteward ∧
    sampleSteward.instancing = .named ∧
    sampleMesh.deliver ⟨"root", .pool "stewards", .commission, "go"⟩ "s2" = none := by
  decide

/-- Non-vacuity: `create_sound` hypotheses hold when the principal creates a named instance. -/
example : (sampleMesh.create "root" "s2" "steward").isSome = true := by
  decide

/-- Non-vacuity: `learns_ephemeral` and `learns_durable_own` hypotheses hold. -/
example : sampleMesh.learnsInto ⟨"w1", "coder", .ephemeral⟩ = [.profile "coder"] ∧
    Scope.inst "root" ∈ sampleMesh.learnsInto ⟨"root", "steward", .durable⟩ := by
  decide

/-- Non-vacuity: `settings_own` hypotheses hold and overlay merges base fields. -/
example : sampleMesh.profile? "coder" = some sampleCoder ∧
    sampleCoder.settings.tools = some ["read", "edit"] ∧
    (sampleMesh.settings "coder").tools = some ["read", "edit"] ∧
    (sampleMesh.settings "coder").model = some "m-base" := by
  decide

/-- Non-vacuity: `boot_inst` and `boot_pool` hypotheses hold on `sampleMesh`. -/
example : (sampleMesh.boot "/home" (.inst "root")).isOk = true ∧
    (sampleMesh.boot "/home" (.pool "coders" "w2")).isOk = true := by
  decide

end LungSpec.Mesh

end