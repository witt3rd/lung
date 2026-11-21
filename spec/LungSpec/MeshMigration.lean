import VbmMemory
import LungSpec.Mesh
import LungSpec.Identity
import LungSpec.MemoryPort
/-! # LungSpec.MeshMigration: the bridge from the old mesh to identities (decision 0029 step 1, the EXPAND half)

The old `Mesh` model has instances that are EPHEMERAL or DURABLE; the new `Identity` model has identities (names for memories) and nameless workers. The bridge: every DURABLE instance whose profile
exists in the mesh is an identity (its id, its profile, no banks, its orientation the profile's effective `instructions` setting); ephemeral instances and pool commissions are workers, not identities.
Pure, unwired: nothing imports it; `Mesh.lean` and `Identity.lean` are not edited. A later change flips `Mesh` to identity and scopes and contracts the old model away.

* `isIdentity`, `identityOf`, `migrate` (`Registry.make` over the identities of the instances that `isIdentity`, in order, so an id that is not a name or a repeated id is refused, typed), `scopeOfOld` (old `profile p` is `cls p`, old `inst i` is `identity i`).

Proved, each beside a non-vacuity witness over the concrete mesh `sample`: `migrate_ids`, `migrate_profile_exists`, `migrate_no_ephemeral`, `migrate_orientation`, `learns_agree`, `migrate_refuses_duplicate`.

Not proved: that the profile's `instructions` path exists; that a real mesh.json decodes to a `Mesh` (the mesh decoder's business). -/
namespace LungSpec.MeshMigration
open LungSpec

/-- A durable instance whose profile exists in the mesh is an identity. -/
def isIdentity (m : Mesh.Mesh) (i : Mesh.Instance) : Bool :=
  decide (i.lifetime = Mesh.Lifetime.durable) && (m.profile? i.profile).isSome

/-- The identity an old durable instance becomes: its id and profile, no banks, the profile's `instructions` as the orientation. -/
def identityOf (m : Mesh.Mesh) (i : Mesh.Instance) : Identity.Identity :=
  { id := i.id, profile := i.profile, banks := [], orientation := (m.settings i.profile).instructions }

/-- The identities of a mesh: those instances that `isIdentity`, in order. -/
def identitiesOf (m : Mesh.Mesh) : List Identity.Identity :=
  (m.instances.filter (isIdentity m)).map (identityOf m)

/-- The registry of a mesh: `Registry.make` over its identities. -/
def migrate (m : Mesh.Mesh) : Except Identity.Refusal Identity.Registry :=
  Identity.Registry.make (identitiesOf m)

/-- An old scope as a new one: a profile is a class, an instance is an identity. -/
def scopeOfOld : Mesh.Scope → VbmMemory.Scope
  | .profile p => .cls p
  | .inst i => .identity i

theorem isIdentity_iff (m : Mesh.Mesh) (i : Mesh.Instance) :
    isIdentity m i = true ↔ i.lifetime = Mesh.Lifetime.durable ∧ (m.profile? i.profile).isSome = true := by
  simp [isIdentity]

/-- A concrete mesh: a spawnable `coder`, a named `being`, a named `steward` with instructions, and four instances: a worker, two identities, and a durable instance whose profile is gone. -/
def sample : Mesh.Mesh :=
  { principal := "cookie"
    profiles :=
      [ { id := "coder", base := none, instancing := .spawnable, learnsToClass := true }
      , { id := "being", base := none, instancing := .named, learnsToClass := false }
      , { id := "steward", base := some "being", instancing := .named, learnsToClass := true
          settings := { instructions := some "stewards/AGENTS.md" } } ]
    instances :=
      [ ⟨"w1", "coder", .ephemeral⟩, ⟨"cookie", "being", .durable⟩, ⟨"forge", "steward", .durable⟩, ⟨"ghost", "gone", .durable⟩ ]
    pools := [⟨"coders", "coder"⟩]
    grants := [] }

example : migrate sample = .ok ⟨[⟨"cookie", "being", [], none⟩, ⟨"forge", "steward", [], some "stewards/AGENTS.md"⟩]⟩ := by rfl

/-- **The registry's ids are exactly the durable (named-profile) instances' ids, in order.** -/
theorem migrate_ids (m : Mesh.Mesh) (r : Identity.Registry) (h : migrate m = .ok r) :
    r.identities.map (·.id) = (m.instances.filter (isIdentity m)).map (·.id) := by
  rw [Identity.make_carries _ r h]
  simp [identitiesOf, identityOf, List.map_map, Function.comp_def]

example : ∃ r, migrate sample = .ok r ∧ r.identities.map (·.id) = ["cookie", "forge"] := ⟨_, by rfl, by rfl⟩

/-- **Every migrated identity's profile is a profile of the mesh.** -/
theorem migrate_profile_exists (m : Mesh.Mesh) (r : Identity.Registry) (h : migrate m = .ok r) :
    ∀ x ∈ r.identities, (m.profile? x.profile).isSome = true := by
  intro x hx
  rw [Identity.make_carries _ r h] at hx
  simp only [identitiesOf, List.mem_map, List.mem_filter] at hx
  obtain ⟨i, ⟨_, hi⟩, rfl⟩ := hx
  exact ((isIdentity_iff m i).1 hi).2

example : ∃ r, migrate sample = .ok r ∧ ∀ x ∈ r.identities, (sample.profile? x.profile).isSome = true :=
  ⟨_, by rfl, migrate_profile_exists sample _ (by rfl)⟩

/-- Instances whose ids are distinct and which share an id are equal. -/
theorem nodup_id_inj : ∀ (l : List Mesh.Instance), (l.map (·.id)).Nodup → ∀ {a b : Mesh.Instance}, a ∈ l → b ∈ l → a.id = b.id → a = b
  | [], _, _, _, ha, _, _ => by cases ha
  | x :: xs, hn, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (hab ▸ List.mem_map_of_mem hb') hn.1
    · exact absurd (hab.symm ▸ List.mem_map_of_mem ha') hn.1
    · exact nodup_id_inj xs hn.2 ha' hb' hab

/-- **An ephemeral instance is not an identity**: when the instances' ids are all distinct, an ephemeral instance's id is not in the registry. -/
theorem migrate_no_ephemeral (m : Mesh.Mesh) (r : Identity.Registry) (h : migrate m = .ok r)
    (nodup : (m.instances.map (·.id)).Nodup) (e : Mesh.Instance) (he : e ∈ m.instances) (eph : e.lifetime = Mesh.Lifetime.ephemeral) :
    e.id ∉ r.identities.map (·.id) := by
  rw [migrate_ids m r h]
  intro hin
  simp only [List.mem_map, List.mem_filter] at hin
  obtain ⟨d, ⟨hd, hdi⟩, hid⟩ := hin
  have hde : d = e := nodup_id_inj m.instances nodup hd he hid
  have := ((isIdentity_iff m d).1 hdi).1
  rw [hde, eph] at this
  cases this

example : ∃ r, migrate sample = .ok r ∧ (sample.instances.map (·.id)).Nodup ∧ "w1" ∉ r.identities.map (·.id) :=
  ⟨_, by rfl, by decide +kernel, migrate_no_ephemeral sample _ (by rfl) (by decide +kernel) ⟨"w1", "coder", .ephemeral⟩ (by simp [sample]) rfl⟩

/-- **The orientation of a migrated identity is its profile's `instructions` setting.** -/
theorem migrate_orientation (m : Mesh.Mesh) (r : Identity.Registry) (h : migrate m = .ok r) :
    ∀ x ∈ r.identities, x.orientation = (m.settings x.profile).instructions := by
  intro x hx
  rw [Identity.make_carries _ r h] at hx
  simp only [identitiesOf, List.mem_map, List.mem_filter] at hx
  obtain ⟨i, _, rfl⟩ := hx
  rfl

example : ∃ r, migrate sample = .ok r ∧ ∃ x ∈ r.identities, x.id = "forge" ∧ x.orientation = some "stewards/AGENTS.md" ∧
    x.orientation = (sample.settings x.profile).instructions :=
  ⟨_, by rfl, ⟨"forge", "steward", [], some "stewards/AGENTS.md"⟩, by decide +kernel, rfl, rfl, by rfl⟩

/-- **The flip is safe**: for a durable instance, every scope the old model let it learn into, mapped to the new scopes, is in the new attachment (its identity, its class). -/
theorem learns_agree (m : Mesh.Mesh) (i : Mesh.Instance) (hd : i.lifetime = Mesh.Lifetime.durable) :
    ∀ s ∈ m.learnsInto i, scopeOfOld s ∈ MemoryPort.attach i.profile (some i.id) none := by
  intro s hs
  simp only [Mesh.Mesh.learnsInto, hd] at hs
  split at hs
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> simp [scopeOfOld, MemoryPort.attach, VbmMemory.Attach.scopes]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    subst hs
    simp [scopeOfOld, MemoryPort.attach, VbmMemory.Attach.scopes]

/-- Witness: the steward `forge` (its profile teaches its class) learns into its identity and its class, both in the new attachment. -/
example : sample.learnsInto ⟨"forge", "steward", .durable⟩ = [.inst "forge", .profile "steward"] ∧
    (sample.learnsInto ⟨"forge", "steward", .durable⟩).map scopeOfOld = [.identity "forge", .cls "steward"] ∧
    MemoryPort.attach "steward" (some "forge") none = [.cls "steward", .identity "forge"] := ⟨by rfl, by rfl, by rfl⟩

example : ∀ s ∈ sample.learnsInto ⟨"forge", "steward", .durable⟩, scopeOfOld s ∈ MemoryPort.attach "steward" (some "forge") none :=
  learns_agree sample _ rfl

/-- **Two identities of one id are refused, typed**: when the identities' ids are names and repeat, the registry is a `duplicate` refusal. -/
theorem migrate_refuses_duplicate (m : Mesh.Mesh)
    (names : ∀ i ∈ m.instances, isIdentity m i = true → WorkItem.validProject i.id = true)
    (dup : ¬ ((m.instances.filter (isIdentity m)).map (·.id)).Nodup) :
    ∃ d, migrate m = .error (.duplicate d) := by
  apply Identity.make_refuses_duplicate
  · intro x hx
    simp only [identitiesOf, List.mem_map, List.mem_filter] at hx
    obtain ⟨i, ⟨hi, hit⟩, rfl⟩ := hx
    exact names i hi hit
  · simpa [identitiesOf, identityOf, List.map_map, Function.comp_def] using dup

/-- Witness: the sample with a second durable instance of the id `forge`. -/
def sampleDup : Mesh.Mesh := { sample with instances := sample.instances ++ [⟨"forge", "being", .durable⟩] }

example : ∃ d, migrate sampleDup = .error (.duplicate d) :=
  migrate_refuses_duplicate sampleDup (by decide +kernel) (by decide +kernel)

example : migrate sampleDup = .error (.duplicate "forge") := by rfl

end LungSpec.MeshMigration
