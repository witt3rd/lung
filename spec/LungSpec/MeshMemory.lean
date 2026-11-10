import LungSpec.Mesh
import LungSpec.Memory

/-! # The mesh's memory: the bridge from the mesh to decision 0028 (slice 1, additive)

The mesh (`spec/LungSpec/Mesh.lean`) still encodes the old model: a `Lifetime` on an instance, named instances made deliberately, and a profile
flag `learnsToClass` that says whether a durable instance's learning also reaches its class. `Memory.lean` states the new model: every agent is an
instance attached to a `Memory.Attach` (its class scope always, the domains it works in, and an identity scope only if it bears an identity), and a
worker has no identity.

This module is the BRIDGE between the two and changes nothing on either side. Later slices flip `Mesh` itself — replace `Lifetime`, named
instances and `learnsToClass` by identity and scopes — and then delete the old definitions (expand and contract, one slice at a time). The laws
below are the statement of subsumption the flip must keep.

* `Instance.attach`: an instance's attachment, the identity being `none` for an ephemeral instance and `some i.id` for a durable one.
* `Scope.toMemory`: a mesh scope as a memory scope (a profile scope is the class scope, an inst scope is the identity scope).
* `attach_ephemeral_no_identity`, `attach_durable_identity`: an ephemeral instance has no identity scope, a durable one has its own.
* `learnsInto_subsumed`: **the old rule is a subset of the new one.** Whatever `Mesh.learnsInto` returns for an instance — even an instance whose
  durable profile does not teach its class — is among the scopes `attach` gives it. The new model reads and writes the class scope always, so the
  old rule, where only some instances teach their class, is contained in it. -/
namespace LungSpec.Mesh

/-- An instance's attachment to memory. The profile is the class; an ephemeral instance has no identity, a durable one is named for its own
memory. `domains` are the domains it works in (a refinement over the old model, which had none). -/
def Instance.attach (i : Instance) (domains : List String := []) : LungSpec.Memory.Attach :=
  let identity := match i.lifetime with | .ephemeral => none | .durable => some i.id
  ⟨i.profile, identity, domains⟩

/-- A mesh scope as a memory scope: a profile's learning is its class's, an instance's own is its identity's. -/
def Scope.toMemory : Scope → LungSpec.Memory.Scope
  | .profile p => .cls p
  | .inst i => .identity i

/-- **An ephemeral instance has no identity scope**: its attachment carries no identity, so no identity is among its scopes. -/
theorem attach_ephemeral_no_identity (i : Instance) (d : List String) (h : i.lifetime = .ephemeral) (n : String) :
    LungSpec.Memory.Scope.identity n ∉ (i.attach d).scopes :=
  LungSpec.Memory.worker_no_identity_scope (i.attach d) (by simp [Instance.attach, h]) n

/-- **A durable instance has its identity scope**: its own name is among the scopes it reads and writes. -/
theorem attach_durable_identity (i : Instance) (d : List String) (h : i.lifetime = .durable) :
    LungSpec.Memory.Scope.identity i.id ∈ (i.attach d).scopes :=
  LungSpec.Memory.identity_scope_of_some (i.attach d) i.id (by simp [Instance.attach, h])

/-- **The old rule is subsumed.** Every scope the mesh's `learnsInto` gives an instance, read as a memory scope, is one the instance is attached
to: the new model's attachment contains the old learning rule. -/
theorem learnsInto_subsumed (m : Mesh) (i : Instance) (d : List String) (s : Scope) (h : s ∈ m.learnsInto i) :
    s.toMemory ∈ (i.attach d).scopes := by
  cases hl : i.lifetime with
  | ephemeral =>
    have hi : m.learnsInto i = [.profile i.profile] := learns_ephemeral m i hl
    rw [hi] at h
    have hs : s = .profile i.profile := by simpa using h
    simp [hs, Scope.toMemory, Instance.attach, hl, LungSpec.Memory.Attach.scopes]
  | durable =>
    have hmem : s = .inst i.id ∨ s ∈ (if (m.profile? i.profile).any (fun pr => pr.learnsToClass) then [.profile i.profile] else []) := by
      simpa [Mesh.learnsInto, hl] using h
    rcases hmem with rfl | hmem
    · simp [Scope.toMemory, Instance.attach, hl, LungSpec.Memory.Attach.scopes]  -- main's learning reaches the class, and it always does here
    · by_cases hc : (m.profile? i.profile).any (fun pr => pr.learnsToClass) = true
      · rw [ite_eq_left hc, List.mem_singleton] at hmem
        rw [hmem]  -- a durable profile that teaches its class: the old extra scope is the class scope, which attach always has
        simp [Scope.toMemory, Instance.attach, hl, LungSpec.Memory.Attach.scopes]
      · rw [ite_eq_right hc] at hmem
        exact absurd hmem (List.not_mem_nil)

end LungSpec.Mesh
