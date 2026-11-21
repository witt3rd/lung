import Lean.Data.Json
import LungSpec.WorkItem
import VbmMemory
/-! # LungSpec.Identity: an identity is a name for a memory (decision 0028, with the registry of 0029)

Every agent is an ephemeral instance of a profile. A worker has no identity. An identity (Cookie, Forge, a project's steward, a portfolio's chief) is a NAME FOR A MEMORY and an inbox address; many instances of one
identity may run at once (no exclusivity, no lease, no fencing). Memory has scopes: the CLASS (what any instance of a profile learns), a DOMAIN (a project, a tool, a system, a person) and an IDENTITY (only for an
identity-bearing agent). An instance reads from and writes to the scopes it is attached to: a worker, class + the domain of its item; a being, class + domain + identity. The identity registry is DATA: name -> profile,
memory banks, orientation (the path of its `AGENTS.md`). This is the EXPAND half of expand-and-contract: the older `Mesh` model stays until a later change contracts it. Pure, unwired: nothing imports it.

* `VbmMemory.Scope`, `Identity`, `Registry`, `Refusal` (typed: `missing` / `wrongType` name a field, `duplicate` and `notName` name an id, `unknown` names an identity the registry lacks).
* `Registry.make` refuses a duplicate id and an id that is not a name (`LungSpec.WorkItem.validProject`: one path component of letters, digits, `.`, `_`, `-`); `Registry.find?` looks an id up.
* `attach`: `VbmMemory.Attach.scopes` of the profile, the identity and the domain: the class, then the domain when given, then the identity when given. `attachFor`: the profile of a registered identity and its attachment (an unknown identity is a refusal).
* `decode`: the `identities` array of mesh.json (objects with `id`, `profile`, optional `banks` (array of strings) and `orientation` (string)). An ABSENT key is the EMPTY registry (every existing mesh.json lacks
  it); a present key of the wrong type (null included) is refused. Decode looks only at the `identities` member: that mesh.json is an object is the mesh decoder's business.

Proved, each beside a non-vacuity witness: `attach_has_class`, `attach_identity_iff`, `attach_domain_iff`, `attach_nodup`, `attach_worker_has_no_identity`, `attachFor_interchangeable`,
`make_refuses_duplicate`, `make_carries`, `decode_absent_is_empty`, `decode_refuses_duplicate`, `decode_carries_ids`.

Not proved: what a scope's bank holds (the memory port, a later slice); that the orientation path exists. -/
namespace LungSpec.Identity
open Lean

/-! A memory scope is `VbmMemory.Scope`: a profile's class, a domain (a project, tool, system or person), an identity. -/
open VbmMemory (Scope)

/-- One registered identity: its name, the profile its instances run, its memory banks, the path of its `AGENTS.md`. -/
structure Identity where
  id : String
  profile : String
  banks : List String := []
  orientation : Option String := none
  deriving DecidableEq, Repr

/-- The identity registry: data, in the order given. -/
structure Registry where
  identities : List Identity
  deriving DecidableEq, Repr

/-- Why a registry is refused or a lookup fails. -/
inductive Refusal where
  /-- The named field is absent. -/
  | missing (field : String)
  /-- The named field is present and of the wrong type. -/
  | wrongType (field : String)
  /-- Two identities share this id. -/
  | duplicate (id : String)
  /-- This id is not a name. -/
  | notName (id : String)
  /-- No identity of this id is registered. -/
  | unknown (id : String)
  deriving DecidableEq, Repr

/-- The first id that occurs again later in the list, if any. -/
def dupId : List String → Option String
  | [] => none
  | x :: xs => if x ∈ xs then some x else dupId xs

theorem dupId_eq_none_iff (l : List String) : dupId l = none ↔ l.Nodup := by
  induction l with
  | nil => simp [dupId]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp [dupId, h, List.nodup_cons]
    · simp [dupId, h, ih, List.nodup_cons]

/-- The registry of a list of identities: an id that is not a name is refused first, then a duplicate id. -/
def Registry.make (l : List Identity) : Except Refusal Registry :=
  match l.find? (fun i => !WorkItem.validProject i.id) with
  | some i => .error (.notName i.id)
  | none =>
    match dupId (l.map (·.id)) with
    | some d => .error (.duplicate d)
    | none => .ok ⟨l⟩

/-- The identity of this id, if registered. -/
def Registry.find? (r : Registry) (id : String) : Option Identity := r.identities.find? (fun i => i.id == id)

/-- The scopes an instance is attached to, as `VbmMemory.Attach.scopes` has them: the class, then the domain when given, then the identity when given. -/
def attach (profile : String) (identity : Option String) (domain : Option String) : List Scope :=
  (VbmMemory.Attach.mk profile identity domain.toList).scopes

/-- The profile of a registered identity and the scopes its instance is attached to (its profile's class, the domain, its own identity). -/
def attachFor (r : Registry) (identityId : String) (domain : Option String) : Except Refusal (String × List Scope) :=
  match r.find? identityId with
  | none => .error (.unknown identityId)
  | some i => .ok (i.profile, attach i.profile (some i.id) domain)

/-- `attachFor` as an instance asks for it: the instance id is passed and IGNORED (the function does not mention it), which is how "instances of one identity are interchangeable" is stated. -/
def attachForInstance (r : Registry) (_instance : String) (identityId : String) (domain : Option String) : Except Refusal (String × List Scope) :=
  attachFor r identityId domain

/-- Every attachment holds the class of the profile. -/
theorem attach_has_class (p : String) (i d : Option String) : Scope.cls p ∈ attach p i d := by
  cases i <;> cases d <;> simp [attach, VbmMemory.Attach.scopes]

example : Scope.cls "coder" ∈ attach "coder" none (some "lung") := attach_has_class _ _ _

/-- An identity scope `n` is present iff the identity given is `n`. -/
theorem attach_identity_iff (p : String) (i d : Option String) (n : String) :
    Scope.identity n ∈ attach p i d ↔ i = some n := by
  cases i <;> cases d <;> simp [attach, VbmMemory.Attach.scopes, eq_comm]

example : Scope.identity "cookie" ∈ attach "being" (some "cookie") none := (attach_identity_iff _ _ _ _).2 rfl

/-- A domain scope `n` is present iff the domain given is `n`. -/
theorem attach_domain_iff (p : String) (i d : Option String) (n : String) :
    Scope.domain n ∈ attach p i d ↔ d = some n := by
  cases i <;> cases d <;> simp [attach, VbmMemory.Attach.scopes, eq_comm]

example : Scope.domain "lung" ∈ attach "coder" none (some "lung") := (attach_domain_iff _ _ _ _).2 rfl

/-- No scope is attached twice. -/
theorem attach_nodup (p : String) (i d : Option String) : (attach p i d).Nodup := by
  cases i <;> cases d <;> simp [attach, VbmMemory.Attach.scopes]

example : (attach "being" (some "cookie") (some "lung")).Nodup := attach_nodup _ _ _

/-- A worker (no identity given) has no identity scope (`VbmMemory.worker_no_identity_scope`, restated here so that this linked module need not import the library's proofs). -/
theorem attach_worker_has_no_identity (p : String) (d : Option String) (n : String) : Scope.identity n ∉ attach p none d := by
  intro h
  have := (attach_identity_iff p none d n).1 h
  simp at this

example : attach "coder" none (some "lung") = [Scope.cls "coder", Scope.domain "lung"] := rfl

/-- Two calls differing only in the instance that asks give the same answer. -/
theorem attachFor_interchangeable (r : Registry) (a b : String) (id : String) (d : Option String) :
    attachForInstance r a id d = attachForInstance r b id d := rfl

/-- Witness: the answer is not an error, and carries the identity, the class and the domain. -/
example : attachForInstance ⟨[⟨"forge", "coder", [], none⟩]⟩ "i1" "forge" (some "lung") =
    .ok ("coder", [Scope.cls "coder", Scope.domain "lung", Scope.identity "forge"]) := rfl

example : attachForInstance ⟨[]⟩ "i1" "forge" none = .error (.unknown "forge") := rfl

/-- Two identities of one id (each a name) are refused as a duplicate. -/
theorem make_refuses_duplicate (l : List Identity) (names : ∀ i ∈ l, WorkItem.validProject i.id = true)
    (dup : ¬ (l.map (·.id)).Nodup) : ∃ d, Registry.make l = .error (.duplicate d) := by
  have hf : l.find? (fun i => !WorkItem.validProject i.id) = none := by
    rw [List.find?_eq_none]
    intro x hx
    simp [names x hx]
  have hd : dupId (l.map (·.id)) ≠ none := fun h => dup ((dupId_eq_none_iff _).1 h)
  obtain ⟨d, hd'⟩ := Option.ne_none_iff_exists'.1 hd
  exact ⟨d, by simp [Registry.make, hf, hd']⟩

example : ∃ d, Registry.make [⟨"a", "p", [], none⟩, ⟨"a", "q", [], none⟩] = .error (.duplicate d) :=
  make_refuses_duplicate _ (by decide +kernel) (by decide +kernel)

example : Registry.make [⟨"a", "p", [], none⟩, ⟨"a", "q", [], none⟩] = .error (.duplicate "a") := by rfl

/-- An accepted registry holds the given identities, in order. -/
theorem make_carries (l : List Identity) (r : Registry) (h : Registry.make l = .ok r) : r.identities = l := by
  unfold Registry.make at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

example : Registry.make [⟨"a", "p", ["b1"], some "AGENTS.md"⟩, ⟨"b", "q", [], none⟩] =
    .ok ⟨[⟨"a", "p", ["b1"], some "AGENTS.md"⟩, ⟨"b", "q", [], none⟩]⟩ := by rfl

example : Registry.make [⟨"a/b", "p", [], none⟩] = .error (.notName "a/b") := by rfl

/-- A string member. -/
def strField (k : String) : Json → Except Refusal String
  | Json.str s => .ok s
  | _ => .error (.wrongType k)

/-- A required member: absent is `missing`. -/
def required (o : Json) (k : String) : Except Refusal Json :=
  match o.getObjVal? k with
  | .ok v => .ok v
  | .error _ => .error (.missing k)

/-- The banks: every element a string. -/
def banksOf : List Json → Except Refusal (List String)
  | [] => .ok []
  | Json.str s :: js => do
    let rest ← banksOf js
    pure (s :: rest)
  | _ => .error (.wrongType "banks")

/-- One identity from its object. -/
def entry (o : Json) : Except Refusal Identity :=
  match o with
  | Json.obj _ => do
    let id ← (required o "id") >>= strField "id"
    let profile ← (required o "profile") >>= strField "profile"
    let banks ← match o.getObjVal? "banks" with
      | .error _ => pure []
      | .ok (Json.arr a) => banksOf a.toList
      | .ok _ => throw (.wrongType "banks")
    let orientation ← match o.getObjVal? "orientation" with
      | .error _ => pure none
      | .ok (Json.str s) => pure (some s)
      | .ok _ => throw (.wrongType "orientation")
    pure { id, profile, banks, orientation }
  | _ => .error (.wrongType "identities")

/-- Every element of the array, in order. -/
def entries : List Json → Except Refusal (List Identity)
  | [] => .ok []
  | j :: js => do
    let i ← entry j
    let rest ← entries js
    pure (i :: rest)

/-- The registry of a mesh.json: absent `identities` is empty; an array is read entry by entry and made; any other type is refused. -/
def decode (j : Json) : Except Refusal Registry :=
  match j.getObjVal? "identities" with
  | .error _ => .ok ⟨[]⟩
  | .ok (Json.arr a) => do
    let l ← entries a.toList
    Registry.make l
  | .ok _ => .error (.wrongType "identities")

/-- A mesh.json without an `identities` member decodes to the empty registry. -/
theorem decode_absent_is_empty (j : Json) (absent : ∃ e, j.getObjVal? "identities" = .error e) : decode j = .ok ⟨[]⟩ := by
  unfold decode
  obtain ⟨e, he⟩ := absent
  rw [he]

example : decode (Json.mkObj [("members", Json.arr #[])]) = .ok ⟨[]⟩ :=
  decode_absent_is_empty _ ⟨_, rfl⟩

example : decode (Json.mkObj [("identities", Json.null)]) = .error (.wrongType "identities") := rfl

/-- Entries that read to identities with a repeated id (each a name) are refused as a duplicate. -/
theorem decode_refuses_duplicate (j : Json) (a : Array Json) (l : List Identity)
    (hj : j.getObjVal? "identities" = .ok (Json.arr a)) (hl : entries a.toList = .ok l)
    (names : ∀ i ∈ l, WorkItem.validProject i.id = true) (dup : ¬ (l.map (·.id)).Nodup) :
    ∃ d, decode j = .error (.duplicate d) := by
  obtain ⟨d, hd⟩ := make_refuses_duplicate l names dup
  exact ⟨d, by simp [decode, hj, hl, hd, bind, Except.bind]⟩

/-- Witness: two objects of one id. -/
def dupJson : Json :=
  Json.mkObj [("identities", Json.arr #[Json.mkObj [("id", "a"), ("profile", "p")], Json.mkObj [("id", "a"), ("profile", "q")]])]

example : ∃ d, decode dupJson = .error (.duplicate d) :=
  decode_refuses_duplicate dupJson #[Json.mkObj [("id", "a"), ("profile", "p")], Json.mkObj [("id", "a"), ("profile", "q")]]
    [⟨"a", "p", [], none⟩, ⟨"a", "q", [], none⟩] (by rfl) (by rfl) (by decide +kernel) (by decide +kernel)

/-- A decoded registry holds the ids of the entries read, in order. -/
theorem decode_carries_ids (j : Json) (a : Array Json) (l : List Identity) (r : Registry)
    (hj : j.getObjVal? "identities" = .ok (Json.arr a)) (hl : entries a.toList = .ok l) (h : decode j = .ok r) :
    r.identities.map (·.id) = l.map (·.id) := by
  have hm : Registry.make l = .ok r := by simpa [decode, hj, hl, bind, Except.bind] using h
  rw [make_carries l r hm]

/-- Witness: a registry of two, with banks and an orientation. -/
def okJson : Json :=
  Json.mkObj [("identities", Json.arr #[Json.mkObj [("id", "forge"), ("profile", "coder"), ("banks", Json.arr #["forge-v2"]), ("orientation", "AGENTS.md")],
    Json.mkObj [("id", "augur"), ("profile", "being")]])]

example : decode okJson = .ok ⟨[⟨"forge", "coder", ["forge-v2"], some "AGENTS.md"⟩, ⟨"augur", "being", [], none⟩]⟩ := by rfl

example : ∃ r, decode okJson = .ok r :=
  ⟨_, by rfl⟩

example : ∃ (a : Array Json) (l : List Identity) (r : Registry), okJson.getObjVal? "identities" = .ok (Json.arr a) ∧ entries a.toList = .ok l ∧ decode okJson = .ok r :=
  ⟨_, _, _, by rfl, by rfl, by rfl⟩

end LungSpec.Identity
