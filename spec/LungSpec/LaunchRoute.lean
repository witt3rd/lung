import LeanJson.Compat
import LungSpec.JsonBridge
import LungSpec.Addressing
import LungSpec.Identity
import LungSpec.WorkItem
import LungSpec.WorkRun
/-! # LungSpec.LaunchRoute: the route at launch (mesh wiring step 2, docs/studies/mesh-wiring/README.md; decisions 0028, 0029)

STATUS: wired behind the host-profile key `identities` (`switchOn`, absent = off) in `Lung.WorkMain` (`lung-work run`); with it off the launch is what it was (`decide_off`, `members_today`).

Where a claimed item becomes a worker launch, the item's address (`LungSpec.Addressing.decode`) and the identity registry (`LungSpec.Identity.decode` of the `identities` member of the mesh file; the owner's answer to question 1) feed
`LungSpec.Addressing.route`. The answer is a `Verdict`:
* `today`: the launch is today's, byte for byte (flag off, or an item with no `to` and no `profile`, which is every item in the queue today);
* `launch t`: the `Target` (`profile`, `identity`): `members` are the two members the agent's launch gains, `LUNG_IDENTITY=<id>` (an identity item only) and `LUNG_AGENT_PROFILE=<profile>`;
* `refused r`: no worker starts: an address that does not decode, an identity the registry lacks (`unknownIdentity`), or a registry that does not decode. The typed refusal is told on stderr; the claim is not finished, so its lease lapses and another host takes the item (a host with a stale registry fails closed).
The registry is read ONLY for an item with a `to`: a nameless item never depends on it. `decode` and `route` are parameters of `decideWith` only so that the suite can swap in a wrong one and see it caught; `decide` is the one that matters.

Proved, each beside a non-vacuity witness: `switchOn_absent` (no `identities` key: off), `decide_off` and `members_today` (flag off: the verdict is `today` whatever the item and the registry, and it adds no member), `decide_today_item` (an item as `WorkItem.encode` writes it, which is every item
in the queue today, is `today` with the flag on), `decide_nameless_ignores_registry` (an item with no `to` gets the same verdict from any registry), `decide_identity` (a `to` the registry holds launches the registry's profile, attached as that identity),
`decide_unknown_refused` (a `to` the registry lacks is refused, naming it), `decide_registry_refused` (a registry that does not decode refuses an item with a `to`), `decide_worker_profile` (a nameless item with a `profile` launches that profile, unattached),
`stopLine_iff` (only a refusal stops the launch), `withMembers_today` (today's verdict leaves the agent's members as they were), `members_identity` and `members_worker` (the members of a launch: the identity member exactly when there is an identity, and the profile always), `route_default_unused` (the default profile `route` is given is never read for an item with a `to` or a `profile`, so none of ours is invented).

Not proved: that the agent does anything with `LUNG_IDENTITY` and `LUNG_AGENT_PROFILE` (step 3 attaches the scopes; nothing reads them yet), and that the lease of an unstarted item lapses (the queue's contract). -/
namespace LungSpec.LaunchRoute
open LeanJson.Compat

/-- **The host-profile switch `identities`**: absent, `null` or any value but `1` is off (a value that is neither `0` nor `1` is refused earlier, by the claim's own reading of the same profile: `DispatchTickPlan.readSwitch`). -/
def switchOn (prof : Json) : Bool :=
  match prof.getObjVal? "identities" with
  | .ok Json.null => false
  | .ok v => v.getNat?.toOption == some 1
  | .error _ => false

/-- **An absent key is off.** -/
theorem switchOn_absent (prof : Json) (h : prof.getObjVal? "identities" = .error "property not found: identities") : switchOn prof = false := by
  simp [switchOn, h]

example : switchOn (Json.mkObj []) = false := switchOn_absent _ rfl

example : switchOn (Json.mkObj [("identities", 1)]) = true := by decide

example : switchOn (Json.mkObj [("identities", 0)]) = false := by decide

/-- Why no worker starts. -/
inductive Refusal where
  /-- The item's address does not decode, or names an identity the registry lacks. -/
  | address (r : Addressing.Refusal)
  /-- The registry does not decode. -/
  | registry (r : Identity.Refusal)
  deriving DecidableEq, Repr

/-- The route of an item at launch. -/
inductive Verdict where
  /-- The launch as it was. -/
  | today
  /-- The profile to start and the identity to attach. -/
  | launch (t : Addressing.Target)
  /-- No worker starts. -/
  | refused (r : Refusal)
  deriving DecidableEq, Repr

/-- The registry as the `route`'s lookup: an identity's profile. -/
def lookupOf (reg : Identity.Registry) : String → Option String := fun id => (reg.find? id).map (·.profile)

/-- The shape of `Addressing.route`, so that the suite can swap in a wrong one. -/
abbrev Router := (String → Option String) → String → Addressing.Addressing → Except Addressing.Refusal Addressing.Target

/-- The shape of `Addressing.decode`, so that the suite can swap in a wrong one. -/
abbrev Decoder := Json → Except Addressing.Refusal Addressing.Addressing

/-- A route's answer as a verdict. -/
def ofRoute : Except Addressing.Refusal Addressing.Target → Verdict
  | .ok t => .launch t
  | .error r => .refused (.address r)

/-- **The route at launch** with the router open (the suite's mutants use another). With the flag off: `today`. With it on: the address is decoded (a refusal is the verdict); no `to` and no `profile` is `today`; a `profile` alone is routed against no registry;
a `to` is routed against the registry of the mesh file (`registry`, the whole mesh JSON), which is decoded only now. -/
def decideWith (dec : Decoder) (rt : Router) (on : Bool) (registry item : Json) : Verdict :=
  if on then
    match dec item with
    | .error r => .refused (.address r)
    | .ok a =>
      match a.to, a.profile with
      | none, none => .today
      | none, some _ => ofRoute (rt (fun _ => none) "" a)
      | some _, _ =>
        match Identity.decode (JsonBridge.toLean registry) with
        | .error r => .refused (.registry r)
        | .ok reg => ofRoute (rt (lookupOf reg) "" a)
  else .today

/-- **The route at launch.** -/
def decide (on : Bool) (registry item : Json) : Verdict := decideWith (fun j => Addressing.decode (JsonBridge.toLean j)) Addressing.route on registry item

/-- The environment member that carries the identity to the agent. -/
def identityKey : String := "LUNG_IDENTITY"

/-- The environment member that carries the profile to start. -/
def profileKey : String := "LUNG_AGENT_PROFILE"

/-- **The members the agent's launch gains**: the identity (when attached), then the profile; nothing for today's launch or a refusal. -/
def members : Verdict → List (String × String)
  | .launch t => (match t.identity with | some i => [(identityKey, i)] | none => []) ++ [(profileKey, t.profile)]
  | _ => []

/-- The words a refusal is told in on stderr (the typed refusal is `Refusal`; these are for a person). -/
def Refusal.text : Refusal → String
  | .address .notObject => "the item is not an object"
  | .address (.wrongType f) => s!"its `{f}` is not a string"
  | .address .profileWithTo => "it has a `profile` together with a `to`"
  | .address (.unknownIdentity i) => s!"unknown identity {i}: the registry of the mesh file does not hold it"
  | .registry (.missing f) => s!"the identity registry lacks `{f}`"
  | .registry (.wrongType f) => s!"the identity registry's `{f}` is of the wrong type"
  | .registry (.duplicate i) => s!"the identity registry holds {i} twice"
  | .registry (.notName i) => s!"the identity registry holds {i}, which is not a name"
  | .registry (.unknown i) => s!"unknown identity {i}"

/-- The exit code of a worker that starts nothing because the route refused (no report is written: the supervisor sees the worker gone and finishes nothing, so the lease lapses and another host takes the item). -/
def refusedExit : Nat := 4

/-- The line told on stderr for a refused item. -/
def refusalLine (id : String) (r : Refusal) : String := s!"launch: item {id} is not started: {r.text}"

/-- **The line a refused verdict is told in**: only a refusal has one (the interpreter starts nothing exactly when there is one). -/
def stopLine (id : String) : Verdict → Option String
  | .refused r => some (refusalLine id r)
  | _ => none

/-- Only a refusal stops the launch. -/
theorem stopLine_iff (id : String) (v : Verdict) : (stopLine id v).isSome = true ↔ ∃ r, v = .refused r := by
  cases v <;> simp [stopLine]

/-- Witness: a refusal stops, today's launch and a target do not. -/
example : (stopLine "i" (.refused (.address (.unknownIdentity "g")))).isSome = true := (stopLine_iff _ _).2 ⟨_, rfl⟩

example : stopLine "i" .today = none ∧ stopLine "i" (.launch ⟨"p", none⟩) = none := ⟨rfl, rfl⟩

/-- **The members of a launch added to the agent's**: after them; today's launch adds none. -/
def withMembers (v : Verdict) (ms : List (String × String)) : List (String × String) := ms ++ members v

/-- **Today's launch is the list it was**, byte for byte. -/
theorem withMembers_today (ms : List (String × String)) : withMembers .today ms = ms := by
  simp [withMembers, members]

/-- Witness. -/
example : withMembers .today [("LUNG_MODEL", "m")] = [("LUNG_MODEL", "m")] := withMembers_today _

/-- **The flag off is today's launch**: the verdict is `today` whatever the registry and the item. -/
theorem decide_off (registry item : Json) : decide false registry item = .today := by
  simp [decide, decideWith]

/-- **No member is added by today's launch**, so the agent's environment is the list it was. -/
theorem members_today : members .today = [] := rfl

/-- Witness: an item with an identity and a profile that would be refused, with the flag off, is `today` and gains nothing. -/
example : members (decide false (Json.mkObj []) (Json.mkObj [("to", "forge"), ("profile", "x")])) = [] := by
  rw [decide_off]; rfl

/-- **An item as `WorkItem.encode` writes it (every item in the queue today) is `today` with the flag on**, whatever the registry. -/
theorem decide_today_item (registry : Json) (i : WorkItem.Item)
    (h : Addressing.decode (JsonBridge.toLean (JsonBridge.ofLean (WorkItem.encode i))) = .ok {}) :
    decide true registry (JsonBridge.ofLean (WorkItem.encode i)) = .today := by
  simp [decide, decideWith, h]

/-- Witness: a concrete item. -/
example : decide true (Json.mkObj []) (JsonBridge.ofLean (WorkItem.encode ⟨"fix it\n", "it builds", none, "lung", none, none, none⟩)) = .today := by
  decide +kernel

/-- **A nameless item never depends on the registry**: with no `to`, any two registries give the same verdict. -/
theorem decide_nameless_ignores_registry (on : Bool) (r1 r2 item : Json) (a : Addressing.Addressing)
    (ha : Addressing.decode (JsonBridge.toLean item) = .ok a) (hn : a.to = none) : decide on r1 item = decide on r2 item := by
  cases on
  · simp [decide, decideWith]
  · simp [decide, decideWith, ha, hn]
    cases a.profile <;> rfl

/-- Witness: a nameless item, a registry that does not decode and one that does. -/
example : decide true (Json.mkObj [("identities", Json.null)]) (Json.mkObj [("intent", "x")]) = decide true (JsonBridge.ofLean Identity.okJson) (Json.mkObj [("intent", "x")]) := by
  decide +kernel

/-- **A `to` the registry holds launches the registry's profile, attached as that identity**: whatever else is in the registry. -/
theorem decide_identity (registry item : Json) (a : Addressing.Addressing) (reg : Identity.Registry) (id : String) (i : Identity.Identity)
    (ha : Addressing.decode (JsonBridge.toLean item) = .ok a) (ht : a.to = some id) (hr : Identity.decode (JsonBridge.toLean registry) = .ok reg) (hf : reg.find? id = some i) :
    decide true registry item = .launch ⟨i.profile, some id⟩ := by
  have hp : a.profile = none ∨ ∃ p, a.profile = some p := by cases a.profile <;> simp
  have hl : lookupOf reg id = some i.profile := by simp [lookupOf, hf]
  simp [decide, decideWith, ha, ht, hr, ofRoute, Addressing.route_identity (lookupOf reg) "" a id i.profile ht hl]

/-- Witness: `forge` of the registry of `Identity.okJson` is a `coder`. -/
example : decide true (JsonBridge.ofLean Identity.okJson) (Json.mkObj [("to", "forge"), ("intent", "x")]) = .launch ⟨"coder", some "forge"⟩ := by decide +kernel

example : members (decide true (JsonBridge.ofLean Identity.okJson) (Json.mkObj [("to", "forge")])) = [("LUNG_IDENTITY", "forge"), ("LUNG_AGENT_PROFILE", "coder")] := by decide +kernel

/-- **A `to` the registry lacks is refused, naming it.** -/
theorem decide_unknown_refused (registry item : Json) (a : Addressing.Addressing) (reg : Identity.Registry) (id : String)
    (ha : Addressing.decode (JsonBridge.toLean item) = .ok a) (ht : a.to = some id) (hr : Identity.decode (JsonBridge.toLean registry) = .ok reg) (hf : reg.find? id = none) :
    decide true registry item = .refused (.address (.unknownIdentity id)) := by
  have hl : lookupOf reg id = none := by simp [lookupOf, hf]
  simp [decide, decideWith, ha, ht, hr, ofRoute, Addressing.route_unknown_identity_refused (lookupOf reg) "" a id ht hl]

/-- Witness: `ghost` is not in the registry, and an empty registry (no `identities`) holds nobody. -/
example : decide true (JsonBridge.ofLean Identity.okJson) (Json.mkObj [("to", "ghost")]) = .refused (.address (.unknownIdentity "ghost")) := by decide +kernel

example : decide true (Json.mkObj []) (Json.mkObj [("to", "forge")]) = .refused (.address (.unknownIdentity "forge")) := by decide +kernel

/-- **A registry that does not decode refuses an item with a `to`** (it does not stop a nameless one: `decide_nameless_ignores_registry`). -/
theorem decide_registry_refused (registry item : Json) (a : Addressing.Addressing) (id : String) (r : Identity.Refusal)
    (ha : Addressing.decode (JsonBridge.toLean item) = .ok a) (ht : a.to = some id) (hr : Identity.decode (JsonBridge.toLean registry) = .error r) :
    decide true registry item = .refused (.registry r) := by
  simp [decide, decideWith, ha, ht, hr]

/-- Witness: a registry whose `identities` is `null`, and one with a duplicate. -/
example : decide true (Json.mkObj [("identities", Json.null)]) (Json.mkObj [("to", "forge")]) = .refused (.registry (.wrongType "identities")) := by decide +kernel

example : decide true (JsonBridge.ofLean Identity.dupJson) (Json.mkObj [("to", "a")]) = .refused (.registry (.duplicate "a")) := by decide +kernel

/-- **A nameless item with a `profile` launches that profile, unattached.** -/
theorem decide_worker_profile (registry item : Json) (a : Addressing.Addressing) (p : String)
    (ha : Addressing.decode (JsonBridge.toLean item) = .ok a) (ht : a.to = none) (hp : a.profile = some p) :
    decide true registry item = .launch ⟨p, none⟩ := by
  simp [decide, decideWith, ha, ht, hp, ofRoute, Addressing.route_worker_profile (fun _ => none) "" a p ht hp]

/-- Witness. -/
example : decide true (Json.mkObj []) (Json.mkObj [("profile", "judge")]) = .launch ⟨"judge", none⟩ := by decide +kernel

/-- **The default profile is never read**: for an address with a `to` or a `profile`, `route` gives the same answer whatever default it is given. -/
theorem route_default_unused (lk : String → Option String) (d d' : String) (a : Addressing.Addressing) (h : a.to ≠ none ∨ a.profile ≠ none) :
    Addressing.route lk d a = Addressing.route lk d' a := by
  unfold Addressing.route
  rcases ht : a.to with _ | id
  · rcases hp : a.profile with _ | p
    · rw [ht, hp] at h; simp at h
    · simp
  · rfl

/-- Witness: a `profile` alone. -/
example : Addressing.route (fun _ => none) "x" ⟨none, some "judge", none, none, none⟩ = Addressing.route (fun _ => none) "y" ⟨none, some "judge", none, none, none⟩ :=
  route_default_unused _ _ _ _ (Or.inr (by simp))

/-- **The members of a launch**: the identity member is there exactly when the target has an identity, and carries it; the profile member is always there and carries the profile. -/
theorem members_identity (t : Addressing.Target) :
    (∀ i, (identityKey, i) ∈ members (.launch t) ↔ t.identity = some i) ∧ (profileKey, t.profile) ∈ members (.launch t) := by
  refine ⟨fun i => ?_, ?_⟩
  · rcases h : t.identity with _ | j <;> simp [members, h, identityKey, profileKey, eq_comm]
  · simp [members]

/-- **A worker (no identity) has no identity member.** -/
theorem members_worker (p : String) (i : String) : (identityKey, i) ∉ members (.launch ⟨p, none⟩) := by
  simp [members, identityKey, profileKey]

/-- Witness: both shapes. -/
example : (identityKey, "forge") ∈ members (.launch ⟨"coder", some "forge"⟩) := (members_identity _).1 "forge" |>.2 rfl

example : members (.launch ⟨"judge", none⟩) = [("LUNG_AGENT_PROFILE", "judge")] := rfl

end LungSpec.LaunchRoute
