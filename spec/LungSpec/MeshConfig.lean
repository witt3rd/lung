import LeanJson.Compat
import LungSpec.Mesh
/-! # Reading the mesh's configuration: JSON in, a `Mesh` or the reason it was refused

The configuration is the deployment's (which profiles, pools, durable instances and grants exist); lung ships none. It is read here, fail-closed: an
unknown word, a missing required field or a field of the wrong type is refused with its path, never defaulted. `problems` checks what a reader cannot
see field by field (ids unique, every base, pool and instance names a profile that exists, pools are bound to spawnable profiles, the principal is an
instance), and **a configuration with no problems boots every pool** (`pool_boots`): a commission never fails for a reason in the configuration. -/
open LeanJson.Compat

namespace LungSpec.Mesh

def instancingOf : String → Option Instancing
  | "spawnable" => some .spawnable
  | "named" => some .named
  | _ => none

def lifetimeOf : String → Option Lifetime
  | "ephemeral" => some .ephemeral
  | "durable" => some .durable
  | _ => none

theorem instancingOf_iff (w : String) (i : Instancing) : instancingOf w = some i ↔ w = (match i with | .spawnable => "spawnable" | .named => "named") := by
  cases i <;> unfold instancingOf <;> split <;> simp_all

/-! ## Fields: required, or optional (absent is `none`; present and mistyped is refused) -/

def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption

def reqStr (j : Json) (k : String) : Except String String :=
  match field j k with
  | some (.str s) => .ok s
  | some _ => .error s!"{k}: not a string"
  | none => .error s!"{k}: missing"

def optStr (j : Json) (k : String) : Except String (Option String) :=
  match field j k with
  | some (.str s) => .ok (some s)
  | some .null | none => .ok none
  | some _ => .error s!"{k}: not a string"

def optNat (j : Json) (k : String) : Except String (Option Nat) :=
  match field j k with
  | some .null | none => .ok none
  | some v => match v.getNat? with
    | .ok n => .ok (some n)
    | .error _ => .error s!"{k}: not a natural number"

def optBool (j : Json) (k : String) : Except String (Option Bool) :=
  match field j k with
  | some (.bool b) => .ok (some b)
  | some .null | none => .ok none
  | some _ => .error s!"{k}: not a boolean"

def strsOf (k : String) (vs : List Json) : Except String (List String) :=
  vs.mapM fun v => match v with | .str s => .ok s | _ => .error s!"{k}: an entry is not a string"

def optStrs (j : Json) (k : String) : Except String (Option (List String)) :=
  match field j k with
  | some (.arr a) => (strsOf k a.toList).map some
  | some .null | none => .ok none
  | some _ => .error s!"{k}: not a list"

def arrOf (j : Json) (k : String) : Except String (List Json) :=
  match field j k with
  | some (.arr a) => .ok a.toList
  | some .null | none => .ok []
  | some _ => .error s!"{k}: not a list"

def at_ {α : Type} (path : String) : Except String α → Except String α
  | .ok a => .ok a
  | .error e => .error s!"{path}.{e}"

/-! ## The records -/

def settingsOf (j : Json) : Except String Settings := do
  pure { tools := ← optStrs j "tools", instructions := ← optStr j "instructions", model := ← optStr j "model", budget := ← optNat j "budget",
         callsPerHour := ← optNat j "calls_per_hour", commissions := ← optNat j "commissions", gateRounds := ← optNat j "gate_rounds",
         readOnly := ← optStrs j "read_only", protect := ← optStrs j "protect", network := ← optBool j "network" }

def profileOf (j : Json) : Except String Profile := do
  let id ← reqStr j "id"
  let w ← reqStr j "instancing"
  let some inst := instancingOf w | .error s!"instancing: unknown word {w} (spawnable or named)"
  let s ← match field j "settings" with
    | some o@(.obj _) => at_ "settings" (settingsOf o)
    | some .null | none => pure {}
    | some _ => .error "settings: not an object"
  pure { id, base := ← optStr j "base", instancing := inst, learnsToClass := (← optBool j "learns_to_class").getD false, settings := s }

def poolOf (j : Json) : Except String Pool := do
  pure { id := ← reqStr j "id", profile := ← reqStr j "profile" }

def instanceOf (j : Json) : Except String Instance := do
  let w ← reqStr j "lifetime"
  let some l := lifetimeOf w | .error s!"lifetime: unknown word {w} (ephemeral or durable)"
  pure { id := ← reqStr j "id", profile := ← reqStr j "profile", lifetime := l }

def grantOf (j : Json) : Except String (String × String) := do
  pure (← reqStr j "who", ← reqStr j "action")

def listOf {α : Type} (k : String) (f : Json → Except String α) (vs : List Json) : Except String (List α) :=
  (vs.zipIdx.mapM fun (v, n) => at_ s!"{k}[{n}]" (f v))

/-- **The configuration**: a `Mesh`, or the first thing that is wrong with it, with its path. -/
def meshOf (j : Json) : Except String Mesh := do
  pure { principal := ← reqStr j "principal",
         profiles := ← listOf "profiles" profileOf (← arrOf j "profiles"),
         instances := ← listOf "instances" instanceOf (← arrOf j "instances"),
         pools := ← listOf "pools" poolOf (← arrOf j "pools"),
         grants := ← listOf "grants" grantOf (← arrOf j "grants") }

/-! ## What a reader cannot see field by field -/

def dupes (ids : List String) : List String := (ids.filter fun i => ids.count i > 1).eraseDups

/-- Pools bound to a profile that does not exist, or to a named one. -/
def Mesh.poolProblems (m : Mesh) : List String :=
  m.pools.filterMap fun pl => match m.profile? pl.profile with
    | none => some s!"pool {pl.id} names profile {pl.profile}, which does not exist"
    | some pr => if pr.instancing = .spawnable then none else some s!"pool {pl.id} is bound to {pl.profile}, which is named, not spawnable"

/-- Everything wrong with a mesh, in words; empty when it is sound. -/
def Mesh.problems (m : Mesh) : List String :=
  (dupes (m.profiles.map (·.id))).map (s!"profile {·} is declared twice") ++
  (dupes (m.instances.map (·.id))).map (s!"instance {·} is declared twice") ++
  (dupes (m.pools.map (·.id))).map (s!"pool {·} is declared twice") ++
  (m.profiles.filterMap fun p => p.base.bind fun b => if (m.profile? b).isNone then some s!"profile {p.id} overlays {b}, which does not exist" else none) ++
  m.poolProblems ++
  (m.instances.filterMap fun i => if (m.profile? i.profile).isNone then some s!"instance {i.id} is of profile {i.profile}, which does not exist" else none) ++
  (if (m.instance? m.principal).isNone then [s!"the principal {m.principal} is not an instance"] else [])

/-- **A sound configuration boots every pool**: for any id not yet taken, a commission to any declared pool starts a fresh ephemeral instance. -/
theorem pool_boots {m : Mesh} {home p f : String} {pl : Pool} (hs : m.problems = []) (hp : m.pool? p = some pl) (hf : m.instance? f = none) :
    ∃ b, m.boot home (.pool p f) = .ok b := by
  have hmem : pl ∈ m.pools := List.mem_of_find?_eq_some hp
  have h5 : m.poolProblems = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    have hin : x ∈ m.problems := by simp [Mesh.problems, hx]
    simp [hs] at hin
  unfold Mesh.poolProblems at h5
  have hnone := List.filterMap_eq_nil_iff.mp h5 pl hmem
  cases hr : m.profile? pl.profile with
  | none => simp [hr] at hnone
  | some pr =>
    cases hi : pr.instancing with
    | named => simp [hr, hi] at hnone
    | spawnable => simp [Mesh.boot, hp, hr, hi, hf]

end LungSpec.Mesh
