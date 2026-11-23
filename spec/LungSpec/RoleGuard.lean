import LungSpec.System
import LungSpec.Fleetwork
/-! # Which role a process may run as, at which depth, and what profile it gets (glue inventory row 11)

`lung-agent` reads three things from its environment before it does anything else: `LUNG_ROLE`, `LUNG_DEPTH`, and the verifier's switches.
What those say decides whether the process starts at all (a chief below the top of the fleet is refused, a steward at crew depth is refused: a
recursive steward once made hundreds of worktrees before this guard existed), what limits and tool permissions the machine runs under, and whether
the finish gate is on. That used to be written in the handler (`Lung.Roles.setupFor`, `Lung.Roles.gateFromEnv`, `Lung.Interp.profileOf`). It is
decided here, and the handlers only read the environment, call these definitions and perform the answer.

* `admit_iff_depth_rule`: a process is admitted iff its depth is no deeper than its place in the tree (chief 0, steward 1, crew 2);
* `spawn_keeps_admission` / `no_fourth_level`: the reporting line of depth three, as a fact about the guard the binary runs;
* `profileOf_wf`, `profileOf_allows_iff`: the profile every run gets is well formed and permits exactly the tools it has;
* `gateRounds_on_iff`: the finish gate is on iff a check was asked for or the role has members.

-/
namespace LungSpec.RoleGuard
open LungSpec LungSpec.System

/-! ## Reading the environment -/

/-- A natural number from an environment variable; anything unset or not a plain decimal is the default. (Fail-open by nature for a depth:
`LUNG_DEPTH=abc` reads as 0. The parent sets the variable; `lung-check` pins this byte for byte so a change is a decision, not an accident.) -/
def parseNat (v : Option String) (d : Nat) : Nat := (v.bind String.toNat?).getD d

theorem parseNat_none (d : Nat) : parseNat none d = d := rfl

/-- **Lung's home**, the one function: `LUNG_HOME` when it is set, else `$HOME/.lung` (an unset `HOME` is `.`). The mesh's file, the judge's audit trail and the
instances' index are all under it. -/
def lungHomeOf (lungHome homeEnv : Option String) : String := lungHome.getD (homeEnv.getD "." ++ "/.lung")

/-- A set `LUNG_HOME` is lung's home, whatever `HOME` is. -/
theorem lungHomeOf_set (h : String) (o : Option String) : lungHomeOf (some h) o = h := rfl

/-- Without `LUNG_HOME`, lung's home is `$HOME/.lung`. -/
theorem lungHomeOf_default (h : String) : lungHomeOf none (some h) = h ++ "/.lung" := rfl

example : lungHomeOf (some "/l") (some "/h") = "/l" ∧ lungHomeOf none (some "/h") = "/h/.lung" ∧ lungHomeOf none none = "./.lung" := ⟨rfl, rfl, rfl⟩

/-- The mode a process runs in: `LUNG_ROLE`, where anything that is not `chief` or `steward` is the solo coder (the crew and the validators run solo). -/
inductive Mode where
  | solo | chief | steward
  deriving DecidableEq, Repr

def Mode.ofEnv : Option String → Mode
  | some "chief" => .chief
  | some "steward" => .steward
  | _ => .solo

/-! ## Admission by depth -/

/-- Where a role sits in the fleet: chief 0 (the top), steward 1, crew 2. -/
def _root_.LungSpec.Role.fleetDepth : Role → Nat
  | .principal => 0 | .chief => 0 | .steward => 1 | .crew => 2

/-- The role a mode commissions as, when it takes part in the fleet's tree. -/
def Mode.role : Mode → Option Role
  | .solo => none | .chief => some .chief | .steward => some .steward

/-- The depth a commissioned member runs at: one level below its commissioner. The parent sets it; the child's guard reads it. -/
def spawnDepth (d : Nat) : Nat := d + 1

/-- The chief runs at the top (depth 0), so its stewards run at depth `spawnDepth 0`. -/
def chiefChildDepth : Nat := spawnDepth Role.chief.fleetDepth

/-- **The guard**: the refusal (its exact words) when this mode may not run at this depth, `none` when it is admitted. -/
def refusal : Mode → Nat → Option String
  | .chief, d =>
    if d ≥ 1 then some "a chief cannot run below the top of the fleet (fleet depth >= 1): refusing" else none
  | .steward, d =>
    if d ≥ 2 then some "a crew member cannot be a steward (fleet depth >= 2): refusing" else none
  | .solo, _ => none

/-- **`admit_iff_depth_rule`.** A mode that takes a place in the tree is admitted iff its depth is no deeper than that place: a chief only at the
top, a steward at the top or under a chief, never at crew depth; the solo coder (crew, validators) is never refused by depth. -/
theorem admit_iff_depth_rule (m : Mode) (d : Nat) :
    refusal m d = none ↔ ∀ r, m.role = some r → d ≤ r.fleetDepth := by
  cases m <;> simp [refusal, Mode.role, Role.fleetDepth] <;> omega

/-- The rule says why: a refused process is below its place. -/
theorem refused_iff_too_deep (m : Mode) (d : Nat) :
    (refusal m d).isSome ↔ ∃ r, m.role = some r ∧ r.fleetDepth < d := by
  cases m <;> simp [refusal, Mode.role, Role.fleetDepth] <;> omega

/-- A chief is only ever admitted at the top; so the depth it gives its stewards is exactly `chiefChildDepth`, whatever the environment said. -/
theorem chief_child_depth (d : Nat) (h : refusal .chief d = none) : spawnDepth d = chiefChildDepth := by
  have : d = 0 := by simp [refusal] at h; omega
  subst this; rfl

/-- A chief is never started by a commissioner: a member runs at `spawnDepth d ≥ 1`, where a chief is refused. -/
theorem chief_never_spawned (d : Nat) : refusal .chief (spawnDepth d) ≠ none := by
  simp [refusal, spawnDepth]

/-- **Commissioning keeps admission**: the tree makes a chief's member a steward (`kidsOf`), and a steward run one level below an admitted chief is
admitted too. The guard does not refuse what the tree builds. -/
theorem spawn_keeps_admission (d : Nat) (h : refusal .chief d = none) :
    Role.steward ∈ kidsOf Role.chief ∧ refusal .steward (spawnDepth d) = none := by
  refine ⟨by simp [kidsOf], ?_⟩
  simp [refusal, spawnDepth] at h ⊢; omega

/-- **The tree of depth three, about the binary's guard.** An admitted fleet process (chief or steward) is at depth 0 or 1; so of any three
processes commissioned one under the other, one level apart, the third is refused if all three are fleet roles: no chain of fleet roles
is longer than two, and the member of the third level is a crew member, which runs solo (and cannot start members: `refusal .steward 2`). -/
theorem no_fourth_level (m1 m2 m3 : Mode) (h1 : m1 ≠ .solo) (h2 : m2 ≠ .solo) (h3 : m3 ≠ .solo) (d : Nat)
    (a1 : refusal m1 d = none) (a2 : refusal m2 (spawnDepth d) = none) :
    refusal m3 (spawnDepth (spawnDepth d)) ≠ none := by
  cases m1 <;> cases m2 <;> cases m3 <;> simp_all [refusal, spawnDepth] <;> omega

/-- **A crew member cannot start crew** (the steward guard, at the depth a steward gives its members): a process one level below a steward at depth
1 or deeper, running as a steward, is refused. -/
theorem crew_cannot_be_steward (d : Nat) (h : 1 ≤ d) : refusal .steward (spawnDepth d) ≠ none := by
  simp [refusal, spawnDepth]; omega

/-! ## The profile a run gets -/

/-- **The cost units a run's profile is charged against.** With the money settings OFF (`LUNG_SPEND` unset) it is the run's
`LUNG_BUDGET`, exactly as before. With them ON the cost units are **not the limit** (decision 0032: one limit, not two):
the profile's budget is `moneyUnits`, a number no run reaches, so the machine's cost-unit stop can never fire and the
allowance, the judgement and the fuse (`LungSpec.SpendRun`) are the only thing that ends a run for money. It is not a new
cap: it is the absence of the old one, written as a number the machine's own type needs. -/
def moneyUnits : Nat := 1000000000000

/-- **What a run's cost units are**: the environment's `LUNG_BUDGET` when the money settings are off, and `moneyUnits` when
they are on (`SpendRun.budgetEnforced`: one limit, not two). -/
def budgetOf (spend : Bool) (budget : Nat) : Nat := if spend then moneyUnits else budget

/-- **Off, the budget is the run's own**: a run with `LUNG_SPEND` unset is charged against exactly the `LUNG_BUDGET` it
always was. -/
theorem budgetOf_off (b : Nat) : budgetOf false b = b := rfl

/-- **On, the cost units are not the limit**: the profile's budget is `moneyUnits`, so the machine's cost-unit stop cannot
fire and the money settings are what end a run for money. -/
theorem budgetOf_on (b : Nat) : budgetOf true b = moneyUnits := rfl

/-- The profile of a run, from its limits and how many tools it has (tool names are 1 .. n; 0 is "unknown"): all tools allowed, arguments valid when
non-zero, the spend cap one grace call above the budget. A role is a different `nTools` and a different gate, never a different code path. -/
def profileOf (window reserve admitCap followCap budget callsPerHour nTools gateRounds : Nat) : Profile where
  id := 0
  reg := { known := fun t => 1 ≤ t && t ≤ nTools, valid := fun t a => 1 ≤ t && t ≤ nTools && a != 0 }
  rules := [fun t => if 1 ≤ t && t ≤ nTools then some .allow else none]
  route := 0
  limits := { window, reserve, admitCap, followCap, budget, spendCap := budget + 1, turnsPerMin := 0, quotaPerHour := callsPerHour }
  memoryScope := 0
  kids := []
  gateRounds := gateRounds

/-- **Every run's profile is well formed**: its spend cap covers its budget and the one grace call (the `spendCap = budget + 1` the binary uses). -/
theorem profileOf_wf (w r a f b c n g : Nat) : (profileOf w r a f b c n g).Wf := by
  simp [profileOf, Profile.Wf]

/-- The profile permits exactly the tools the role has: tool `t` is allowed iff `1 ≤ t ≤ n`. -/
theorem profileOf_allows_iff (w r a f b c n g t : Nat) :
    verdict (profileOf w r a f b c n g).rules t = .allow ↔ 1 ≤ t ∧ t ≤ n := by
  simp only [profileOf, verdict]
  by_cases h : 1 ≤ t ∧ t ≤ n <;> simp [h]

/-- A tool that does not exist is unknown to the registry, and its permission is a denial. -/
theorem profileOf_unknown (w r a f b c n g t : Nat) (h : ¬ (1 ≤ t ∧ t ≤ n)) :
    (profileOf w r a f b c n g).reg.known t = false ∧ verdict (profileOf w r a f b c n g).rules t = .deny := by
  have hk : (profileOf w r a f b c n g).reg.known t = false := by
    simp only [profileOf]; simp
    intro h1; exact Nat.lt_of_not_ge fun h2 => h ⟨h1, h2⟩
  have hd : verdict (profileOf w r a f b c n g).rules t = .deny := by
    simp only [profileOf, verdict]; simp
    have h' : ¬ (1 ≤ t ∧ t ≤ n) := h
    simp [h']
  exact ⟨hk, hd⟩

/-- Rounds are the machine's gate budget, nothing else on the profile moves with them. -/
theorem profileOf_gate (w r a f b c n g : Nat) : (profileOf w r a f b c n g).gateRounds = g := rfl

/-! ## The finish gate's switches -/

/-- Whether the verifier's gate is on, and for how many rounds. The gate is on iff a required pattern, a verify command, a required change was
asked for, or the role has members whose reports are judged; the rounds are `LUNG_VERIFY_ROUNDS`, else 6 with members and 5 without. -/
def gateRounds (pattern verify : Option String) (requireChange hasMembers : Bool) (roundsEnv : Option String) : Option Nat :=
  if pattern.isNone && verify.isNone && !requireChange && !hasMembers then none
  else some (parseNat roundsEnv (if hasMembers then 6 else 5))

/-- **The gate is on iff something asks for it.** -/
theorem gateRounds_on_iff (p v : Option String) (c m : Bool) (e : Option String) :
    (gateRounds p v c m e).isSome ↔ (p.isSome ∨ v.isSome ∨ c = true ∨ m = true) := by
  cases p <;> cases v <;> cases c <;> cases m <;> simp [gateRounds]

/-- Nothing asked: no gate, whatever `LUNG_VERIFY_ROUNDS` says. -/
theorem gateRounds_off (e : Option String) : gateRounds none none false false e = none := rfl

/-- The default rounds, when `LUNG_VERIFY_ROUNDS` is unset. -/
theorem gateRounds_default (p v : Option String) (c : Bool) (h : p.isSome ∨ v.isSome ∨ c = true) :
    gateRounds p v c false none = some 5 ∧ gateRounds p v c true none = some 6 := by
  constructor <;> cases p <;> cases v <;> cases c <;> simp_all [gateRounds, parseNat]

end LungSpec.RoleGuard
