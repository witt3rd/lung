import LungSpec.System
import LungSpec.Fleetwork
import LungSpec.OneMoney
import LungSpec.RunLimits
import LungSpec.CallNumbers
import LungSpec.StorePlan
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

/-- **The cost units a run's profile is charged against** when exact-dollar accounting is active: the cost units are
**not the limit** (decision 0032: one limit, not two): the profile's budget is `moneyUnits`, a number no run reaches, so
the machine's cost-unit stop can never fire and the allowance, the judgement and the fuse (`LungSpec.SpendRun`) are the
only thing that ends a run for money. It is not a new cap: it is the absence of the old one, written as a number the
machine's own type needs. -/
def moneyUnits : Nat := 1000000000000

/-- **What a run's cost units are**: `moneyUnits` when the money settings are active, else the default `budget`. -/
def budgetOf (spend : Bool) (budget : Nat) : Nat := if spend then moneyUnits else budget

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

/-- **One-money profile**: a run's profile wired with `LungSpec.OneMoney` (`SpendRun.Settings`): no cost-unit limit
(`budget = moneyUnits`, `reserve = 0`, `spendCap = moneyUnits + 1`) because the dollar fuse (`st.fuse`) is the
sole money ceiling. -/
def profileOfOneMoney (window admitCap followCap callsPerHour nTools gateRounds : Nat)
    (_st : SpendRun.Settings) : Profile :=
  profileOf window 0 admitCap followCap moneyUnits callsPerHour nTools gateRounds

/-- **Every one-money profile is well formed**. -/
theorem profileOfOneMoney_wf (w a f c n g : Nat) (st : SpendRun.Settings) :
    (profileOfOneMoney w a f c n g st).Wf :=
  profileOf_wf w 0 a f moneyUnits c n g

/-- **A one-money profile uses `moneyUnits` (`budgetOf true _`)** with zero cost-unit reserve. -/
theorem profileOfOneMoney_limits (w a f c n g : Nat) (st : SpendRun.Settings) (b : Nat) :
    (profileOfOneMoney w a f c n g st).limits.budget = budgetOf true b ∧
    (profileOfOneMoney w a f c n g st).limits.reserve = 0 :=
  ⟨rfl, rfl⟩

/-- **The one-money profile permits exactly the tools the role has.** -/
theorem profileOfOneMoney_allows_iff (w a f c n g t : Nat) (st : SpendRun.Settings) :
    verdict (profileOfOneMoney w a f c n g st).rules t = .allow ↔ 1 ≤ t ∧ t ≤ n :=
  profileOf_allows_iff w 0 a f moneyUnits c n g t

/-- **One-money settings from the environment** (`OneMoney.settingsOf`), producing either a typed usage refusal
or a well-formed `profileOfOneMoney` governed solely by the dollar fuse. -/
def profileOfOneMoneyEnv (window admitCap followCap callsPerHour nTools gateRounds : Nat)
    (get : String → Option String) : Except String Profile :=
  (OneMoney.settingsOf get).map (profileOfOneMoney window admitCap followCap callsPerHour nTools gateRounds)

/-- **An environment accepted by `profileOfOneMoneyEnv` yields a well-formed profile** with `budget = moneyUnits`
and `reserve = 0`. -/
theorem profileOfOneMoneyEnv_ok (w a f c n g : Nat) (get : String → Option String) (p : Profile)
    (h : profileOfOneMoneyEnv w a f c n g get = .ok p) :
    p.Wf ∧ p.limits.budget = moneyUnits ∧ p.limits.reserve = 0 := by
  unfold profileOfOneMoneyEnv at h
  cases hs : OneMoney.settingsOf get with
  | error e => simp [hs, Except.map] at h
  | ok st =>
    simp [hs, Except.map] at h
    subst h
    exact ⟨profileOfOneMoney_wf w a f c n g st, rfl, rfl⟩

/-- **Non-vacuity witness**: a valid `OneMoney.settingsOf` environment produces a well-formed `profileOfOneMoneyEnv`
whose `budget` is `moneyUnits` and whose `reserve` is `0`. -/
example :
    ∃ p, profileOfOneMoneyEnv 128000 32000 16 300 4 5 (fun v =>
      if v = "LUNG_ALLOWANCE_USD" then some "2"
      else if v = "LUNG_FUSE_USD" then some "5"
      else none) = .ok p ∧ p.Wf ∧ p.limits.budget = moneyUnits ∧ p.limits.reserve = 0 := by
  have ha : Money.ofDecimal "2" = some 2000000000000 := by decide
  have hf : Money.ofDecimal "5" = some 5000000000000 := by decide
  have hp : SpendRun.settingsOf.pricesOf (fun v =>
      if v = "LUNG_ALLOWANCE_USD" then some "2"
      else if v = "LUNG_FUSE_USD" then some "5"
      else none) = .ok none := by
    simp [SpendRun.settingsOf.pricesOf]
  have hs : OneMoney.settingsOf (fun v =>
      if v = "LUNG_ALLOWANCE_USD" then some "2"
      else if v = "LUNG_FUSE_USD" then some "5"
      else none) = .ok ⟨2000000000000, 5000000000000, none⟩ := by
    simp [OneMoney.settingsOf, ha, hf, hp]
  refine ⟨profileOfOneMoney 128000 32000 16 300 4 5 ⟨2000000000000, 5000000000000, none⟩, ?_,
    profileOfOneMoney_wf _ _ _ _ _ _ _, rfl, rfl⟩
  simp [profileOfOneMoneyEnv, hs, Except.map]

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

/-! ## Profile selection and environment orchestration (`Lung.Interp.Env`) -/

/-- Select the `Profile` for a run from `LungSpec.RunLimits.Limits`, tool count, gate rounds,
and optional `finishTool` slot: uses `profileOfOneMoney` when `lim.spend = some st`, otherwise
`profileOf` with `budgetOf false lim.budget`. -/
def profileOfLimits (lim : RunLimits.Limits) (nTools : Nat) (gateRounds : Nat := 0) (finishTool : Nat := 0) : Profile :=
  let base := match lim.spend with
    | some st => profileOfOneMoney lim.ctxLimit lim.admitCap lim.followCap lim.callsPerHour nTools gateRounds st
    | none => profileOf lim.ctxLimit lim.reserve lim.admitCap lim.followCap
        (budgetOf false lim.budget) lim.callsPerHour nTools gateRounds
  { base with finishTool }

/-- Every profile built by `profileOfLimits` is well formed. -/
theorem profileOfLimits_wf (lim : RunLimits.Limits) (nTools gateRounds finishTool : Nat) :
    (profileOfLimits lim nTools gateRounds finishTool).Wf := by
  unfold profileOfLimits
  cases h : lim.spend with
  | some st =>
    simpa [Profile.Wf] using profileOfOneMoney_wf lim.ctxLimit lim.admitCap lim.followCap lim.callsPerHour nTools gateRounds st
  | none =>
    simpa [Profile.Wf] using profileOf_wf lim.ctxLimit lim.reserve lim.admitCap lim.followCap
      (budgetOf false lim.budget) lim.callsPerHour nTools gateRounds

/-- `profileOfLimits` permits exactly `1 ≤ t ≤ nTools`. -/
theorem profileOfLimits_allows_iff (lim : RunLimits.Limits) (nTools gateRounds finishTool t : Nat) :
    verdict (profileOfLimits lim nTools gateRounds finishTool).rules t = .allow ↔ 1 ≤ t ∧ t ≤ nTools := by
  unfold profileOfLimits
  cases h : lim.spend with
  | some st =>
    simpa using profileOfOneMoney_allows_iff lim.ctxLimit lim.admitCap lim.followCap lim.callsPerHour nTools gateRounds t st
  | none =>
    simpa using profileOf_allows_iff lim.ctxLimit lim.reserve lim.admitCap lim.followCap
      (budgetOf false lim.budget) lim.callsPerHour nTools gateRounds t

/-- `profileOfLimits` preserves `finishTool` and `gateRounds`. -/
theorem profileOfLimits_slots (lim : RunLimits.Limits) (nTools gateRounds finishTool : Nat) :
    (profileOfLimits lim nTools gateRounds finishTool).finishTool = finishTool ∧
    (profileOfLimits lim nTools gateRounds finishTool).gateRounds = gateRounds := by
  unfold profileOfLimits
  cases lim.spend <;> exact ⟨rfl, rfl⟩

/-- When `lim.spend = some st`, `profileOfLimits` uses `moneyUnits` and zero reserve. -/
theorem profileOfLimits_oneMoney (lim : RunLimits.Limits) (st : SpendRun.Settings)
    (h : lim.spend = some st) (nTools gateRounds finishTool : Nat) :
    (profileOfLimits lim nTools gateRounds finishTool).limits.budget = moneyUnits ∧
    (profileOfLimits lim nTools gateRounds finishTool).limits.reserve = 0 := by
  simp [profileOfLimits, h, profileOfOneMoney, profileOf]

/-- When `lim.spend = none`, `profileOfLimits` uses `lim.budget` and `lim.reserve`. -/
theorem profileOfLimits_legacy (lim : RunLimits.Limits)
    (h : lim.spend = none) (nTools gateRounds finishTool : Nat) :
    (profileOfLimits lim nTools gateRounds finishTool).limits.budget = lim.budget ∧
    (profileOfLimits lim nTools gateRounds finishTool).limits.reserve = lim.reserve := by
  simp [profileOfLimits, h, budgetOf, profileOf]

/-- Write a per-call number record to the journal when one is present. -/
def noteM {m : Type → Type} [Monad m]
    (appendEntry : Entry → m Unit) (hasJournal : Bool) (r : CallNumbers.Rec) : m Unit :=
  if hasJournal then appendEntry r.toEntry else pure ()

/-- Without a journal, `noteM` is a no-op. -/
theorem noteM_none {m : Type → Type} [Monad m]
    (appendEntry : Entry → m Unit) (r : CallNumbers.Rec) :
    noteM appendEntry false r = pure () := rfl

/-- With a journal, `noteM` appends `r.toEntry`. -/
theorem noteM_some {m : Type → Type} [Monad m]
    (appendEntry : Entry → m Unit) (r : CallNumbers.Rec) :
    noteM appendEntry true r = appendEntry r.toEntry := rfl

/-- Store a text in the environment's store/journal/mirror via `StorePlan.putM`. -/
def putM {m : Type → Type} [Monad m]
    (allocPut : String → m Nat)
    (appendPut : Nat → String → m Unit)
    (mirrorWrite : System.FilePath → Nat → String → m Unit)
    (hasJournal : Bool) (mirror : Option System.FilePath) (s0 : String) : m Payload :=
  StorePlan.putM allocPut appendPut mirrorWrite hasJournal mirror s0

/-- `putM` without a journal or mirror delegates directly to `StorePlan.putM`. -/
theorem putM_plain {m : Type → Type} [Monad m] [LawfulMonad m]
    (allocPut : String → m Nat) (appendPut : Nat → String → m Unit)
    (mirrorWrite : System.FilePath → Nat → String → m Unit) (s0 : String) :
    putM allocPut appendPut mirrorWrite false none s0 = (do
      let s := Policy.redactText s0
      let h ← allocPut s
      pure (.ref h (Policy.estimateTokens s.utf8ByteSize))) :=
  StorePlan.putM_plain allocPut appendPut mirrorWrite s0

/-- Excerpt a text bound for the context via `StorePlan.excerptM`. -/
def excerptM {m : Type → Type} [Monad m]
    (putText : String → m Payload)
    (tool : String) (budget : Nat) (out : String) : m String :=
  StorePlan.excerptM putText tool budget out

/-- When `out` fits within `budget`, `excerptM` returns `out` without storing. -/
theorem excerptM_fits {m : Type → Type} [Monad m] [LawfulMonad m]
    (putText : String → m Payload) (tool : String) (budget : Nat) (out : String)
    (h : VbmContext.fits budget out = true) :
    excerptM putText tool budget out = pure out :=
  StorePlan.excerptM_fits putText tool budget out h

/-- When `out` exceeds `budget`, `excerptM` stores `out` via `putText` and returns `VbmContext.excerpt`. -/
theorem excerptM_spill {m : Type → Type} [Monad m] [LawfulMonad m]
    (putText : String → m Payload) (tool : String) (budget : Nat) (out : String)
    (h : VbmContext.fits budget out = false) :
    excerptM putText tool budget out = (do
      let whole ← putText out
      pure (VbmContext.excerpt tool budget whole.handle out)) :=
  StorePlan.excerptM_spill putText tool budget out h

/-! ### Concrete `IO` wrappers (`Lung.Interp.Env`) -/

/-- Write a per-call number record to the journal when one is present (`IO` wrapper over `noteM`). -/
def ioNote {J : Type} (appendJournal : J → Entry → IO Unit) (journal : Option J)
    (r : CallNumbers.Rec) : IO Unit :=
  noteM (fun entry => match journal with | some j => appendJournal j entry | none => pure ()) journal.isSome r

/-- Without a journal, `ioNote` is a no-op. -/
theorem ioNote_none {J : Type} (appendJournal : J → Entry → IO Unit) (r : CallNumbers.Rec) :
    ioNote appendJournal (none : Option J) r = pure () := rfl

/-- With a journal `j`, `ioNote` appends `r.toEntry`. -/
theorem ioNote_some {J : Type} (appendJournal : J → Entry → IO Unit) (j : J) (r : CallNumbers.Rec) :
    ioNote appendJournal (some j) r = appendJournal j r.toEntry := rfl

/-- Store a text in the environment's store/journal/mirror (`IO` wrapper over `putFn`, deriving the
optional mirror directory `sandboxStore s / "handles"` when a sandbox is present). -/
def ioPut {J S : Type}
    (putFn : IO.Ref (Array String) → Option J → String → Option System.FilePath → IO Payload)
    (sandboxStore : S → System.FilePath)
    (texts : IO.Ref (Array String)) (journal : Option J) (sandbox : Option S) (s0 : String) : IO Payload :=
  putFn texts journal s0 (sandbox.map (fun s => sandboxStore s / "handles"))

/-- Without a sandbox, `ioPut` passes `mirror = none` to `putFn`. -/
theorem ioPut_none {J S : Type}
    (putFn : IO.Ref (Array String) → Option J → String → Option System.FilePath → IO Payload)
    (sandboxStore : S → System.FilePath)
    (texts : IO.Ref (Array String)) (journal : Option J) (s0 : String) :
    ioPut putFn sandboxStore texts journal (none : Option S) s0 = putFn texts journal s0 none := rfl

/-- With a sandbox `sb`, `ioPut` passes `mirror = some (sandboxStore sb / "handles")` to `putFn`. -/
theorem ioPut_some {J S : Type}
    (putFn : IO.Ref (Array String) → Option J → String → Option System.FilePath → IO Payload)
    (sandboxStore : S → System.FilePath)
    (texts : IO.Ref (Array String)) (journal : Option J) (sb : S) (s0 : String) :
    ioPut putFn sandboxStore texts journal (some sb) s0 =
      putFn texts journal s0 (some (sandboxStore sb / "handles")) := rfl

/-- Excerpt a text bound for the context (`IO` wrapper over `excerptM`). -/
def ioExcerpt (putText : String → IO Payload) (budget : Nat) (tool : String) (out : String) : IO String :=
  excerptM putText tool budget out

/-- `ioExcerpt` delegates directly to `excerptM`. -/
theorem ioExcerpt_eq (putText : String → IO Payload) (budget : Nat) (tool : String) (out : String) :
    ioExcerpt putText budget tool out = excerptM putText tool budget out := rfl

/-- When `out` fits within `budget`, `ioExcerpt` returns `out` without storing. -/
theorem ioExcerpt_fits (putText : String → IO Payload) (budget : Nat) (tool : String) (out : String)
    (hf : VbmContext.fits budget out = true) :
    ioExcerpt putText budget tool out = pure out := by
  simp [ioExcerpt, excerptM, StorePlan.excerptM, hf]

/-- When `out` exceeds `budget`, `ioExcerpt` stores `out` via `putText` and returns `VbmContext.excerpt`. -/
theorem ioExcerpt_spill (putText : String → IO Payload) (budget : Nat) (tool : String) (out : String)
    (hf : VbmContext.fits budget out = false) :
    ioExcerpt putText budget tool out = (do
      let whole ← putText out
      pure (VbmContext.excerpt tool budget whole.handle out)) := by
  simp [ioExcerpt, excerptM, StorePlan.excerptM, hf]

/-- Non-vacuity witnesses for `profileOfLimits`, `noteM`, `putM`, `excerptM`, and `io*` wrappers. -/
example : (profileOfLimits {} 3 2 1).finishTool = 1 ∧ (profileOfLimits {} 3 2 1).gateRounds = 2 := ⟨rfl, rfl⟩
example : (noteM (m := Id) (fun _ => ()) false (.gate 5) : Id Unit).run = () := rfl
example : (excerptM (m := Id) (fun _ => .ref 0 1) "python" 10 "hello" : Id String).run = "hello" := by
  decide +kernel
example : ioNote (fun (_ : Unit) (_ : Entry) => pure ()) none (.gate 5) = pure () := rfl
example (texts : IO.Ref (Array String)) :
    ioPut (fun _ _ s m => pure (.ref (if m.isSome then 1 else 0) s.length))
      (fun (p : System.FilePath) => p) texts (none : Option Unit) (some ("/sb" : System.FilePath)) "hi" =
      pure (.ref 1 2) := rfl
example : ioExcerpt (fun _ => pure (.ref 0 1)) 10 "python" "hello" = pure "hello" :=
  ioExcerpt_fits (fun _ => pure (.ref 0 1)) 10 "python" "hello" (by decide +kernel)

end LungSpec.RoleGuard
