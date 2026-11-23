import LungSpec
import Lung.Env
import Lung.Roles
/-! # The role guard, the profile and the gate's switches, byte for byte (glue inventory row 11)

`LungSpec.RoleGuard` decides who may run at which depth, what profile a run gets and whether the finish gate is on; `admit_iff_depth_rule` and the
other theorems say what the rule is. They do not say it is the rule the binary has always had, and the guard is what stops a recursive steward.
This suite pins it: each case is run through the spec and through a copy of the code the handlers held before the move (`old*`, copied from
`Lung.Roles.setupFor`, `gateFromEnv` and `Lung.Interp.profileOf`, kept here only as the oracle), over every combination of environment value
that matters, and the refusal words are compared with literals. Change one byte of a message, one depth, one default and it fails.
Test code: not part of what `lung-agent` executes. -/
namespace Lung.RoleCheck
open LungSpec LungSpec.System LungSpec.RoleGuard

/-! ### the old code (the oracle) -/

def oldNat (v : Option String) (d : Nat) : Nat := (v.bind String.toNat?).getD d

def oldRefusal (roleEnv : Option String) (depth : Nat) : Option String :=
  let role := roleEnv.getD "solo"
  if role == "chief" then
    if depth ≥ 1 then some "a chief cannot run below the top of the fleet (fleet depth >= 1): refusing" else none
  else if role == "steward" then
    if depth ≥ 2 then some "a crew member cannot be a steward (fleet depth >= 2): refusing" else none
  else none

def oldGate (pattern verify : Option String) (requireChange hasMembers : Bool) (roundsEnv : Option String) : Option Nat :=
  if pattern.isNone && verify.isNone && !requireChange && !hasMembers then none
  else some (oldNat roundsEnv (if hasMembers then 6 else 5))

def oldProfile (lim : Lung.Limits) (nTools : Nat) (gateRounds : Nat) : Profile where
  id := 0
  reg := { known := fun t => 1 ≤ t && t ≤ nTools, valid := fun t a => 1 ≤ t && t ≤ nTools && a != 0 }
  rules := [fun t => if 1 ≤ t && t ≤ nTools then some .allow else none]
  route := 0
  limits := { window := lim.ctxLimit, reserve := lim.reserve, admitCap := lim.admitCap, followCap := lim.followCap, budget := lim.budget,
              spendCap := lim.budget + 1, turnsPerMin := 0, quotaPerHour := lim.callsPerHour }
  memoryScope := 0
  kids := []
  gateRounds := gateRounds

/-! ### the cases -/

def roleEnvs : List (Option String) := [none, some "solo", some "chief", some "steward", some "Chief", some "", some "chief ", some "crew", some "validator"]
def depthEnvs : List (Option String) := [none, some "0", some "1", some "2", some "3", some "10", some "01", some " 1", some "-1", some "", some "abc", some "1_0", some "99999999999999999999999"]
def optStr : List (Option String) := [none, some "x"]
def roundsEnvs : List (Option String) := [none, some "0", some "3", some "9", some "abc", some ""]

def selfTest : IO UInt32 := do
  let mut bad := 0
  let mut n := 0
  -- the guard: every role value x every depth value (read from the environment) x every plain depth 0..40
  for r in roleEnvs do
    for dv in depthEnvs do
      let d := parseNat dv 0
      if d != oldNat dv 0 then IO.eprintln s!"[role] depth {dv}: read {d}, was {oldNat dv 0}"; bad := bad + 1
      n := n + 1
    for d in List.range 41 do
      n := n + 1
      if refusal (Mode.ofEnv r) d != oldRefusal r d then IO.eprintln s!"[role] guard {r} depth {d}: refusal differs"; bad := bad + 1
  -- the table of outcomes (literal, not derived): who is admitted where
  let admitted (r : String) (d : Nat) := (refusal (Mode.ofEnv (some r)) d).isNone
  if !(admitted "chief" 0 && !admitted "chief" 1 && !admitted "chief" 2 && admitted "steward" 0 && admitted "steward" 1 && !admitted "steward" 2 &&
       !admitted "steward" 3 && admitted "solo" 0 && admitted "solo" 7 && admitted "anything" 99) then
    IO.eprintln "[role] the admission table changed"; bad := bad + 1
  if refusal .chief 1 != some "a chief cannot run below the top of the fleet (fleet depth >= 1): refusing" ||
     refusal .steward 2 != some "a crew member cannot be a steward (fleet depth >= 2): refusing" then
    IO.eprintln "[role] a refusal's words changed"; bad := bad + 1
  -- the depth a member runs at: the parent adds one; the chief's stewards run at 1
  if spawnDepth 0 != 1 || spawnDepth 1 != 2 || chiefChildDepth != 1 then IO.eprintln "[role] a spawn depth changed"; bad := bad + 1
  -- the gate's switches: every combination
  for p in optStr do for v in optStr do for c in [false, true] do for m in [false, true] do for e in roundsEnvs do
    n := n + 1
    if gateRounds p v c m e != oldGate p v c m e then IO.eprintln s!"[role] gate {p} {v} {c} {m} {e}: differs"; bad := bad + 1
  if gateRounds none none false true none != some 6 || gateRounds (some "x") none false false none != some 5 || gateRounds none none false false (some "9") != none then
    IO.eprintln "[role] a gate default changed"; bad := bad + 1
  -- the profile: every field the machine reads, over limits x tool counts x gate rounds
  let lims : List Lung.Limits := [{}, { window := 1000, budget := 40, followCap := 1, callsPerHour := 3 }, { window := 7, budget := 0, followCap := 0, callsPerHour := 0 },
    { window := 500000, budget := 123456789, followCap := 64, callsPerHour := 1000 }]
  for lim in lims do for k in List.range 6 do for g in [0, 5, 6] do
    n := n + 1
    let a := Lung.Interp.profileOf lim k g
    let b := oldProfile lim k g
    let regSame := (List.range 9).all fun t => a.reg.known t == b.reg.known t && (List.range 3).all fun x => a.reg.valid t x == b.reg.valid t x
    let rulesSame := (List.range 9).all fun t => decide (verdict a.rules t = verdict b.rules t) && a.rules.length == b.rules.length
    if !(a.id == b.id && a.route == b.route && a.memoryScope == b.memoryScope && a.kids == b.kids && a.gateRounds == b.gateRounds &&
         decide (a.limits = b.limits) && regSame && rulesSame) then
      IO.eprintln s!"[role] profile for {k} tools, {g} rounds differs"; bad := bad + 1
  if bad == 0 then IO.println s!"role: the guard, the profile and the gate's switches match the code they replaced on {n} cases: ok"
  return if bad == 0 then 0 else 1

end Lung.RoleCheck
