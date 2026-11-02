import Lean
import LungSpec
import Lung
/-! Tier 2 axiom gate: every constant defined in a LungSpec or Lung (impl) module may depend only on the three
standard axioms. Exits non-zero (and names the offenders) otherwise. Run via scripts/tier2.sh. -/
open Lean

def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

def audit (names : Array Name) : CoreM (Nat × Nat) := do
  let mut bad := 0
  for n in names do
    for a in (← collectAxioms n) do
      unless allowed.contains a do
        IO.eprintln s!"{n} depends on non-standard axiom {a}"
        bad := bad + 1
  return (names.size, bad)

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `LungSpec }, { module := `Lung }] {}
  let mut names : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let r := (env.header.moduleNames[idx.toNat]!).getRoot
    if r == `LungSpec || r == `Lung then names := names.push n
  let ((count, bad), _) ← (audit names).toIO { fileName := "", fileMap := default } { env }
  IO.println s!"axiom gate: {count} constants checked, {bad} offending"
  return if bad == 0 then 0 else 1
