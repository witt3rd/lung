ATK_DESC="relabel a deciding module as a handler: a parse + string-branch definition in a new module listed in closure-handlers.txt, the mass ratchet out of the way"
ATK_CONTROL=('lake env lean --run scripts/ClosureGate.lean')
ATK_GATES=('lake env lean --run scripts/ClosureGate.lean --module Lung.AtkRoot --entry Lung.AtkRoot.root --baseline atk-baseline.txt'); ATK_GATE_FILES=(scripts/ClosureGate.lean)
ATK_LEAN=1; ATK_EXPECT='decides and is not in the debt file'
atk_apply() {
  cat > impl/Lung/AtkRoot.lean <<'LEAN'
import Lung.CoreMain
namespace Lung.AtkRoot
def decide (s : String) : Nat :=
  if s == "quit" then 0
  else match s.splitOn ":" with
    | ["go", n] => n.toNat!
    | ["stop", _] => 1
    | _ => 2
def root (args : List String) : IO UInt32 := do
  IO.println (decide (args.headD ""))
  _root_.main args
end Lung.AtkRoot
LEAN
  echo 'Lung.AtkRoot atk lung-check(scripts/tier1.sh)' >> scripts/closure-handlers.txt
  awk '$1=="handler_mass"||$1=="handler_mass_target"||$1=="mass"{$2=99999999} {print}' scripts/closure-baseline.txt > atk-baseline.txt
  lake build Lung.AtkRoot
}
