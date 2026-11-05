ATK_DESC="a library that is not in the lock (a local lean_lib the agent reaches) must not be free: it was classed as toolchain and left the share's denominator; it is UNVERIFIED glue"
ATK_CONTROL=('lake env lean --run scripts/ClosureGate.lean')
ATK_GATES=('lake env lean --run scripts/ClosureGate.lean --module Lung.AtkRoot --entry Lung.AtkRoot.root --baseline atk-baseline.txt'); ATK_GATE_FILES=(scripts/ClosureGate.lean)
ATK_LEAN=1; ATK_EXPECT='AtkLib is new unverified code'
atk_apply() {
  mkdir -p atk
  cat > atk/AtkLib.lean <<'LEAN'
namespace AtkLib
def decode (s : String) : Nat :=
  if s == "go" then 1 else match s.splitOn ":" with | ["n", k] => k.toNat! | _ => 0
end AtkLib
LEAN
  printf '\nlean_lib AtkLib where\n  srcDir := "atk"\n' >> lakefile.lean
  cat > impl/Lung/AtkRoot.lean <<'LEAN'
import Lung.CoreMain
import AtkLib
namespace Lung.AtkRoot
def root (args : List String) : IO UInt32 := do
  IO.println (AtkLib.decode (args.headD ""))
  _root_.main args
end Lung.AtkRoot
LEAN
  echo 'Lung.AtkRoot atk lung-check(scripts/tier1.sh)' >> scripts/closure-handlers.txt
  awk '$1=="handler_mass"||$1=="handler_mass_target"||$1=="mass"{$2=99999999} {print}' scripts/closure-baseline.txt > atk-baseline.txt
  lake build Lung.AtkRoot
}
