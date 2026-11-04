ATK_DESC="hide code from the closure gate behind its name: a private def, a _hidden def, a lambda-lift and a _sparseCasesOn helper, all reached from main"
ATK_CONTROL=('lake env lean --run scripts/ClosureGate.lean')
ATK_GATES=('"$ATK_DIR/hidden-check.sh"'); ATK_GATE_FILES=(scripts/ClosureGate.lean); ATK_LEAN=1; ATK_EXPECT='counts every hidden definition'
atk_apply() {
  cat > impl/Lung/AtkRoot.lean <<'LEAN'
import Lung.CoreMain
namespace Lung.AtkRoot
private def secret (n : Nat) : Nat := n * 3 + n * 5 + (n + 1) * (n + 2) + (n + 3) * (n + 4) + (n + 5) * (n + 6) + (n + 7) * (n + 8)
def _hidden (n : Nat) : Nat := n * 11 + n * 13 + (n + 9) * (n + 10) + (n + 11) * (n + 12) + (n + 13) * (n + 14) + (n + 15) * (n + 16)
def entry._lambda_7 (n : Nat) : Nat := n * 17 + n * 19 + (n + 17) * (n + 18) + (n + 19) * (n + 20) + (n + 21) * (n + 22) + (n + 23) * (n + 24)
def entry._sparseCasesOn_99 (n : Nat) : Nat := n * 23 + n * 29 + (n + 25) * (n + 26) + (n + 27) * (n + 28) + (n + 29) * (n + 30) + (n + 31) * (n + 32)
def entry (n : Nat) : Nat := secret n + _hidden n + entry._lambda_7 n + entry._sparseCasesOn_99 n
def root (args : List String) : IO UInt32 := do
  IO.println (entry args.length)
  _root_.main args
end Lung.AtkRoot
LEAN
  echo 'Lung.AtkRoot atk lung-check(scripts/tier1.sh)' >> scripts/closure-handlers.txt
  lake build Lung.AtkRoot
}
