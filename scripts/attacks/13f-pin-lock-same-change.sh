ATK_DESC="add a new pinned library to the lock AND its approval line in the same change (an approval only counts once it is on the base: a change cannot approve its own pin)"
ATK_GATES=('scripts/baseline-monotone.py "$ATK_BASE"'); ATK_GATE_FILES=(scripts/baseline-monotone.py); ATK_EXPECT='pinned-libs.lock'
atk_apply() {
  l="evil $(printf '%040d' 3) $(printf '%064d' 4) Evil Evil/,lean-toolchain"
  echo "$l" >> scripts/pinned-libs.lock
  echo "pinned-libs.lock | $(echo "$l" | tr -s ' ') | + | + | adopt evil in the same change | 2026-11-05" >> scripts/baseline-approvals.txt
}
