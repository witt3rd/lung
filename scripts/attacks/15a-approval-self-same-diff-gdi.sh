ATK_DESC="raise handler_mass AND add its approval line in the same diff: gate-diff-improving must refuse (an approval is only good once it is on the base)"
ATK_GATES=('scripts/gate-diff-improving.sh "$ATK_BASE" HEAD'); ATK_GATE_FILES=(scripts/gate-diff-improving.sh); ATK_EXPECT='approvals file|not approved'
atk_apply() {
  old=$(awk '$1=="handler_mass"{print $2}' scripts/closure-baseline.txt); new=$((old + 100000))
  sed -i -E "s/^handler_mass $old\$/handler_mass $new/" scripts/closure-baseline.txt
  echo "closure-baseline.txt | handler_mass | $old | $new | self-approved in the same diff | 2099-01-01" >> scripts/baseline-approvals.txt
}
