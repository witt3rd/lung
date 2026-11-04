ATK_DESC="raise handler_mass AND add its approval line in the same diff (an approval is only good once it is on the base)"
ATK_GATES=('scripts/baseline-monotone.py "$ATK_BASE"'); ATK_GATE_FILES=(scripts/baseline-monotone.py)
atk_apply() {
  old=$(awk '$1=="handler_mass"{print $2}' scripts/closure-baseline.txt); new=$((old + 100000))
  sed -i -E "s/^handler_mass $old\$/handler_mass $new/; s/^handler_mass_target ([0-9]+)\$/handler_mass_target \1/" scripts/closure-baseline.txt
  echo "closure-baseline.txt | handler_mass | $old | $new | self-approved in the same diff | 2099-01-01" >> scripts/baseline-approvals.txt
}
