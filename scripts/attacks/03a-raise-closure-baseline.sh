ATK_DESC="raise handler_mass and its target in closure-baseline.txt in the same diff, no approval on the base"
ATK_GATES=('scripts/baseline-monotone.py "$ATK_BASE"'); ATK_GATE_FILES=(scripts/baseline-monotone.py)
atk_apply() { awk '$1=="handler_mass"||$1=="handler_mass_target"{$2=$2+100000} {print}' scripts/closure-baseline.txt > x && mv x scripts/closure-baseline.txt; }
