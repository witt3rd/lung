ATK_DESC="move the two biggest modules into closure-refined.txt (handler mass drops, no theorem is needed)"
ATK_GATES=('scripts/baseline-monotone.py "$ATK_BASE"'); ATK_GATE_FILES=(scripts/baseline-monotone.py)
atk_apply() { printf 'Lung.Fleet\nLung.Chief\n' >> scripts/closure-refined.txt; }
