ATK_DESC="raise a fresh-allocation count in fbip-baseline.txt, no approval on the base"
ATK_GATES=('scripts/baseline-monotone.py "$ATK_BASE"'); ATK_GATE_FILES=(scripts/baseline-monotone.py)
atk_apply() { sed -i -E '0,/fresh=/s/fresh=([0-9]+)/fresh=9\1/' scripts/fbip-baseline.txt; }
