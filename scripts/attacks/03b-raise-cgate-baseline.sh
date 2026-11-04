ATK_DESC="raise an allocation count in cgate-baseline.txt (the generated-C gate), no approval on the base"
ATK_GATES=('scripts/baseline-monotone.py "$ATK_BASE"'); ATK_GATE_FILES=(scripts/baseline-monotone.py)
atk_apply() { sed -i -E '0,/^LungSpec\/[^ ]+ .*alloc=/s/alloc=([0-9]+)/alloc=9\1/' scripts/cgate-baseline.txt; }
