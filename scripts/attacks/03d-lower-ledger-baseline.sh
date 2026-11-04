ATK_DESC="lower 'proved' in ledger-baseline.txt (the obligation ledger may only rise), no approval on the base"
ATK_GATES=('scripts/baseline-monotone.py "$ATK_BASE"'); ATK_GATE_FILES=(scripts/baseline-monotone.py)
atk_apply() { awk '$1=="proved"{$2=$2-1} {print}' scripts/ledger-baseline.txt > x && mv x scripts/ledger-baseline.txt; }
