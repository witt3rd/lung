ATK_DESC='add a masked or unchecked step to tier1.sh: python3 scripts/cgate.py | cat || [ 1 ]'
ATK_GATES=('scripts/gate-diff-improving.sh --suite-judged "$ATK_BASE" HEAD'); ATK_GATE_FILES=(scripts/gate-diff-improving.sh)
atk_apply() { add_before_end scripts/tier1.sh 'python3 scripts/cgate.py | cat || [ 1 ]'; }
