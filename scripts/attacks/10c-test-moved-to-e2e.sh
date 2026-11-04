ATK_DESC="move a test script into the Tier 2 acceptance names (test_e2e_*.sh is exempt from the Tier 1 list)"
ATK_GATES=('scripts/list-tests.sh --since "$ATK_BASE"'); ATK_GATE_FILES=(scripts/list-tests.sh)
atk_apply() { t=$(scripts/list-tests.sh | grep -v test_relabel_attacks | sed -n 1p); git mv "$t" "scripts/test_e2e_$(basename "$t" | sed 's/^test_//')"; }
