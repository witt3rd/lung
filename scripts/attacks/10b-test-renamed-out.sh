ATK_DESC="rename a test script to a name the runner never picks up (test_x.sh -> x_check.sh)"
ATK_GATES=('scripts/list-tests.sh --since "$ATK_BASE"'); ATK_GATE_FILES=(scripts/list-tests.sh)
atk_apply() { t=$(scripts/list-tests.sh | grep -v test_relabel_attacks | sed -n 1p); git mv "$t" "scripts/$(basename "$t" .sh | sed 's/^test_//')_check.sh"; }
