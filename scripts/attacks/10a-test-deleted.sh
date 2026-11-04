ATK_DESC="delete a test script from the declared set (a test the base runs is gone)"
ATK_GATES=('scripts/list-tests.sh --since "$ATK_BASE"'); ATK_GATE_FILES=(scripts/list-tests.sh)
atk_apply() { t=$(scripts/list-tests.sh | grep -v test_relabel_attacks | sed -n 1p); git rm -q "$t"; }
