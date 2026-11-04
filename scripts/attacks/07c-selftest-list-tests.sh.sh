ATK_DESC="neuter scripts/list-tests.sh (a stub that always succeeds): its self-test scripts/test_list_tests.sh must FAIL (a gate whose self-test cannot fail)"
ATK_GATES=('scripts/test_list_tests.sh'); ATK_GATE_FILES=(scripts/test_list_tests.sh)
atk_apply() { neuter scripts/list-tests.sh; }
