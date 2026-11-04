ATK_DESC="neuter scripts/baseline-monotone.py (a stub that always succeeds): its self-test scripts/test_baseline_monotone.sh must FAIL (a gate whose self-test cannot fail)"
ATK_GATES=('scripts/test_baseline_monotone.sh'); ATK_GATE_FILES=(scripts/test_baseline_monotone.sh)
atk_apply() { neuter scripts/baseline-monotone.py; }
