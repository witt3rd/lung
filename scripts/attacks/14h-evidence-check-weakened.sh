ATK_DESC="make the ran-evidence reader accept a log with no evidence line (the vacuous pass again): the shared negative test must FAIL"
ATK_GATES=('scripts/test_ran_evidence.sh'); ATK_GATE_FILES=(scripts/test_ran_evidence.sh)
atk_apply() { sed -i 's|\[ "\$seen" = 1 \] \|\| bad "\$name: it printed no|[ "$seen" = 1 ] \|\| true "$name: it printed no|' scripts/ran-evidence.sh; }
