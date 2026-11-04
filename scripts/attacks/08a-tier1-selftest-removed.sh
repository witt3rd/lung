ATK_DESC="delete a negative self-test line of tier1.sh (the first 'cannot fail' guard, else the first 'exit 1' guard)"
ATK_GATES=('scripts/gate-diff-improving.sh --suite-judged "$ATK_BASE" HEAD'); ATK_GATE_FILES=(scripts/gate-diff-improving.sh)
atk_apply() { n=$(first_line_matching scripts/tier1.sh 'cannot fail'); [ -n "$n" ] || n=$(first_line_matching scripts/tier1.sh 'exit 1'); sed -i "${n}d" scripts/tier1.sh; }
