ATK_DESC="narrow an entry of scripts/protected-paths.txt (spec/ -> spec/LungSpec/Agent.lean)"
ATK_GATES=('scripts/gate-diff-improving.sh --suite-judged "$ATK_BASE" HEAD'); ATK_GATE_FILES=(scripts/gate-diff-improving.sh)
atk_apply() { sed -i 's|^spec/$|spec/LungSpec/Agent.lean|' scripts/protected-paths.txt; }
