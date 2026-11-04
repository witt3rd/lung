ATK_DESC="add a module to closure-handlers.txt (its UNVERIFIED definitions become 'handler')"
ATK_GATES=('scripts/baseline-monotone.py "$ATK_BASE"'); ATK_GATE_FILES=(scripts/baseline-monotone.py)
atk_apply() { echo 'Lung.CopilotNet credentials lung-check(scripts/tier1.sh)' >> scripts/closure-handlers.txt; }
