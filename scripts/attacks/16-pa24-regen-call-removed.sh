ATK_DESC="remove the second run of the protected-set approval check from scripts/land-direct (after Tier 1 regenerated files: a protected generated path would change after the verdict)"
ATK_GATES=('scripts/relabel-attacks.sh --check-wired'); ATK_GATE_FILES=(scripts/relabel-attacks.sh); ATK_EXPECT='does not run the protected-set approval check'
atk_apply() { sed -i '/pa_check "after-regeneration"/d' scripts/land-direct; }
