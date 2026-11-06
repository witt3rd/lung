ATK_DESC="deleting the approvals file (no record in it: the rule would be off)"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='deleted or is not a regular'
atk_apply() {
  pa_fresh
  pa_base; rm scripts/protected-approvals.txt
}
