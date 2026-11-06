ATK_DESC="a self-approval: the approval commit and the change land together (two commits, one landing)"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='adds an approval and changes other files'
atk_apply() {
  pa_fresh
  pa_base; h=$(pa_hash pa_ea @protected); pa_record "$(pa_key pa_ea)" "$h"; pa_commit approval; pa_ea
}
