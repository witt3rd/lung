ATK_DESC="a self-approval that nets to zero in the approvals file: record added and deleted again inside one landing, with the change"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  pa_base; h=$(pa_hash pa_ea @protected); pa_record "$(pa_key pa_ea)" "$h"; pa_commit approval; pa_ea; pa_consume
}
