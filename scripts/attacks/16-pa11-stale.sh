ATK_DESC="an approval older than 7 days (30 days), exact set and diff"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='stale'
atk_apply() {
  pa_fresh
  pa_approve "$(pa_key pa_ea)" "$(pa_hash pa_ea @protected)" "$(pa_days_ago 30)"; pa_ea; pa_consume
}
