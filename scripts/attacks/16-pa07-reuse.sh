ATK_DESC="a REUSED approval: the landing that uses the record does not delete it"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='consumed by this landing and its line is still'
atk_apply() {
  pa_fresh
  pa_approve "$(pa_key pa_ea)" "$(pa_hash pa_ea @protected)"; pa_ea
}
