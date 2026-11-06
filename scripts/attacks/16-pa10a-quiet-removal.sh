ATK_DESC="quietly removing a fresh approval line (no change uses it)"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='removed without being consumed'
atk_apply() {
  pa_fresh
  pa_approve "$(pa_key pa_eb)" "$(pa_hash pa_eb @protected)"; pa_free; pa_consume
}
