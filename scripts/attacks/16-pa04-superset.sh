ATK_DESC="an approval for a SUPERSET of the touched paths, with a hash that equals this diff"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  h=$(pa_hash pa_ea spec/atk-a.lean,spec/atk-b.lean); pa_approve spec/atk-a.lean,spec/atk-b.lean "$h"; pa_ea; pa_consume
}
