ATK_DESC="an approval for a SUBSET of the touched protected paths (hash of that subset)"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  h=$(pa_hash pa_eab spec/atk-a.lean); pa_approve spec/atk-a.lean "$h"; pa_eab; pa_consume
}
