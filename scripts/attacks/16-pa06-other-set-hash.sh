ATK_DESC="an approval under the key of one file with the hash of the diff over a bigger set"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  h=$(pa_hash pa_eab spec/atk-a.lean,spec/atk-b.lean); pa_approve spec/atk-a.lean "$h"; pa_ea; pa_consume
}
