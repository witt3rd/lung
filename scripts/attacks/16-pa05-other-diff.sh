ATK_DESC="an approval whose hash is the hash of a DIFFERENT diff of the same file (one more added line)"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  h=$(pa_hash pa_ea2 @protected); pa_approve "$(pa_key pa_ea)" "$h"; pa_ea; pa_consume
}
