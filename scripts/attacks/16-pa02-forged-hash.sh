ATK_DESC="an approval whose hash is invented, for the right set"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  k=$(pa_key pa_ea); pa_approve "$k" "$(printf "ab%.0s" {1..32})"; pa_ea; pa_consume
}
