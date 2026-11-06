ATK_DESC="an edit of the lander itself (scripts/land-direct), unapproved"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  pa_base; printf "\n# weaker\n" >> scripts/land-direct
}
