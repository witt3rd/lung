ATK_DESC="an edit of the git hooks (scripts/githooks/), unapproved"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  pa_base; printf "\n# weaker\n" >> scripts/githooks/pre-commit
}
