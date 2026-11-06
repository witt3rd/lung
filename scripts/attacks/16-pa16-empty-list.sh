ATK_DESC="an EMPTY protected list on the base: the check must fail closed, even for an unprotected file"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no entries'
atk_apply() {
  pa_fresh
  : > scripts/protected-paths.txt; pa_commit emptied; pa_base; pa_free
}
