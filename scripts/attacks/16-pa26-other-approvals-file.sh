ATK_DESC="a valid record in scripts/baseline-approvals.txt (another file) does not approve a protected change"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='no approval for exactly that set'
atk_apply() {
  pa_fresh
  k=$(pa_key pa_ea); h=$(pa_hash pa_ea @protected); pa_record "$k" "$h" "" scripts/baseline-approvals.txt; pa_commit approval; pa_base; pa_ea; sed -i "/ | $h | /d" scripts/baseline-approvals.txt
}
