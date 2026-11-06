ATK_DESC="an approval record that names the approvals file itself"
. "$ATK_DIR/pa-lib.sh"; pa_std
ATK_EXPECT='may not name the approvals file'
atk_apply() {
  pa_fresh
  pa_base; pa_record scripts/protected-approvals.txt "$(printf "cd%.0s" {1..32})"
}
