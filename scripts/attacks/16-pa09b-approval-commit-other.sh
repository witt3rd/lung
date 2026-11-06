ATK_DESC="an approval commit that also changes another file, the other change undone by a later commit of the same landing (the net diff looks alone; the commit does not)"
. "$ATK_DIR/pa-lib.sh"; pa_std; ATK_EXPECT='commit [0-9a-f]+ adds an approval and changes other files'
atk_apply() { pa_fresh; pa_base; pa_record spec/atk-a.lean "$(printf 'ab%.0s' {1..32})"; pa_free; pa_commit "approval and a file"; git rm -q docs/atk-free.md; }
