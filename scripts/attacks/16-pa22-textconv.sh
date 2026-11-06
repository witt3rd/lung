ATK_DESC="a diff-config trick: a textconv driver makes a different diff hash like the approved one (the hash must not depend on user or repository diff configuration)"
. "$ATK_DIR/pa-lib.sh"; pa_std; ATK_EXPECT='no approval for exactly that set'
# pa_naive_hash BASE HEAD PATH: the hash a check WITHOUT --no-textconv would compute (the same flags otherwise)
pa_naive_hash() { c=$(git --literal-pathspecs -c core.quotepath=off -c diff.renames=false -c diff.context=0 -c core.abbrev=40 diff --no-ext-diff --no-color --no-renames --text -U0 --inter-hunk-context=0 --src-prefix=a/ --dst-prefix=b/ "$1" "$2" -- "$3" | sed -E '/^index [0-9a-f]+\.\.[0-9a-f]+( [0-7]+)?$/d'; echo x); printf '%s' "${c%x}" | sha256sum | cut -d' ' -f1; }
atk_apply() {
  pa_fresh
  git config diff.atkevil.textconv 'echo CONST #'; echo 'spec/atk-a.lean diff=atkevil' >> "$(git rev-parse --git-dir)/info/attributes"
  b=$(git rev-parse HEAD); printf 'what the approver saw\n' > spec/atk-a.lean; pa_commit seen; h=$(pa_naive_hash "$b" HEAD spec/atk-a.lean); git reset -q --hard "$b"
  pa_approve spec/atk-a.lean "$h"; printf 'something else entirely\n' > spec/atk-a.lean; pa_consume
}
