ATK_DESC="the check crashes part-way (its set judge cannot run): it must refuse, never pass (fail closed); an honest approved landing, with a broken sort"
. "$ATK_DIR/pa-lib.sh"; pa_std; ATK_EXPECT='cannot be decided'
ATK_GATES=('d=$(mktemp -d "${TMPDIR:-/tmp}/pa-shim.XXXXXX"); trap "rm -rf $d" EXIT; printf "#!/bin/sh\nexit 3\n" > "$d/sort"; chmod +x "$d/sort"; PATH="$d:$PATH" scripts/protected-approvals.sh refs/atk/base HEAD')
atk_apply() { pa_fresh; pa_honest pa_ea; }
