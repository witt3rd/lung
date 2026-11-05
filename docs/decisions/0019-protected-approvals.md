# 0019 Protected-set approvals: a landing that touches a protected path needs a one-time approval of its exact diff

Status: built on branch `fm/lung-protected-approvals`, NOT landed (a protected change: the lander and the gate files; main's `land`). Ported from vbm-land (branch `fm/protected-approvals`, commit fcd8170, main's ruling: land it as v0.4.0, a new gate class).
**Replace by the vendored lander (vbm-land) after 2026-12-02.** Lung does not vendor vbm-land yet (its own `scripts/land-direct` is shared by every lane); until then this is a port, about 140 lines of bash beside `scripts/gate-diff-improving.sh`.

## In plain words
Telling a worker "do not land protected changes" does not hold: a worker that misreads "resume" or "continue" lands one (it happened four times). With this rule `scripts/land-direct` refuses (exit 12, nothing pushed) any landing whose net diff touches a path of
the protected set, unless **main's branch already holds a one-time line** in the NEW file `scripts/protected-approvals.txt` (not `scripts/baseline-approvals.txt`, which keeps its own format):

    FILE-SET | sha256 of the exact net diff over exactly that set | reason | YYYY-MM-DD

FILE-SET is the touched protected paths, plain, sorted (C locale), unique, comma-joined. The line is read from the base, never from the change; it lands alone (one line, its own commit and landing, announced to main first); it is good for 7 days; the landing that uses it deletes it.
`scripts/protected-approvals.sh --print-hash @protected [<base> [<head>]]` prints the hash and the record to write. A worker that misreads a message therefore stops at the lander: no line on main, no landing.

## The rule (scripts/protected-approvals.sh; run by scripts/land-direct twice: after the rebase, and again after Tier 1 regenerated files)
- The set: `scripts/protected-paths.txt` on the base (entries read by `scripts/protected-set.sh`: exact, directory, pattern) UNITED with the list in the change, plus the lander's own files (`scripts/land-direct`, `land-queue`, `action-lander`, `relabel-attacks.sh`, `attacks/`, the check itself, the list). Editing the list needs its own approval. An empty, unreadable or malformed list on the base refuses everything (fail closed).
- The diff is the net diff `git diff --name-only -z --no-renames`: a rename, a mode change, a symlink, a submodule are paths of the diff (both sides of a move); net-zero changes need nothing. A path no record can name (a space, a newline) in a protected change is refused.
- The record is exact: set and hash must equal the touched set and the canonical diff over exactly it (fixed flags, no user configuration, no textconv, literal pathspecs). A subset, a superset, another diff or another key approves nothing. A record in `scripts/baseline-approvals.txt` approves nothing.
- Stale (older than 7 days), future-dated, malformed, non-canonical records are refused; a record that names the approvals file is refused; the approvals file must stay a regular, non-executable file (deleting it would switch the rule off). A record removed without being used is refused (withdraw by the trailer `Approval-Withdrawn: FILE-SET <12+ hex of the hash>`, alone).
- Opt-in by presence: the rule is on while `scripts/protected-approvals.txt` is on the base. The landing that adds the file turns it on.

## Stated limits (main's ruling)
- **R1.** The rule stops the MISREAD (one landing, no line on main): the failure we actually had four times. A deliberate self-approval in two landings (write a line and land it, then land the change) is stopped only by the announcement to main and the **interim rule: approval lines land only by main, after main's 'land'.** Nobody else adds a line to `scripts/protected-approvals.txt`. Every approval commit is announced to main with the hash and the full diff before the change lands.
- **R2.** A revert of a protected change needs the approval too. On a red main the approval landing and the revert are blocked-red: the operator sets `LAND_FIX_FOR_RED=1` for both (`scripts/red-check`, `fix(ci):` / `revert` subjects pass it).
- **R3.** vbm-land's own `land.conf` stays off for now (each of its landings would need a pair); revisit after the lung cliff.

## The attacks (scripts/attacks/16-pa*.sh: 31 attack files for the 27 numbered attacks (some have variants), each must be refused by the proposed tree's check; attack 28 is a control in scripts/test_protected_approvals.sh)
1 misread message lands a protected change (no line on main); 2 forged line (invented hash); 3 line for a subset of the touched paths; 4 for a superset (even with this diff's hash); 5 hash of a different diff of the same file; 6 hash of another set under the key of one file;
7 reused approval (the landing keeps the line); 8 self-approval in the same landing (two commits; also netting to zero in the file); 9 approval and change in one commit (also: an approval commit that touches another file, undone by a later commit);
10 quiet removal of a fresh line, deleting the approvals file; 11 stale line; 12 non-canonical key; 13 a line naming the approvals file; 14 removing an entry from the list; 15 adding an entry and editing the file under it with an approval for the list edit only; 16 an empty list on the base;
17 a change that empties the list; 18 rename out of the set; 19 mode change; 20 the protected directory replaced by a symlink; 21 a submodule at a protected name; 22 a diff-config trick (textconv) making a different diff hash like the approved one; 23 editing the lander or the hooks (lung has no land.conf: these files are the configuration);
24 removing the second run of the check (after regeneration) from the lander; 25 the judge crashing part-way (fails closed); 26 a record in the other approvals file; 27 an unnameable path; 28 net-zero change: touches nothing, passes (a control, not an attack).
`scripts/test_protected_approvals.sh` holds the controls (the honest sequence passes), further refusals, and 19 MUTANTS: each guard stubbed in a copy of the check, in a small tree, and the suite run on the attack that guard stops: it must pass that attack (the suite fails). `scripts/test_relabel_attacks.sh` runs every attack on the real tree and with each gate sabotaged (replaced by a stub that cannot fail).

## Rollout
Land as a protected change by main's 'land' (the landing that adds the file is judged by the relabel-attack suite; it turns the rule on). From then on every protected landing needs a pair: the approval line (landed by main) and the change.

## Admission statements (test discipline: no new test without one)
- **The 31 relabel attacks (`scripts/attacks/16-pa*.sh`)**: gate attacks, which stay whenever a gate changes. Each catches a way a protected landing gets through with the check stubbed or weakened, which nothing else catches. The oracle is main's recorded list of 28 attacks (vbm-land `attack-list.md`) run against real git, not the author's own assumption.
- **`scripts/test_protected_approvals.sh`, mutants (19)**: crash mutants of a gate, which stay. Each stubs one guard in a copy of the check and requires its attack to get through, so an attack that nothing stops is found. The oracle is the real relabel runner on real git.
- **`scripts/test_protected_approvals.sh`, controls and extra refusals**: they catch a check that refuses honest landings (the pair, a rename, a list edit, a withdrawal, net-zero) or misses refusals the 28 attacks leave open (bad keys, symlinked or executable approvals file, newline in a path, no list, unrebased head). Oracle: real git, the real `protected-set.sh`. The expected verdicts for the controls are the rule as main stated it, so this part leans on the author's reading; it is the first candidate to delete if a vendored lander (vbm-land) carries the same cases.
- **`scripts/test_land_direct.sh`, the approval-pair, reuse and after-regeneration cases**: they catch the lander not calling the check at the right places, or exiting differently. Oracle: the real `land-direct` against a real bare remote. The Tier 1 command is a stand-in, as the rest of this test already has it.
- No property here is proved by a theorem, so no test is deleted.
- Evidence kinds: gate attacks (31 files), crash mutants (19), boundary checks (real git and a real remote through the lander), recorded cases (main's 28-attack list). No proof.
