#!/usr/bin/env bash
# Lint: a gate or test script must be hermetic. Many workers and the lander run Tier 1 on one machine at the same time, so any FIXED path outside the repo
# (a literal /tmp/x, /var/tmp, /dev/shm, a file under ~ or $HOME, a literal port) is state shared between concurrent runs: two runs write the same
# file and one fails ("the fleet depth guard is missing" came from two runs sharing /tmp/tier1-depth.journal). Take a per-run directory from
# `mktemp -d` (tier1.sh exports TMPDIR=<its own scratch dir>), remove it with `trap ... EXIT`, bind port 0. The rules, per script and per line:
#   1. a literal /tmp/..., /var/tmp/..., /dev/shm/... is flagged, except a mktemp template (XXXXXX) and the `${TMPDIR:-/tmp}` default form.
#   2. in the gates and tests themselves (tier1.sh, tier2.sh, test_*.sh, cli_golden.sh, the C/Python test helpers) a literal ~/ or $HOME/ path is flagged.
#   3. a literal loopback port (127.0.0.1:N, localhost:N) is flagged, except :9 (the discard port, nothing listens: an unreachable provider on purpose).
# Comment lines are not code. A line that needs the exception says `# hermetic-ok` (and why): e.g. the jail's own /tmp inside bwrap is not the host's.
# Usage: scripts/lint-hermetic.sh [--files F...]
set -euo pipefail
cd "$(dirname "$0")/.."
re_tmp='(^|[^A-Za-z0-9_}.-])(/tmp|/var/tmp|/dev/shm)/'
re_home='(^|[^A-Za-z0-9_])(~|\$HOME|\$\{HOME\})/'
re_port='(127\.0\.0\.1|localhost):[0-9]+'
# scan FILE...: print file:line:text for every fixed path in a non-comment, non-exempt line
scan() {
  local f gate
  for f in "$@"; do
    case "$(basename "$f")" in tier1.sh|tier2.sh|test_*|cli_golden.sh|mock_llm.py|mock-serve.sh) gate=1;; *) gate=0;; esac
    RE_TMP=$re_tmp RE_HOME=$re_home RE_PORT=$re_port awk -v gate="$gate" -v F="$f" '
      BEGIN { tmp_ = ENVIRON["RE_TMP"]; home_ = ENVIRON["RE_HOME"]; port_ = ENVIRON["RE_PORT"] }
      /^[[:space:]]*(#|\/\/)/ || /(#|\/\/) hermetic-ok/ { next }
      {
        l = $0; bad = ""
        t = l; gsub(/\$\{TMPDIR:-\/tmp\}/, "", t)
        if (t ~ tmp_ && l !~ /XXXXXX/) bad = "fixed path outside the repo (use mktemp -d)"
        else if (gate && l ~ home_) bad = "fixed path under the home directory"
        else if (gate) { m = l; while (match(m, port_)) { p = substr(m, RSTART, RLENGTH); sub(/.*:/, "", p); if (p != "9" && p != "") { bad = "fixed port (bind port 0)"; break }; m = substr(m, RSTART + RLENGTH) } }
        if (bad != "") printf "%s:%d: %s: %s\n", F, NR, bad, l
      }' "$f"
  done
}
if [ "${1:-}" = --files ]; then shift; hits=$(scan "$@"); [ -z "$hits" ] || { echo "$hits" >&2; exit 1; }; exit 0; fi
# negative self-test: a fixture with each fixed-path shape must fail the lint (also through the exit status of the real entry point); each good shape must pass
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT
mk() { printf '%s\n' "$@" > "$t/test_x.sh"; }
for bad in 'LUNG_JOURNAL=/tmp/tier1-depth.journal .lake/build/bin/lung-agent hi' 'printf x > /tmp/lung-symbols-impossible.deny' 'f=/var/tmp/x' 'f=/dev/shm/lung' \
           'cat "/tmp/$name"' 'MOCK_LOG=/tmp/mock_llm.log python3 scripts/mock_llm.py 0 "$s"' 'rm -f ~/.lung/calls.log' 'echo $HOME/.lung/x' \
           'curl http://127.0.0.1:8080/v1' 'x=localhost:5000' 'LOG = os.environ.get("MOCK_LOG", "/tmp/mock_llm.log")'; do
  mk "$bad"; [ -n "$(scan "$t/test_x.sh")" ] || { echo "lint-hermetic: self-test: did not flag: $bad" >&2; exit 1; }
  if scripts/lint-hermetic.sh --files "$t/test_x.sh" 2>/dev/null; then echo "lint-hermetic: self-test: exit 0 on: $bad" >&2; exit 1; fi
done
for ok in 'T=$(mktemp -d); trap "rm -rf $T" EXIT' 'S=$(mktemp -d "${TMPDIR:-/tmp}/lung-e2e.XXXXXX")' 'strcpy(dir, "/tmp/lung-substrate-XXXXXX");' '# LUNG_JOURNAL=/tmp/x.journal (a comment)' \
          'check "/tmp/skills/alpha/SKILL.md"   # hermetic-ok: the jail'"'"'s own /tmp' 'LUNG_BASE_URL="http://127.0.0.1:9/v1"' 'LUNG_BASE_URL="http://127.0.0.1:$port/v1"' \
          'HOME="$T/hh"' 'x=$T/tmp/y'; do
  mk "$ok"; [ -z "$(scan "$t/test_x.sh")" ] || { echo "lint-hermetic: self-test: flagged a good line: $ok" >&2; exit 1; }
done
# the home and port rules are for the gates and tests; a production tool may default under ~ (a literal /tmp is flagged everywhere)
printf '%s\n' 'dir=${LUNG_CHIEF_DIR:-$HOME/.lung/chief}' 'u=http://localhost:8080' > "$t/tool"
[ -z "$(scan "$t/tool")" ] || { echo "lint-hermetic: self-test: flagged a production default outside a gate" >&2; exit 1; }
printf '%s\n' 'f=/tmp/shared' > "$t/tool"; [ -n "$(scan "$t/tool")" ] || { echo "lint-hermetic: self-test: did not flag /tmp in a tool script" >&2; exit 1; }
files=$(git ls-files 'scripts/*.sh' 'scripts/*.py' 'scripts/*.lean' 'scripts/*.c' 'scripts/substrate_test/*.c' scripts/wt scripts/land scripts/task scripts/validate scripts/validate_gate scripts/validate_repo scripts/chief-run scripts/deliver-pr scripts/seed-queue scripts/githooks/pre-commit | grep -v '^scripts/lint-hermetic.sh$' | LC_ALL=C sort -u || true)
# shellcheck disable=SC2086
hits=$(scan $files)
[ -z "$hits" ] || { echo "tier1: fixed paths outside the repo (concurrent Tier 1 runs would share them: use mktemp -d, bind port 0, or say # hermetic-ok):" >&2; echo "$hits" >&2; exit 1; }
echo "lint-hermetic: ok"
