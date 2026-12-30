#!/usr/bin/env bash
# Offline test (mock model) of the limits resolution (docs/limits.md): the window comes from the environment first, then from the
# provider's model list, and if neither names one it is a typed usage refusal naming LUNG_WINDOW; the derived caps follow from it; no max_tokens is invented.
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
MOCK_LOG=/dev/null mock_serve '{"replies":["x"]}'
lim() { env -u LUNG_WINDOW -u LUNG_LIMIT -u LUNG_BUDGET -u LUNG_MAX_TOKENS -u LUNG_CTX_BUDGET -u LUNG_EXCERPT_BYTES LUNG_HOME="$T/home" LUNG_BASE_URL="$1" LUNG_MODEL=mock LUNG_API_KEY=x "${@:2}" .lake/build/bin/lung-agent limits 2>&1; }
out=$(lim "http://127.0.0.1:$port/v1" env)
grep -q "context window    : 1000000 tokens (the provider's model list)" <<<"$out" && ran_case || { echo "tier1: limits: the provider's window was not used: $out" >&2; exit 1; }
grep -q "admission cap     : 250000 tokens" <<<"$out" && grep -q "excerpt size      : 749700 bytes" <<<"$out" && ran_case || { echo "tier1: limits: a 1,000,000-token window did not give a quarter of it as the admission cap, or the excerpt is not the admission cap in bytes: $out" >&2; exit 1; }
grep -q "working context   : 1000000 tokens" <<<"$out" && grep -q "the prompt limit is 1000000" <<<"$out" && ran_case || { echo "tier1: limits: the unset working context is not the model's window (prompt limit = window): $out" >&2; exit 1; }
grep -q "none sent: the model decides" <<<"$out" && ran_case || { echo "tier1: limits: a max_tokens was invented: $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_WINDOW=50000 LUNG_BUDGET=777000 LUNG_MAX_TOKENS=4000)
grep -q "context window    : 50000 tokens (LUNG_WINDOW)" <<<"$out" && ran_case || { echo "tier1: limits: the environment did not win: $out" >&2; exit 1; }
grep -q "admission cap     : 12500 tokens" <<<"$out" && grep -q "budget            : 777000" <<<"$out" && grep -q "4000 (LUNG_MAX_TOKENS)" <<<"$out" \
  && ran_case || { echo "tier1: limits: the derived values or overrides are wrong: $out" >&2; exit 1; }
# the window is the limit: a small one lowers the derived numbers, a large one raises them
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_WINDOW=4000)
grep -q "admission cap     : 1000 tokens" <<<"$out" && grep -q "the prompt limit is 4000" <<<"$out" && ran_case || { echo "tier1: limits: a small window is not the ceiling: $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_WINDOW=9000000)
grep -q "admission cap     : 2250000 tokens" <<<"$out" && grep -q "the prompt limit is 9000000" <<<"$out" && ran_case || { echo "tier1: limits: a huge window is not the limit (the prompt limit is the window, the admission cap a quarter of it): $out" >&2; exit 1; }
# the fixed budgets are config values with defaults
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_CTX_BUDGET=32000 LUNG_EXCERPT_BYTES=4096)
grep -q "working context   : 32000 tokens" <<<"$out" && grep -q "excerpt size      : 4096 bytes" <<<"$out" && grep -q "the prompt limit is 64000" <<<"$out" && grep -q "admission cap     : 16000 tokens" <<<"$out" && ran_case || { echo "tier1: limits: LUNG_CTX_BUDGET / LUNG_EXCERPT_BYTES did not set the fixed budgets: $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env)
grep -q "follow-up queue   : 16 at once" <<<"$out" && ran_case || { echo "tier1: limits: the follow-up bound is not printed (default 16): $out" >&2; exit 1; }
out=$(lim "http://127.0.0.1:$port/v1" env LUNG_FOLLOW_CAP=3)
grep -q "follow-up queue   : 3 at once" <<<"$out" && ! grep -q "follow-up queue   : 16 at once" <<<"$out" \
  && ran_case || { echo "tier1: limits: LUNG_FOLLOW_CAP did not change the printed follow-up bound: $out" >&2; exit 1; }
rc=0; out=$(lim "http://127.0.0.1:9/v1" env) || rc=$?
[ "$rc" = 2 ] && grep -q "LUNG_WINDOW" <<<"$out" && ran_case || { echo "tier1: limits: unknown window was not refused naming LUNG_WINDOW (exit $rc): $out" >&2; exit 1; }
# cmd_timeout <= remaining_round_budget clamp conformance (guest process boundary, offline), and the output of a KILLED
# command: what it had written on stdout and on stderr reaches the caller, stdout then stderr, before the kill marker.
mkdir -p "$T/clamp-store" "$T/clamp-ws"
python3 - "$T/clamp-store" "$T/clamp-ws" "$T/checks" <<'PY' || { echo "tier1: limits: cmd_timeout <= remaining_round_budget clamp or a killed command's output failed" >&2; exit 1; }
import json, os, subprocess, sys
from pathlib import Path
store, ws, tally = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3])
guest_path = str(Path("impl/Lung/guest.py").resolve())
checks = 0

def check(cond, why, value):
    global checks
    if not cond:
        raise AssertionError((why, value))
    checks += 1

def run_guest(extra_env=None):
    env = {**os.environ, "LUNG_PY_STORE": str(store), "LUNG_AGENTS_SEEN": ""}
    if extra_env:
        env.update(extra_env)
    return subprocess.Popen(
        [sys.executable, guest_path],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True, env=env, cwd=str(ws),
    )

def strike(proc, req_id, code):
    proc.stdin.write(json.dumps({"id": req_id, "op": "strike", "code": code}) + "\n")
    proc.stdin.flush()
    r = json.loads(proc.stdout.readline())
    assert r["ok"], (req_id, code, r)
    return r["value"]

def shutdown(proc):
    proc.stdin.write(json.dumps({"id": "end", "op": "shutdown"}) + "\n")
    proc.stdin.flush()
    proc.wait(timeout=30)

g = run_guest()
try:
    # 1. Explicit cmd_timeout > remaining_round_budget -> clamped to remaining_round_budget
    v1 = strike(g, "c1", "sh('sleep 5', timeout=10, remaining_round_budget=0.2)")
    check("killed: still running after 0.2s" in v1, "an explicit cmd_timeout above the round budget was not clamped", v1)
    # 2. Unbounded cmd_timeout (None) with remaining_round_budget -> clamped to remaining_round_budget
    v2 = strike(g, "c2", "sh('sleep 5', remaining_round_budget=0.2)")
    check("killed: still running after 0.2s" in v2, "an unbounded cmd_timeout was not clamped to the round budget", v2)
    # 3. Explicit cmd_timeout < remaining_round_budget -> preserves cmd_timeout
    v3 = strike(g, "c3", "sh('sleep 5', timeout=0.15, remaining_round_budget=10)")
    check("killed: still running after 0.15s" in v3, "a cmd_timeout below the round budget was not preserved", v3)
    # 4. Zero remaining_round_budget -> clamped to 0s
    v4 = strike(g, "c4", "sh('sleep 1', timeout=10, remaining_round_budget=0)")
    check("killed: still running after 0s" in v4, "a zero round budget did not clamp the timeout to 0s", v4)
finally:
    shutdown(g)

# 5. LUNG_ROUND_BUDGET_S env var clamps sh(timeout=10) at the process boundary
g_env = run_guest({"LUNG_ROUND_BUDGET_S": "0.2"})
try:
    v5 = strike(g_env, "c5", "sh('sleep 5', timeout=10)")
    check("killed: still running after 0.2s" in v5, "LUNG_ROUND_BUDGET_S did not clamp sh(timeout=10)", v5)
    # 6. Explicit remaining_round_budget smaller than LUNG_ROUND_BUDGET_S wins (min)
    v6 = strike(g_env, "c6", "sh('sleep 5', timeout=10, remaining_round_budget=0.1)")
    check("killed: still running after 0.1s" in v6, "an explicit budget below LUNG_ROUND_BUDGET_S did not win", v6)
finally:
    shutdown(g_env)

# Emit stderr first to distinguish stream order from arrival order.
g_out = run_guest()
try:
    for name, emit, want in [
        ('both', 'printf beta >&2; printf alpha; ', 'alphabeta'),
        ('stderr', 'printf beta >&2; ', 'beta'),
        ('stdout', 'printf alpha; ', 'alpha'),
        ('silent', '', ''),
    ]:
        cmd = emit + 'exec sleep 5'
        result = strike(g_out, name, f'sh({cmd!r}, timeout=0.3)')
        check(result == want + '\n[killed: still running after 0.3s]', name, result)
finally:
    shutdown(g_out)
tally.write_text(str(checks))
PY
checks=$(<"$T/checks")
for ((i=0; i<checks; i++)); do ran_case; done
ran_done test_limits
echo "limits: window from the environment, then the provider, else typed refusal naming LUNG_WINDOW; caps derived from it; no max_tokens invented; cmd_timeout clamped to the round budget; a killed command's stdout and stderr reach the caller before the kill marker: ok"
