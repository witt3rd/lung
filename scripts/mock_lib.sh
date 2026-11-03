# Shared by the tests that run the mock model (scripts/mock_llm.py). Source it after `cd` to the repo root.
#   mock_start SCRIPT_JSON    starts a mock on a port the kernel picks (port 0), WAITS until it listens, sets $port and $srv.
# MOCK_LOG=... may prefix the call. No fixed port range (a second Tier 1 on the same machine, or a leaked server, cannot collide) and no
# `sleep` to hope the server is up: the mock writes the port it bound to $MOCK_PORT_FILE once it is listening, and we wait for that file.
mock_start() {
  local pf; pf=$(mktemp)
  : > "$pf"
  MOCK_PORT_FILE="$pf" python3 scripts/mock_llm.py 0 "$1" &
  srv=$!
  local _
  for _ in $(seq 1 200); do
    [ -s "$pf" ] && break
    kill -0 "$srv" 2>/dev/null || { echo "tier1: the mock model exited before listening" >&2; rm -f "$pf"; return 1; }
    sleep 0.05
  done
  port=$(cat "$pf"); rm -f "$pf"
  [ -n "$port" ] || { echo "tier1: the mock model did not report a port within 10 s" >&2; return 1; }
}
