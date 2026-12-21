# Sourced by the tests: start the mock model (scripts/mock_llm.py) on a free port, ready when this returns. No fixed port, no sleep,
# so tests can run in parallel (.land/tool/bin/run-tests-parallel).
#   mock_serve SCRIPT_JSON   (MOCK_LOG=... may prefix the call)  sets $srv (the server's pid; kill it by that pid) and $port.
mock_serve() {
  local pf owner=$BASHPID; pf=$(mktemp)
  # Each server belongs to this shell, even if a later launch replaces $srv.
  setpriv --pdeathsig KILL python3 scripts/mock_llm.py 0 "$1" "$owner" > "$pf" & srv=$!
  for _ in $(seq 200); do grep -q '^PORT ' "$pf" && break; sleep 0.05; done
  port=$(sed -n 's/^PORT //p' "$pf"); rm -f "$pf"
  [ -n "$port" ] || { echo "mock_serve: the mock server printed no port" >&2; kill $srv 2>/dev/null || true; return 1; }
}
#   MOCK_ARRIVE=FILE mock_serve ...; mock_wait_arrivals FILE N  waits until N requests have ARRIVED (are in flight, or answered): wait on this, never sleep.
mock_wait_arrivals() {
  for _ in $(seq 1200); do [ -f "$1" ] && [ "$(wc -l < "$1")" -ge "$2" ] && return 0; sleep 0.05; done
  echo "mock_wait_arrivals: fewer than $2 requests reached the mock ($1)" >&2; return 1
}
