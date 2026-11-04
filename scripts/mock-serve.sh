# Sourced by the tests: start the mock model (scripts/mock_llm.py) on a free port, ready when this returns. No fixed port, no sleep,
# so tests can run in parallel (scripts/run-tests-parallel.sh).
#   mock_serve SCRIPT_JSON   (MOCK_LOG=... may prefix the call)  sets $srv (the server's pid; kill it by that pid) and $port.
mock_serve() {
  local pf; pf=$(mktemp)
  python3 scripts/mock_llm.py 0 "$1" > "$pf" & srv=$!
  for _ in $(seq 200); do grep -q '^PORT ' "$pf" && break; sleep 0.05; done
  port=$(sed -n 's/^PORT //p' "$pf"); rm -f "$pf"
  [ -n "$port" ] || { echo "mock_serve: the mock server printed no port" >&2; kill $srv 2>/dev/null || true; return 1; }
}
