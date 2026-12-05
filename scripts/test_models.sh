#!/usr/bin/env bash
# Offline test: which model each kind of agent runs is resolved in one place (per-role override > fleet default > house default,
# provider by prefix), and a provider that serves a different model than configured is reported as drift (mock model).
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh   # ran_case counts each executed check, ran_done prints the evidence line `ran: NAME: N cases` (docs/decisions/0016-ran-evidence.md)
source scripts/mock-serve.sh
bin=.lake/build/bin/lung-agent
models() { env -u LUNG_PROVIDER -u LUNG_MODEL -u LUNG_MODEL_SOLO -u LUNG_MODEL_CREW -u LUNG_MODEL_VALIDATOR "$@" "$bin" models; }
out=$(models)
grep -q "^validator: deepseek/deepseek-v4.1-flash-1017 via openrouter (from the house default)" <<<"$out" && ran_case || { echo "tier1: house default wrong: $out" >&2; exit 1; }
out=$(models LUNG_PROVIDER=github-copilot)
grep -q "^crew: claude-sonnet-5.5 via github-copilot (from the house default)" <<<"$out" && ran_case || { echo "tier1: copilot default wrong: $out" >&2; exit 1; }
out=$(models LUNG_PROVIDER=github-copilot LUNG_MODEL=claude-z LUNG_MODEL_VALIDATOR=openrouter:deepseek/y LUNG_MODEL_SOLO=copilot:claude-c)
grep -q "^validator: deepseek/y via openrouter (from LUNG_MODEL_VALIDATOR)" <<<"$out" && ran_case || { echo "tier1: per-role override wrong: $out" >&2; exit 1; }
grep -q "^crew: claude-z via github-copilot (from LUNG_MODEL)" <<<"$out" && ran_case || { echo "tier1: fleet default wrong: $out" >&2; exit 1; }
grep -q "^solo: claude-c via github-copilot (from LUNG_MODEL_SOLO)" <<<"$out" && ran_case || { echo "tier1: solo override wrong: $out" >&2; exit 1; }
# drift: the provider answers with a different model
T=$(mktemp -d); trap 'kill $srv 2>/dev/null || true; rm -rf "$T"' EXIT
run() {  # $1 = served model, $2 = out file
  MOCK_LOG=/dev/null mock_serve "{\"replies\": [{\"tool_calls\":[{\"name\":\"finish\",\"arguments\":{\"outcome\":\"done\"}}]}], \"served_model\": \"$1\"}"
  LUNG_HOME="$T/home" LUNG_WINDOW=128000 LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=configured-model LUNG_API_KEY=x LUNG_JOURNAL="$T/j" LUNG_CALLS_PER_HOUR=1000 \
    timeout 60 "$bin" "Hi." > "$2" 2>&1 || true
  kill $srv 2>/dev/null || true
}
run configured-model "$T/same"; run some-other-model "$T/diff"
grep -q "\[drift\]" "$T/same" && { echo "tier1: false drift report" >&2; exit 1; }
grep -q "\[drift\] configured configured-model, the provider served some-other-model" "$T/diff" && grep -q "model drift 1" "$T/diff" \
  && ran_case || { echo "tier1: drift not reported" >&2; cat "$T/diff" >&2; exit 1; }
ran_done test_models
echo "models: per-role resolution and drift reporting: ok"
