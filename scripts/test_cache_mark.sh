#!/usr/bin/env bash
# Tier 1, offline (mock model, no network, no paid call): THE CACHE MARKER (decision 0002, `LungSpec.CacheMark`, `LUNG_CACHE`). A provider that caches a prompt prefix only when the
# request asks it to (an Anthropic model: `cache_control: {"type":"ephemeral"}` on one content part) re-bills the whole prompt on every call without one; a provider that caches
# implicitly needs nothing. So the marker is a SETTING of the run, closed and off by default:
#   * unset or empty: the request bodies are today's, byte for byte (no content is ever an array);
#   * `breakpoint`: exactly ONE message of each request carries the marker, in the one-part array form, its text UNCHANGED, and it is the last markable message of the HISTORY
#     (the system message and the rendered context) — never the closing tail (the last-call instruction, a compaction prompt) nor the ephemeral notice;
#   * the marker MOVES between the requests of one run (the second request's last markable message is a new one, at or past the first's index);
#   * any other value is a usage error (exit 2, one line naming the value the set takes), never a silent off;
#   * `lung-agent limits` prints the setting, and the journal's header records it.
# What the provider was SHOWN is read from the mock's saved bodies ($MOCK_BODIES): never from the run's words.
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh
srv=
stopmock() { [ -z "$srv" ] || kill "$srv" 2>/dev/null || true; }
T=$(mktemp -d); trap 'stopmock; rm -rf "$T"' EXIT
fail() { echo "tier1: cache mark: $1" >&2; cut -c1-300 "$T/out" 2>/dev/null >&2 || true; exit 1; }
jstr() { python3 -c 'import json,sys; print(json.dumps(sys.argv[1]))' "$1"; }
py() { printf '{"name":"python","arguments":{"code":%s}}' "$(jstr "$1")"; }
fin() { printf '{"name":"finish","arguments":%s}' "$1"; }
reply() { local s=""; for c in "$@"; do s="${s:+$s,}$c"; done; printf '{"tool_calls":[%s]}' "$s"; }
# three calls: two tool calls (so the history grows by an assistant turn and a tool result each time), then a finish
SCRIPT="{\"replies\":[$(reply "$(py 'print(1)')"),$(reply "$(py 'print(2)')"),$(reply "$(fin '{"outcome":"done"}')"),\"never\"]}"
run() {  # run NAME [ENV...]: a jailed coder on the mock, its bodies saved; the exit code is in $T/rc-$NAME
  local name=$1; shift
  stopmock; rm -rf "$T/work-$name"; mkdir -p "$T/work-$name/docs"; rm -rf "$T/bodies-$name"; mkdir -p "$T/bodies-$name"
  MOCK_BODIES="$T/bodies-$name" MOCK_LOG="$T/mock-$name.log" mock_serve "$SCRIPT"
  rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 \
    LUNG_JOURNAL="$T/j-$name" LUNG_WORKDIR="$T/work-$name" LUNG_PY_STATE="$T/state-$name" LUNG_JAIL_PROTECT=scripts LUNG_OUTCOMES=1 \
    "$@" timeout 120 .lake/build/bin/lung-agent "Fix it." > "$T/out-$name" 2>&1 || rc=$?
  echo "$rc" > "$T/rc-$name"
}
bodies() { ls "$T/bodies-$1" | sed -n 's/\.json$//p' | LC_ALL=C sort -n | tr '\n' ' '; }

# ---- A. OFF (no LUNG_CACHE): the bodies are today's, and no content is ever a one-part array
run off
[ "$(cat "$T/rc-off")" = 0 ] && ran_case || fail "A: the off run failed: exit $(cat "$T/rc-off")"
[ "$(bodies off)" != "" ] && ran_case || fail "A: the off run sent no request"
python3 - "$T/bodies-off" <<'PY' && ran_case || fail "A: with the setting off a body is not today's (a content is an array, or the messages are not text)"
import json, os, sys
d = sys.argv[1]
n = 0
for f in os.listdir(d):
    b = json.load(open(os.path.join(d, f)))
    n += 1
    assert b["model"] == "mock", b["model"]
    for m in b["messages"]:
        # an assistant turn of tool calls only has `content: null` (the library's shape, unchanged by this item); every other content is the plain string
        assert m.get("content") is None or isinstance(m.get("content"), str), f"a content is not a plain string with the setting off: {m!r}"
        assert "cache_control" not in json.dumps(m), f"a cache marker reached a body with the setting off: {m!r}"
assert n >= 2, f"the run made {n} request(s), too few to show anything"
PY

# ---- B. `breakpoint`: one marked message per request, the last MARKABLE message of the history, its text unchanged
run on LUNG_CACHE=breakpoint
[ "$(cat "$T/rc-on")" = 0 ] && ran_case || fail "B: the marked run failed: exit $(cat "$T/rc-on")"
python3 - "$T/bodies-on" <<'PY' && ran_case || fail "B: the marker is not on exactly one message, the last markable one of the history, in the one-part form with the same text"
import json, os, sys
d = sys.argv[1]
files = sorted(os.listdir(d), key=lambda s: int(s.split(".")[0]))
assert len(files) >= 3, f"the run made {len(files)} request(s): too few to show the marker moving"
def text_of(m):
    c = m.get("content")
    return c if isinstance(c, str) else (c[0]["text"] if c else None)
prev_index = -1
for k, f in enumerate(files, 1):
    b = json.load(open(os.path.join(d, f)))
    msgs = b["messages"]
    marked = [i for i, m in enumerate(msgs) if isinstance(m.get("content"), list)]
    assert len(marked) == 1, f"{f}: {len(marked)} marked messages (the marker is on exactly one)"
    i = marked[0]
    part = msgs[i]["content"]
    assert isinstance(part, list) and len(part) == 1, f"{f}: the marked content is not a one-part array: {part!r}"
    assert part[0].get("type") == "text" and part[0].get("cache_control") == {"type": "ephemeral"}, f"{f}: the part is not a text with cache_control ephemeral: {part!r}"
    # the marked message is the LAST markable one: no later message carries text
    later = [j for j in range(i + 1, len(msgs)) if text_of(msgs[j]) is not None]
    assert later == [], f"{f}: the marker is on message {i} but messages {later} after it carry text (a later markable message exists)"
    assert text_of(msgs[i]) is not None and text_of(msgs[i]) != "", f"{f}: the marked message carries no text"
    # THE TAIL IS NEVER MARKED: the last message of a request that carries a closing instruction is never the marked one
    last = msgs[-1]
    if "This is your last call" in (text_of(last) or "") or "harness notice" in (text_of(last) or ""):
        assert i != len(msgs) - 1, f"{f}: the closing tail of the request is the marked message"
    # and the marker MOVED: this request's index is a new one, at or past the previous request's
    assert i > prev_index or (k == 1), f"{f}: the marker did not move (index {i}, previous {prev_index})"
    prev_index = i
print("ok")
PY
# B2: the texts are the SAME with the marker (the marker changes a shape, never a character of any message)
python3 - "$T/bodies-off" "$T/bodies-on" <<'PY' && ran_case || fail "B2: marking a message changed a text (decision 0002: the content of every message is the same, in order)"
import json, os, sys
off, on = sys.argv[1], sys.argv[2]
def texts(d):
    out = []
    for f in sorted(os.listdir(d), key=lambda s: int(s.split(".")[0])):
        b = json.load(open(os.path.join(d, f)))
        out.append([(m.get("role"), (m["content"] if not isinstance(m.get("content"), list) else m["content"][0]["text"])) for m in b["messages"]])
    return out
a, b = texts(off), texts(on)
assert len(a) == len(b), f"the two runs made {len(a)} and {len(b)} requests"
for k, (x, y) in enumerate(zip(a, b), 1):
    assert x == y, f"request {k}: the messages differ from the off run beyond the marker's shape:\n{x}\n{y}"
PY

# ---- C. the setting is a CLOSED set: any other value is a usage error naming what it takes, and no model is called
stopmock; MOCK_ARRIVE="$T/arrive-c" MOCK_LOG="$T/mock-c.log" mock_serve "$SCRIPT"
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CACHE=on LUNG_JOURNAL="$T/j-c" \
  LUNG_WORKDIR="$T/work-on" LUNG_PY_STATE="$T/state-c" timeout 60 .lake/build/bin/lung-agent "Fix it." > "$T/out-c" 2>&1 || rc=$?
[ "$rc" = 2 ] && ran_case || fail "C: a value outside the set did not exit 2 (it was: exit $rc)"
grep -q 'LUNG_CACHE' "$T/out-c" && grep -q 'breakpoint' "$T/out-c" && ran_case || fail "C: the refusal does not name the value the set takes: $(cat "$T/out-c")"
grep -q 'is not a value' "$T/out-c" && ran_case || fail "C: the refusal does not say the value is not one this run takes"
[ ! -e "$T/arrive-c" ] && ran_case || fail "C: a run with a refused LUNG_CACHE called the model"
# C2: an empty value is OFF, exactly as unset is (no marker, no refusal)
run empty LUNG_CACHE=
[ "$(cat "$T/rc-empty")" = 0 ] && ran_case || fail "C2: LUNG_CACHE= (empty) was refused: $(cat "$T/out-empty")"
python3 - "$T/bodies-empty" <<'PY' && ran_case || fail "C2: LUNG_CACHE= (empty) is not off (a content is an array)"
import json, os, sys
d = sys.argv[1]
for f in os.listdir(d):
    for m in json.load(open(os.path.join(d, f)))["messages"]:
        assert m.get("content") is None or isinstance(m.get("content"), str), f"an empty LUNG_CACHE marked a message: {m!r}"
PY

# ---- D. `lung-agent limits` prints the setting, and the journal records it
stopmock; MOCK_LOG=/dev/null mock_serve '{"replies":["x"]}'
out=$(env -u LUNG_CTX_BUDGET LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x .lake/build/bin/lung-agent limits 2>&1)
grep -q 'cache marker      : off (LUNG_CACHE unset' <<<"$out" && ran_case || fail "D: limits does not print the setting off: $out"
out=$(env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CACHE=breakpoint .lake/build/bin/lung-agent limits 2>&1)
grep -q 'cache marker      : breakpoint (LUNG_CACHE' <<<"$out" && ran_case || fail "D: limits does not print the setting: $out"
head1() { python3 -c 'import json,sys; print(json.dumps(json.loads(json.loads(open(sys.argv[1]).readline())["t"]).get("cache")))' "$1"; }   # the header record's `cache` member, as JSON
[ "$(head1 "$T/j-on")" = '"breakpoint"' ] && ran_case || fail "D: the journal's header does not record the setting the run had: $(head1 "$T/j-on")"
[ "$(head1 "$T/j-off")" = 'null' ] && ran_case || fail "D: a run with no LUNG_CACHE recorded a setting it did not have: $(head1 "$T/j-off")"
[ "$(head1 "$T/j-empty")" = 'null' ] && ran_case || fail "D: an empty LUNG_CACHE recorded a setting it did not have: $(head1 "$T/j-empty")"

# ---- E. THE TAIL IS NEVER MARKED: a run whose money runs out makes a FINAL call, whose last message is the "this is your last call" instruction — appended after the history
# (`LungSpec.Reply.requestTailK`), and never the message the marker names. The small budget forces it, and the marker still sits on the last markable HISTORY message.
BIG=$(python3 -c 'print("Fix it. " + "padding " * 4000)')
stopmock; rm -rf "$T/work-fin" "$T/bodies-fin"; mkdir -p "$T/work-fin/docs" "$T/bodies-fin"
MOCK_BODIES="$T/bodies-fin" MOCK_LOG="$T/mock-fin.log" mock_serve '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1)"}}]},"never"]}'
rc=0; env LUNG_HOME="$T/home" LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_MODEL=mock LUNG_API_KEY=x LUNG_CALLS_PER_HOUR=1000 LUNG_BUDGET=2000 \
  LUNG_JOURNAL="$T/j-fin" LUNG_WORKDIR="$T/work-fin" LUNG_PY_STATE="$T/state-fin" LUNG_CACHE=breakpoint LUNG_OUTCOMES=1 \
  timeout 120 .lake/build/bin/lung-agent "$BIG" > "$T/out-fin" 2>&1 || rc=$?
[ "$(ls "$T/bodies-fin" | wc -l)" -ge 2 ] && ran_case || fail "E: the run made too few calls to reach its final one"
python3 - "$T/bodies-fin" <<'PY' && ran_case || fail "E: the closing tail of the final call was the marked message (or the marker is not on the history's last markable message)"
import json, os, sys
d = sys.argv[1]
files = sorted(os.listdir(d), key=lambda s: int(s.split(".")[0]))
b = json.load(open(os.path.join(d, files[-1])))
msgs = b["messages"]
def text_of(m):
    c = m.get("content")
    return c if not isinstance(c, list) else c[0]["text"]
last = msgs[-1]
assert "This is your last call" in (text_of(last) or ""), f"the last request is not the final call (its last message is {text_of(last)!r:.60}): the case tests nothing"
marked = [i for i, m in enumerate(msgs) if isinstance(m.get("content"), list)]
assert marked == [len(msgs) - 2], f"the marker is on {marked}, not on the history's last message, which is {len(msgs) - 2} (the tail is the last)"
PY
ran_done test_cache_mark
echo "cache marker (LUNG_CACHE=breakpoint, off by default): one message per request carries it, the last markable of the history, its text unchanged, the marker moving between requests and never on the tail; off, the bodies are today's; a value outside the set is a usage error; limits and the journal say the setting: ok"
