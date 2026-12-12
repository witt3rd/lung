#!/usr/bin/env bash
# Offline Tier 1 acceptance tests for multimodal image input (P0) & --message-file (P1):
# 1. Text-only turn produces plain string "content": "..." (zero wire drift).
# 2. `lung-agent chat --image fixture.jpg --output-format ndjson` sends OpenAI-compatible
#    image_url content part + stores raw bytes out-of-line in <journal>.media/<sha256>.jpg.
# 3. `read_image("fixture.jpg")` inside guest.py attaches image on following turn, and rejects
#    non-image binary files cleanly.
# 4. ACP `session/prompt` with ContentBlock.image forwards image_url content part cleanly.
# 5. Oversized (> 20 MiB) or unsupported MIME image fails closed (exit 2) with a clear error.
# 6. `lung-agent chat --message-file` handles verb-shadowing ("stop right now") and >100 KB prompts.
export LC_ALL=C
export LUNG_WINDOW=500000
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh
source scripts/mock-serve.sh

AGENT=.lake/build/bin/lung-agent
[ -x "$AGENT" ] || { echo "tier1: multimodal: missing $AGENT" >&2; exit 1; }

T=$(mktemp -d "${TMPDIR:-/tmp}/lung-multimodal-test.XXXXXX")
# Fixtures inside cwd so bwrap-jailed guest.py can read them (bwrap mounts fresh --tmpfs /tmp)
W=$(mktemp -d "$PWD/.lake/multimodal-fixtures.XXXXXX")
srv=""
cleanup() {
  trap - EXIT INT TERM HUP
  [ -n "$srv" ] && kill "$srv" 2>/dev/null || true
  rm -rf -- "$T" "$W" "$PWD/.lung-media"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() {
  echo "tier1: multimodal: $1" >&2
  [ ! -f "$T/err" ] || sed 's/^/     | /' "$T/err" >&2
  exit 1
}

python3 - "$W" "$T" <<'PY'
import pathlib, sys
w, t = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2])
(w / "fixture.jpg").write_bytes(b"\xff\xd8\xff\xe0\x00\x10JFIF\x00\x01\x01\x00\x00\x01\x00\x01\x00\x00\xff\xd9")
(w / "not_an_image.bin").write_bytes(b"\x00\x01\x02\x03not-an-image\x00\xff")
(t / "verb_prompt.txt").write_text("stop right now and say hello from file", encoding="utf-8")
(t / "big_prompt.txt").write_text("hello " + ("x" * 110000), encoding="utf-8")
PY

# 1. Text-only turn produces plain string content (0-byte prefix drift)
mkdir -p "$T/b1"
MOCK_BODIES="$T/b1" mock_serve '{"replies":["plain ok"]}'
LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY="k" LUNG_MODEL="m" LUNG_JOURNAL="$T/j1.jsonl" \
  "$AGENT" chat --no-orient --no-skills "hello text only" > "$T/o1" 2> "$T/err" || fail "text-only turn failed"
python3 - "$T/b1/1.json" <<'PY' && ran_case || fail "text-only content was not a plain string"
import json, sys
req = json.load(open(sys.argv[1]))
user_msgs = [m for m in req["messages"] if m["role"] == "user"]
assert len(user_msgs) == 1 and isinstance(user_msgs[0]["content"], str), user_msgs
PY
kill "$srv" 2>/dev/null || true; srv=""

# 2. Up-front --image fixture.jpg on lung-agent chat --output-format ndjson (stays hydrated across tool-call rounds!)
mkdir -p "$T/b2"
MOCK_BODIES="$T/b2" mock_serve '{"replies":[{"tool_calls":[{"name":"python","arguments":{"code":"print(1+1)"}}]},"I still see the JPEG fixture after python."]}'
LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY="k" LUNG_MODEL="m" LUNG_JOURNAL="$T/j2.jsonl" \
  "$AGENT" chat --no-orient --no-skills --output-format ndjson --image "$W/fixture.jpg" "What is in this image?" > "$T/o2" 2> "$T/err" || fail "--image chat turn failed"
python3 - "$T/b2/1.json" "$T/b2/2.json" "$T/j2.jsonl" "$T/j2.jsonl.media" <<'PY' && ran_case || fail "--image wire/journal check failed"
import json, pathlib, sys
req = json.load(open(sys.argv[1]))
user_msgs = [m for m in req["messages"] if m["role"] == "user"]
assert len(user_msgs) == 1 and isinstance(user_msgs[0]["content"], list), user_msgs
parts = user_msgs[0]["content"]
img_parts = [p for p in parts if p.get("type") == "image_url"]
assert len(img_parts) == 1, parts
url = img_parts[0]["image_url"]["url"]
assert url.startswith("data:image/jpeg;base64,/9j/"), url
# Turn 2 (after python tool call) MUST still have the user's --image hydrated!
req2 = json.load(open(sys.argv[2]))
user_msgs2 = [m for m in req2["messages"] if m["role"] == "user"]
assert len(user_msgs2) == 1 and isinstance(user_msgs2[0]["content"], list), user_msgs2
img_parts2 = [p for p in user_msgs2[0]["content"] if p.get("type") == "image_url"]
assert len(img_parts2) == 1 and img_parts2[0]["image_url"]["url"] == url, img_parts2
jtxt = pathlib.Path(sys.argv[3]).read_text()
assert "data:image/jpeg;base64," not in jtxt, "base64 leaked into journal!"
media_files = list(pathlib.Path(sys.argv[4]).glob("*.jpg"))
assert len(media_files) == 1, media_files
PY
kill "$srv" 2>/dev/null || true; srv=""

# 3. Mid-turn read_image() in guest.py attaches image on following turn & rejects non-image binary
mkdir -p "$T/b3" "$W/media3"
MOCK_BODIES="$T/b3" mock_serve "{\"replies\":[{\"tool_calls\":[{\"name\":\"python\",\"arguments\":{\"code\":\"print(read_image('$W/not_an_image.bin')); print(read_image('$W/fixture.jpg'))\"}}]},\"inspected ok\"]}"
LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY="k" LUNG_MODEL="m" LUNG_JOURNAL="$T/j3.jsonl" LUNG_MEDIA_DIR="$W/media3" \
  "$AGENT" chat --no-orient --no-skills "inspect mid-turn" > "$T/o3" 2> "$T/err" || fail "guest.py read_image turn failed"
python3 - "$T/b3/2.json" <<'PY' && ran_case || fail "mid-turn read_image wire check failed"
import json, sys
req = json.load(open(sys.argv[1]))
tool_msgs = [m for m in req["messages"] if m["role"] == "tool"]
assert any("not a supported image" in m.get("content", "") for m in tool_msgs), tool_msgs
img_msgs = [m for m in req["messages"] if m["role"] == "user" and isinstance(m.get("content"), list)]
assert len(img_msgs) == 1, req["messages"]
img_parts = [p for p in img_msgs[0]["content"] if p.get("type") == "image_url"]
assert len(img_parts) == 1 and img_parts[0]["image_url"]["url"].startswith("data:image/jpeg;base64,/9j/"), img_parts
PY
kill "$srv" 2>/dev/null || true; srv=""

# 4. ACP session/prompt with ContentBlock.image
mkdir -p "$T/b4"
MOCK_BODIES="$T/b4" mock_serve '{"replies":[{"text":"acp image ok","tool_calls":[{"name":"finish","arguments":{"outcome":"done"}}]}]}'
python3 - "$AGENT" "$port" "$T" "$W/fixture.jpg" <<'PY' || fail "ACP image prompt failed"
import base64, json, os, pathlib, subprocess, sys
agent, port, tdir, jpg = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
b64 = base64.b64encode(pathlib.Path(jpg).read_bytes()).decode()
env = os.environ.copy()
env.update({
    "LUNG_BASE_URL": f"http://127.0.0.1:{port}/v1",
    "LUNG_API_KEY": "k",
    "LUNG_MODEL": "m",
    "LUNG_JOURNAL": f"{tdir}/j4.jsonl",
    "LUNG_MEDIA_DIR": f"{tdir}/j4.jsonl.media",
})
proc = subprocess.Popen([agent, "--acp", "--no-orient", "--no-skills"],
                        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                        text=True, env=env, bufsize=1)
def rpc(obj):
    proc.stdin.write(json.dumps(obj) + "\n")
    proc.stdin.flush()
    while True:
        ln = proc.stdout.readline()
        assert ln, f"EOF from ACP; stderr={proc.stderr.read()}"
        msg = json.loads(ln)
        if msg.get("id") == obj["id"]:
            return msg
r1 = rpc({"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":1}})
assert "result" in r1, r1
r2 = rpc({"jsonrpc":"2.0","id":2,"method":"session/new","params":{"cwd":tdir}})
assert "result" in r2, r2
sid = r2["result"]["sessionId"]
r3 = rpc({"jsonrpc":"2.0","id":3,"method":"session/prompt","params":{
    "sessionId": sid,
    "prompt": [
        {"type":"text","text":"see photo"},
        {"type":"image","mimeType":"image/jpeg","data":b64},
    ]
}})
assert "result" in r3, r3
proc.stdin.close()
proc.wait(timeout=10)
PY
python3 - "$T/b4/1.json" <<'PY' && ran_case || fail "ACP ContentBlock.image wire check failed"
import json, sys
req = json.load(open(sys.argv[1]))
user_msgs = [m for m in req["messages"] if m["role"] == "user" and isinstance(m.get("content"), list)]
assert len(user_msgs) == 1, req["messages"]
img_parts = [p for p in user_msgs[0]["content"] if p.get("type") == "image_url"]
assert len(img_parts) == 1 and img_parts[0]["image_url"]["url"].startswith("data:image/jpeg;base64,/9j/"), img_parts
PY
kill "$srv" 2>/dev/null || true; srv=""

# 5. Unsupported MIME & oversized (> 20 MiB) fail closed with exit 2
if LUNG_JOURNAL="$T/j5.jsonl" "$AGENT" chat --image "$W/not_an_image.bin" "nope" > "$T/o5" 2> "$T/e5"; then
  fail "unsupported binary image should have failed closed"
fi
grep -qi "unsupported image format" "$T/e5" && ran_case || fail "missing clear error for unsupported image: $(cat "$T/e5")"

python3 - "$T/huge.jpg" <<'PY'
import pathlib, sys
pathlib.Path(sys.argv[1]).write_bytes(b"\xff\xd8\xff\xe0" + (b"\x00" * (20 * 1024 * 1024 + 12)))
PY
if LUNG_JOURNAL="$T/j6.jsonl" "$AGENT" chat --image "$T/huge.jpg" "nope" > "$T/o6" 2> "$T/e6"; then
  fail "oversized >20 MiB image should have failed closed"
fi
grep -qi "exceeds" "$T/e6" && ran_case || fail "missing clear error for oversized image: $(cat "$T/e6")"

# 6. P1: --message-file on fresh lung-agent chat bypasses verb-shadowing ("stop right now") & handles >100 KB prompts
mkdir -p "$T/b7"
MOCK_BODIES="$T/b7" mock_serve '{"replies":["verb ok","big ok"]}'
LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY="k" LUNG_MODEL="m" LUNG_JOURNAL="$T/j7.jsonl" \
  "$AGENT" chat --no-orient --no-skills --message-file "$T/verb_prompt.txt" > "$T/o7" 2> "$T/err" || fail "--message-file verb prompt failed"
LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY="k" LUNG_MODEL="m" LUNG_JOURNAL="$T/j8.jsonl" \
  "$AGENT" chat --no-orient --no-skills --message-file - < "$T/big_prompt.txt" > "$T/o8" 2> "$T/err" || fail "--message-file - (>100KB stdin) failed"
python3 - "$T/b7/1.json" "$T/b7/2.json" <<'PY' && ran_case || fail "--message-file wire check failed"
import json, sys
r1 = json.load(open(sys.argv[1]))
u1 = [m["content"] for m in r1["messages"] if m["role"] == "user"]
assert u1 == ["stop right now and say hello from file"], u1
r2 = json.load(open(sys.argv[2]))
u2 = [m["content"] for m in r2["messages"] if m["role"] == "user"]
assert len(u2) == 1 and len(u2[0]) > 100000, len(u2[0])
PY
kill "$srv" 2>/dev/null || true; srv=""

ran_done test_multimodal_image
echo "multimodal_image: text-only invariance, --image, guest.py read_image, ACP ContentBlock.image, fail-closed limits, and --message-file: ok"
