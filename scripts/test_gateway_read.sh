#!/usr/bin/env bash
# Offline process-boundary test of the read-only local gateway (`gateway/server.ts`) wrapping `lung-queue`:
# - Starts the gateway on localhost port 0 (random free port) backed by `.lake/build/bin/lung-queue` with a mock `psql`.
# - Verifies `GET /healthz`, `GET /v1/views/fleet.v1`, `GET /v1/views/register.v1`, `GET /v1/views/decisions.v1`, `GET /v1/views/providers.v1`, `GET /v1/views/holds.v1`.
# - Verifies CORS headers for localhost UI dev and 405 on non-GET methods.
# - Verifies fail-closed 503 when the backing store (`psql`) is unreachable (exit 2 -> lung-queue exit 3).
export LC_ALL=C
set -euo pipefail
cd "$(dirname "$0")/.."
. .land/tool/lib/ran.sh

Q=$PWD/.lake/build/bin/lung-queue
T=$(mktemp -d "${TMPDIR:-/tmp}/lung-gateway-test.XXXXXX")
SRV_PID=""
PG_ID=""
cleanup() {
  trap - EXIT INT TERM HUP
  [ -n "$SRV_PID" ] && kill "$SRV_PID" 2>/dev/null || true
  if [ -n "$PG_ID" ]; then docker rm -fv "$PG_ID" >/dev/null 2>&1 || true; fi
  rm -rf -- "$T"
}
trap cleanup EXIT
trap 'exit 143' INT TERM HUP

fail() { echo "tier1: gateway_read: $1" >&2; [ ! -f "$T/srv.err" ] || sed 's/^/     | /' "$T/srv.err" >&2; exit 1; }
mkdir -p "$T/bin" "$T/home" "$T/charters" "$T/chat-sessions"

cat > "$T/bin/mock-agent" <<'AGENT'
#!/usr/bin/env python3
import json, os, sys, time

args = sys.argv[1:]
log_path = os.environ.get("MOCK_AGENT_LOG", "")

if args and args[0] == "chat-events":
    journal = args[1]
    after = 0
    if "--after" in args:
        idx = args.index("--after")
        after = int(args[idx + 1])
    if not os.path.exists(journal):
        sys.stderr.write(f"chat-events: no journal at {journal}\n")
        sys.exit(1)
    with open(journal, "r", encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line:
                continue
            ev = json.loads(line)
            if ev["seq"] > after:
                sys.stdout.write(json.dumps(ev) + "\n")
    sys.exit(0)

journal = os.environ["LUNG_JOURNAL"]
with open(log_path, "a", encoding="utf-8") as lf:
    lf.write(json.dumps({
        "args": args,
        "LUNG_JOURNAL": journal,
        "LUNG_IDENTITY": os.environ.get("LUNG_IDENTITY"),
        "LUNG_ORIENT_FILES": os.environ.get("LUNG_ORIENT_FILES"),
        "LUNG_JAIL_WORK_RO": os.environ.get("LUNG_JAIL_WORK_RO"),
        "LUNG_PROJECT": os.environ.get("LUNG_PROJECT"),
    }) + "\n")

delay = float(os.environ.get("MOCK_AGENT_DELAY", "0"))
if delay > 0:
    time.sleep(delay)

existing = []
if os.path.exists(journal):
    with open(journal, "r", encoding="utf-8") as f:
        existing = [json.loads(l) for l in f if l.strip()]

next_seq = (existing[-1]["seq"] + 1) if existing else 1
next_turn = (max((e["turn"] for e in existing), default=0)) + 1

rest = [a for a in args if a not in ("--session", "chat")]
if rest[:1] == ["--continue"]:
    msg = rest[rest.index("--message") + 1]
    reply = f"Continued reply to: {msg}"
    cached = 120
else:
    msg = rest[0]
    reply = f"Initial reply to: {msg}"
    cached = 0

new_events = [
    {"seq": next_seq, "turn": next_turn, "kind": "user", "text": msg},
    {"seq": next_seq + 1, "turn": next_turn, "kind": "assistant", "text": reply},
    {"seq": next_seq + 2, "turn": next_turn, "kind": "usage", "promptTokens": 150, "cachedTokens": cached, "outputTokens": 25, "spentPico": "4200000000"},
    {"seq": next_seq + 3, "turn": next_turn, "kind": "turnEnd", "outcome": "answered", "reason": None},
]
with open(journal, "a", encoding="utf-8") as f:
    for ev in new_events:
        f.write(json.dumps(ev) + "\n")
AGENT
chmod +x "$T/bin/mock-agent"

cat > "$T/bin/mock-ssh" <<'SSH'
#!/usr/bin/env python3
import json, os, sys

# Args: -o BatchMode=yes -o ConnectTimeout=5 <host> <remoteCmd>
host = sys.argv[-2]
cmd = sys.argv[-1]
log_path = os.environ.get("MOCK_SSH_LOG", "")
if log_path:
    with open(log_path, "a", encoding="utf-8") as f:
        f.write(json.dumps({"host": host, "cmd": cmd}) + "\n")

# Extract itemId and afterSeq from remoteCmd
import re
m_id = re.search(r"""(?:ITEM_ID=|id=)["']([^"']+)["']""", cmd)
m_after = re.search(r"""(?:AFTER_SEQ=|after=)["']?(\d+)["']?""", cmd)
item_id = m_id.group(1) if m_id else ""
after_seq = int(m_after.group(1)) if m_after else 0

remote_dir = os.environ.get("MOCK_SSH_JOURNALS", "")
jpath = os.path.join(remote_dir, f"{item_id}.journal")
if not os.path.exists(jpath):
    sys.stderr.write("PENDING\n")
    sys.exit(0)

rdir = jpath + ".reasoning"
with open(jpath, "r", encoding="utf-8") as f:
    for line in f:
        line = line.strip()
        if not line:
            continue
        ev = json.loads(line)
        if ev.get("seq", 0) > after_seq:
            if ev.get("kind") == "thinking" and not ev.get("text"):
                dig = ev.get("digest") or ev.get("sha256") or ""
                if re.fullmatch(r"[0-9a-f]{64}", dig):
                    rp = os.path.join(rdir, dig)
                    if os.path.exists(rp):
                        ev["text"] = open(rp, "r", encoding="utf-8").read()
            sys.stdout.write(json.dumps(ev) + "\n")
SSH
chmod +x "$T/bin/mock-ssh"

cat > "$T/bin/psql" <<PSQL
#!/bin/sh
q=\$(cat)
case "\$q" in
  *"session_user"*) echo "ok reader" ;;
  *lung.snapshot*) cat "$T/snapshot" ;;
  *lung.outcomes*) cat "$T/outcomes" ;;
  *lung.today_summary*) cat "$T/today_summary" ;;
  *gateway_queue_outcomes*) python3 - "$T/queue_outcomes" "\$@" <<'PY'
import json, os, sys
path = sys.argv[1]
rows = json.load(open(path)) if os.path.exists(path) else []
args = sys.argv[2:]
proj = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("project="):
        proj = args[i + 1].split("=", 1)[1].strip()
out = [r for r in rows if not proj or r.get("project", "") == proj]
out.sort(key=lambda r: (r.get("at_us", 0), r.get("msg_id", 0)))
print(json.dumps(out))
PY
;;
  *"with health_rows as"*) python3 - "$T/health_outcomes" "\$@" <<'PY'
import json, sys
rows = json.load(open(sys.argv[1]))
args = sys.argv[2:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
proj_filter = vars_map.get("project", "").strip()
ws = int(vars_map.get("window_start_s", "0"))
we = int(vars_map.get("window_end_s", "0"))
out = []
for r in rows:
    tick = int(r.get("tick", 0))
    if not (ws <= tick < we):
        continue
    proj = r.get("project") or ""
    if proj_filter and proj != proj_filter:
        continue
    out.append(r)
print(json.dumps(out))
PY
;;
  *"'by_project_and_route_class'"*) python3 - "$T/costs_outcomes" "\$@" <<'PY'
import json, sys
rows = json.load(open(sys.argv[1]))
args = sys.argv[2:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
proj_filter = vars_map.get("project", "").strip()
ws = int(vars_map.get("window_start_s", "0"))
we = int(vars_map.get("window_end_s", "0"))
wl = int(vars_map.get("window_len_s", "86400"))
filtered = []
for r in rows:
    at_s = int(r.get("at", 0))
    if not (ws <= at_s < we):
        continue
    proj = r.get("project") or "(unassigned)"
    if proj_filter and proj != proj_filter:
        continue
    rc = r.get("route_class") or "unrouted"
    sp = r.get("spent_pico")
    is_priced = isinstance(sp, str) and sp.isdigit()
    spent_num = int(sp) if is_priced else 0
    filtered.append({"project": proj, "route_class": rc, "is_priced": is_priced, "spent": spent_num})

def agg(key_fn):
    buckets = {}
    for x in filtered:
        k = key_fn(x)
        b = buckets.setdefault(k, {"count": 0, "unpriced_count": 0, "spent": 0})
        b["count"] += 1
        if not x["is_priced"]:
            b["unpriced_count"] += 1
        b["spent"] += x["spent"]
    return buckets

by_proj = [{"project": k, "count": v["count"], "unpriced_count": v["unpriced_count"], "spent_pico": str(v["spent"])}
           for k, v in sorted(agg(lambda x: x["project"]).items(), key=lambda kv: (-kv[1]["spent"], kv[0]))]
by_rc = [{"route_class": k, "count": v["count"], "unpriced_count": v["unpriced_count"], "spent_pico": str(v["spent"])}
         for k, v in sorted(agg(lambda x: x["route_class"]).items(), key=lambda kv: (-kv[1]["spent"], kv[0]))]
by_prc = [{"project": k[0], "route_class": k[1], "count": v["count"], "unpriced_count": v["unpriced_count"], "spent_pico": str(v["spent"])}
          for k, v in sorted(agg(lambda x: (x["project"], x["route_class"])).items(), key=lambda kv: (-kv[1]["spent"], kv[0][0], kv[0][1]))]
print(json.dumps({
    "window_start_s": ws,
    "window_end_s": we,
    "window_len_s": wl,
    "total_spend_pico": str(sum(x["spent"] for x in filtered)),
    "run_count": len(filtered),
    "priced_count": sum(1 for x in filtered if x["is_priced"]),
    "unpriced_count": sum(1 for x in filtered if not x["is_priced"]),
    "by_project": by_proj,
    "by_route_class": by_rc,
    "by_project_and_route_class": by_prc,
}))
PY
;;
  *"'failure_kinds'"*) python3 - "$T/kpi_detail" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
kind = "landed"
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("kind="):
        kind = args[i + 1].split("=", 1)[1]
print(json.dumps(db[kind]))
PY
;;
  *lung.goals_overview*) python3 - "$T/goals_state" <<'PY'
import json, sys
goals = json.load(open(sys.argv[1]))
goals.sort(key=lambda g: (g["priority"], g["slug"]))
print(json.dumps({"goals": goals}))
PY
;;
  *"insert into lung.projects"*) echo "COMMIT" ;;
  *"insert into lung.goals"*) python3 - "$T/goals_state" "\$@" <<'PY'
import json, sys, uuid
path = sys.argv[1]
goals = json.load(open(path))
vars_map = {}
args = sys.argv[2:]
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
slug = vars_map["slug"]
title = vars_map["title"]
metric = vars_map.get("metric", "")
horizon = vars_map.get("horizon", "")
priority = int(vars_map["priority"])
project_id = vars_map.get("project_id", "") or (goals[0]["project_id"] if goals else "00000000-0000-7000-8000-000000000001")
existing = next((g for g in goals if g["slug"] == slug and g["project_id"] == project_id), None)
if existing:
    existing["title"] = title
    existing["metric"] = metric
    existing["horizon"] = horizon
    existing["priority"] = priority
    target = existing
else:
    target = {
        "goal_id": str(uuid.uuid5(uuid.NAMESPACE_DNS, f"{project_id}:{slug}")),
        "project_id": project_id,
        "slug": slug,
        "title": title,
        "metric": metric,
        "horizon": horizon,
        "priority": priority,
        "initiatives": {"total": 0, "by_status": {"proposed": 0, "active": 0, "waiting_decision": 0, "blocked": 0, "paused": 0, "completed": 0, "abandoned": 0}, "items": []},
        "allocation": {"active_workers": 0, "queued_items": 0, "spend_24h_pico": "0", "spend_7d_pico": "0"},
    }
    goals.append(target)
json.dump(goals, open(path, "w"))
print(json.dumps({"ok": True, "goal_id": target["goal_id"], "project_id": target["project_id"], "slug": target["slug"], "title": target["title"], "metric": target["metric"], "horizon": target["horizon"], "priority": target["priority"]}))
PY
;;
  *"update lung.goals"*) python3 - "$T/goals_state" "\$@" <<'PY'
import json, sys
path = sys.argv[1]
goals = json.load(open(path))
vars_map = {}
args = sys.argv[2:]
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
gid = vars_map["goal_id"]
prio = int(vars_map["priority"])
target = next((g for g in goals if g["goal_id"] == gid), None)
if not target:
    print(json.dumps({"found": False, "goal": None}))
else:
    target["priority"] = prio
    json.dump(goals, open(path, "w"))
    print(json.dumps({"found": True, "goal": {"goal_id": target["goal_id"], "project_id": target["project_id"], "slug": target["slug"], "title": target["title"], "priority": target["priority"]}}))
PY
;;
  *"delete from lung.goals"*) python3 - "$T/goals_state" "\$@" <<'PY'
import json, sys
path = sys.argv[1]
goals = json.load(open(path))
vars_map = {}
args = sys.argv[2:]
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
gid = vars_map["goal_id"]
target = next((g for g in goals if g["goal_id"] == gid), None)
if not target:
    print(json.dumps({"found": False, "active_initiatives": 0, "total_initiatives": 0, "ok": False, "goal_id": gid, "slug": None}))
else:
    total = target["initiatives"]["total"]
    active = sum(v for k, v in target["initiatives"]["by_status"].items() if k not in ("completed", "abandoned"))
    if total > 0:
        print(json.dumps({"found": True, "active_initiatives": active, "total_initiatives": total, "ok": False, "goal_id": gid, "slug": target["slug"]}))
    else:
        goals = [g for g in goals if g["goal_id"] != gid]
        json.dump(goals, open(path, "w"))
        print(json.dumps({"found": True, "active_initiatives": 0, "total_initiatives": 0, "ok": True, "goal_id": gid, "slug": target["slug"]}))
PY
;;
  *lung.items_page*) python3 - "$T/items_all" "\$@" <<'PY'
import json, sys
items = json.load(open(sys.argv[1]))
args = sys.argv[2:]
vars_map = {}
i = 0
while i < len(args):
    if args[i] == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
        i += 2
    else:
        i += 1
limit = int(vars_map.get("limit", "20"))
offset = int(vars_map.get("offset", "0"))
status = vars_map.get("status", "").strip().lower()
qf = vars_map.get("q_filter", "").strip().lower()
proj = vars_map.get("project", "").strip()
filtered = []
for entry in items:
    row = entry["row"]
    if proj and row.get("project", "") != proj:
        continue
    if status and row.get("state", "").lower() != status:
        continue
    if qf:
        hay = f"{row.get('id','')} {row.get('title','')} {row.get('project','')} {row.get('class','')}".lower()
        if qf not in hay:
            continue
    filtered.append(entry)
print(json.dumps({"items": filtered[offset:offset + limit], "total": len(filtered), "limit": limit, "offset": offset}))
PY
;;
  *gateway_idempotency_check*) python3 - "$T/gw_idemp" "\$@" <<'PY'
import json, os, sys
path = sys.argv[1]
seen = set(json.load(open(path))) if os.path.exists(path) else set()
vars_map = {}
args = sys.argv[2:]
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
key = f"{vars_map.get('q','')}:{vars_map.get('id','')}"
print(json.dumps({"seen": key in seen}))
PY
;;
  *gateway_idempotency_record*) python3 - "$T/gw_idemp" "\$@" <<'PY'
import json, os, sys
path = sys.argv[1]
seen = list(json.load(open(path))) if os.path.exists(path) else []
vars_map = {}
args = sys.argv[2:]
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
key = f"{vars_map.get('q','')}:{vars_map.get('id','')}"
if key not in seen:
    seen.append(key)
json.dump(seen, open(path, "w"))
PY
;;
  *gateway_cancel_claimed_check*) python3 - "$T/item_detail" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
vars_map = {}
args = sys.argv[2:]
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
entry = db.get(vars_map.get("id", ""))
is_claimed = bool(entry and entry.get("item", {}).get("status") == "claimed")
print(json.dumps({"is_claimed": is_claimed}))
PY
;;
  *gateway_ask_charter_check*) python3 - "$T/asks_state" "\$@" <<'PY'
import json, os, sys
path = sys.argv[1]
asks = json.load(open(path)) if os.path.exists(path) else []
vars_map = {}
args = sys.argv[2:]
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
aid = vars_map.get("ask_id", "")
a = next((x for x in asks if x.get("ask_id") == aid), None)
if a:
    print(json.dumps({"reason_code": a.get("reason_code", ""), "status": a.get("status", "")}))
else:
    print("null")
PY
;;
  *"'retry_exists', st.retry_exists"*) python3 - "$T/item_detail" "$T/sent_log" "\$@" <<'PY'
import json, os, sys
db = json.load(open(sys.argv[1]))
sent_path = sys.argv[2]
sent = json.load(open(sent_path)) if os.path.exists(sent_path) else []
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
item_id = vars_map.get("id", "")
retry_id = vars_map.get("retry_id", f"{item_id}-retry")
queue = vars_map.get("queue", "pool")
entry = db.get(item_id)
if not entry:
    print(json.dumps({"found": False, "current_status": "unknown", "retry_exists": False, "has_body": False, "message_id": None, "ok": False}))
    sys.exit(0)
it = entry["item"]
status = it.get("status") or "unknown"
retry_exists = (retry_id in db) or any(s.get("id") == retry_id and s.get("queue") == queue for s in sent) or len(entry.get("lineage") or []) > 0
if status in ("blocked", "needsClarification") and not retry_exists:
    msg_id = 5000 + len(sent) + 1
    sent.append({"kind": "retry", "queue": queue, "id": retry_id, "retry_of": item_id, "msg_id": msg_id})
    json.dump(sent, open(sent_path, "w"))
    print(json.dumps({"found": True, "current_status": status, "retry_exists": False, "has_body": True, "message_id": msg_id, "ok": True}))
else:
    print(json.dumps({"found": True, "current_status": status, "retry_exists": retry_exists, "has_body": True, "message_id": None, "ok": False}))
PY
;;
  *"'supersedes', :'id'"*) python3 - "$T/item_detail" "$T/sent_log" "\$@" <<'PY'
import json, os, sys
db = json.load(open(sys.argv[1]))
sent_path = sys.argv[2]
sent = json.load(open(sent_path)) if os.path.exists(sent_path) else []
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
item_id = vars_map.get("id", "")
resubmit_id = vars_map.get("resubmit_id", "")
queue = vars_map.get("queue", "pool")
intent = vars_map.get("intent", "")
done_when = vars_map.get("done_when", "")
files_json = vars_map.get("files_json", "")
profile = vars_map.get("profile", "")
to = vars_map.get("to", "")
entry = db.get(item_id)
if not entry:
    print(json.dumps({"found": False, "current_status": "unknown", "message_id": None, "ok": False}))
    sys.exit(0)
it = entry["item"]
status = it.get("status") or "unknown"
if status in ("blocked", "needsClarification", "landed", "cancelled", "failed", "exhausted"):
    msg_id = 5000 + len(sent) + 1
    rec = {"kind": "resubmit", "queue": queue, "id": resubmit_id, "supersedes": item_id, "msg_id": msg_id}
    if intent: rec["intent"] = intent
    if done_when: rec["done_when"] = done_when
    if files_json: rec["files"] = json.loads(files_json)
    if profile: rec["profile"] = profile
    if to: rec["to"] = to
    sent.append(rec)
    json.dump(sent, open(sent_path, "w"))
    print(json.dumps({"found": True, "current_status": status, "message_id": msg_id, "ok": True}))
else:
    print(json.dumps({"found": True, "current_status": status, "message_id": None, "ok": False}))
PY
;;
  *"'ready_to_dispatch'"*) python3 - "$T/backlog_items" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
proj = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("project="):
        proj = args[i + 1].split("=", 1)[1].strip()
items = [it for it in db["items"] if not proj or it.get("project") == proj]
item_ids = {it["item_id"] for it in items}
edges = [e for e in db["edges"] if e["item_id"] in item_ids and e["depends_on_item_id"] in item_ids]
by_id = {it["item_id"]: it for it in items}
out_items = []
for it in sorted(items, key=lambda x: (x["priority"], x["slug"])):
    deps = [by_id[e["depends_on_item_id"]]["slug"] for e in edges if e["item_id"] == it["item_id"]]
    unmet = [by_id[e["depends_on_item_id"]]["slug"] for e in edges if e["item_id"] == it["item_id"] and by_id[e["depends_on_item_id"]]["status"] != "landed"]
    dependents = [by_id[e["item_id"]]["slug"] for e in edges if e["depends_on_item_id"] == it["item_id"]]
    rests_on = [{"item_id": by_id[e["depends_on_item_id"]]["item_id"], "slug": by_id[e["depends_on_item_id"]]["slug"], "title": by_id[e["depends_on_item_id"]]["title"], "status": by_id[e["depends_on_item_id"]]["status"]} for e in edges if e["item_id"] == it["item_id"]]
    unlocks = [{"item_id": by_id[e["item_id"]]["item_id"], "slug": by_id[e["item_id"]]["slug"], "title": by_id[e["item_id"]]["title"], "status": by_id[e["item_id"]]["status"]} for e in edges if e["depends_on_item_id"] == it["item_id"]]
    out_items.append({
        "item_id": it["item_id"],
        "slug": it["slug"],
        "title": it["title"],
        "status": it["status"],
        "priority": it["priority"],
        "files": it["files"],
        "deps": deps,
        "unmet_deps": unmet,
        "dependents": dependents,
        "ready_to_dispatch": it["status"] in ("ready", "draft") and len(unmet) == 0,
        "initiative_id": it.get("initiative_id"),
        "initiative_slug": it.get("initiative_slug"),
        "initiative_title": it.get("initiative_title"),
        "holder": it.get("holder"),
        "queue_state": it.get("queue_state"),
        "rests_on": rests_on,
        "unlocks": unlocks,
    })
print(json.dumps({"project": proj or None, "items": out_items, "edges": edges}))
PY
;;
  *"from lung.holds h"*) python3 - "$T/holds_state" "$T/item_detail" "\$@" <<'PY'
import json, os, sys
holds_path, item_path = sys.argv[1], sys.argv[2]
holds = json.load(open(holds_path)) if os.path.exists(holds_path) else []
items = json.load(open(item_path))
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
tenant_id = vars_map.get("tenant_id", "00000000-0000-0000-0000-000000000000")
scope_filter = vars_map.get("scope", "").strip()
target_filter = vars_map.get("target_id", "").strip()
proj_filter = vars_map.get("project", "").strip()
out = []
for idx, h in enumerate(holds):
    if not h.get("active", True):
        continue
    sc = h.get("scope", "")
    if sc not in ("fleet", "project", "item", "away"):
        continue
    tid = h.get("target_id", "")
    if scope_filter and sc != scope_filter:
        continue
    if target_filter and tid != target_filter:
        continue
    if proj_filter:
        if sc == "project" and tid != proj_filter:
            continue
        if sc == "item":
            it = items.get(tid, {})
            if it.get("project") != proj_filter:
                continue
    ttl = h.get("ttl_seconds")
    out.append({
        "hold_id": h.get("hold_id", ""),
        "tenant_id": tenant_id,
        "scope_type": sc,
        "target_id": tid,
        "active": True,
        "reason": h.get("reason", ""),
        "expires_at_epoch_s": (1760000000 + int(ttl)) if ttl else None,
        "expires_at": "2026-11-20T00:05:00Z" if ttl else None,
        "created_by": "00000000-0000-0000-0000-000000000000",
        "created_at": f"2026-11-20T00:00:0{idx % 10}Z",
        "updated_at": f"2026-11-20T00:00:0{idx % 10}Z",
    })
print(json.dumps(list(reversed(out))))
PY
;;
  *"insert into lung.holds"*) python3 - "$T/holds_state" "$T/item_detail" "$T/scope_data" "\$@" <<'PY'
import json, os, sys, uuid
holds_path, item_path, scope_path = sys.argv[1], sys.argv[2], sys.argv[3]
holds = json.load(open(holds_path)) if os.path.exists(holds_path) else []
items = json.load(open(item_path))
scope_data = json.load(open(scope_path))
args = sys.argv[4:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
scope = vars_map.get("scope", "")
target_id = vars_map.get("target_id", "")
active = vars_map.get("active", "true") == "true"
reason = vars_map.get("reason", "")
ttl_seconds = vars_map.get("ttl_seconds", "")
if scope in ("fleet", "away"):
    found = True
elif scope == "project":
    found = any(n.get("kind") == "project" and (n.get("slug") == target_id or n.get("scope_id") == target_id or n.get("project_id") == target_id) for n in scope_data.get("nodes", []))
elif scope == "item":
    found = target_id in items
else:
    found = False
if not found:
    print(json.dumps({"found": False, "had_active": False, "hold_id": None}))
    sys.exit(0)
existing = next((h for h in holds if h["scope"] == scope and h["target_id"] == target_id and h["active"]), None)
if not active:
    hold_id = existing["hold_id"] if existing else None
    if existing:
        existing["active"] = False
        json.dump(holds, open(holds_path, "w"))
    print(json.dumps({"found": True, "had_active": existing is not None, "hold_id": hold_id}))
else:
    if existing:
        print(json.dumps({"found": True, "had_active": True, "hold_id": existing["hold_id"]}))
    else:
        hold_id = str(uuid.uuid4())
        holds.append({"hold_id": hold_id, "scope": scope, "target_id": target_id, "active": True, "reason": reason, "ttl_seconds": int(ttl_seconds) if ttl_seconds else None})
        json.dump(holds, open(holds_path, "w"))
        print(json.dumps({"found": True, "had_active": False, "hold_id": hold_id}))
PY
;;
  *"'project_found', st.project_found"*) python3 - "$T/scope_data" "$T/sent_log" "\$@" <<'PY'
import json, os, sys
scope_data = json.load(open(sys.argv[1]))
sent_path = sys.argv[2]
sent = json.load(open(sent_path)) if os.path.exists(sent_path) else []
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
submit_id = vars_map.get("submit_id", "")
queue = vars_map.get("queue", "pool")
project = vars_map.get("project", "")
intent = vars_map.get("intent", "")
done_when = vars_map.get("done_when", "")
files_json = vars_map.get("files_json", "")
keys_json = vars_map.get("keys_json", "")
deps_json = vars_map.get("deps_json", "")
to = vars_map.get("to", "")
profile = vars_map.get("profile", "")
reply_to = vars_map.get("reply_to", "")
about = vars_map.get("about", "")
thread = vars_map.get("thread", "")
priority = vars_map.get("priority", "")

project_found = any(
    n.get("kind") == "project" and (n.get("slug") == project or n.get("scope_id") == project or n.get("project_id") == project)
    for n in scope_data.get("nodes", [])
)
known_identities = {"steward:p", "cookie"}
to_known = True if not to else (to in known_identities)
if project_found and to_known:
    msg_id = 5000 + len(sent) + 1
    rec = {"kind": "submit", "queue": queue, "id": submit_id, "project": project, "intent": intent, "done_when": done_when, "msg_id": msg_id}
    if files_json: rec["files"] = json.loads(files_json)
    if keys_json: rec["keys"] = json.loads(keys_json)
    if deps_json: rec["deps"] = json.loads(deps_json)
    if to: rec["to"] = to
    if profile: rec["profile"] = profile
    if reply_to: rec["reply_to"] = reply_to
    if about: rec["about"] = about
    if thread: rec["thread"] = thread
    if priority: rec["priority"] = int(priority)
    sent.append(rec)
    json.dump(sent, open(sent_path, "w"))
    print(json.dumps({"project_found": True, "to_known": True, "message_id": msg_id, "ok": True}))
else:
    print(json.dumps({"project_found": project_found, "to_known": to_known, "message_id": None, "ok": False}))
PY
;;
  *"'about', st.about_id"*) python3 - "$T/item_detail" "$T/sent_log" "\$@" <<'PY'
import json, os, sys
db = json.load(open(sys.argv[1]))
sent_path = sys.argv[2]
sent = json.load(open(sent_path)) if os.path.exists(sent_path) else []
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
item_id = vars_map.get("id", "")
steer_id = vars_map.get("steer_id", "")
text = vars_map.get("text", "")
queue = vars_map.get("queue", "pool")
entry = db.get(item_id)
if not entry:
    print(json.dumps({"found": False, "current_status": "unknown", "message_id": None, "ok": False}))
    sys.exit(0)
it = entry["item"]
status = it.get("status") or "unknown"
if status == "claimed":
    msg_id = 5000 + len(sent) + 1
    sent.append({"kind": "steer", "queue": queue, "id": steer_id, "about": item_id, "text": text, "msg_id": msg_id})
    json.dump(sent, open(sent_path, "w"))
    print(json.dumps({"found": True, "current_status": status, "message_id": msg_id, "ok": True}))
else:
    print(json.dumps({"found": True, "current_status": status, "message_id": None, "ok": False}))
PY
;;
  *"'item_id', coalesce((select msg_key from live_msg)"*) python3 - "$T/item_detail" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
item_id = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("id="):
        item_id = args[i + 1].split("=", 1)[1]
entry = db.get(item_id)
if not entry:
    print("null")
else:
    it = entry["item"]
    out = entry.get("outcome")
    host = it.get("host") or (out.get("host") if out else None)
    print(json.dumps({"item_id": it.get("slug") or it.get("id") or item_id, "host": host, "status": it.get("status") or "unknown"}))
PY
;;
  *"'queue_events'"*) python3 - "$T/flight_detail" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
run_id = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("id="):
        run_id = args[i + 1].split("=", 1)[1]
print(json.dumps(db.get(run_id, None)))
PY
;;
  *"with target_item as"*) python3 - "$T/item_detail" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
item_id = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("id="):
        item_id = args[i + 1].split("=", 1)[1]
print(json.dumps(db.get(item_id, None)))
PY
;;
  *"left join lung.initiatives ini"*) python3 - "$T/initiative_detail" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
slug = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("slug="):
        slug = args[i + 1].split("=", 1)[1]
print(json.dumps(db.get(slug, None)))
PY
;;
  *"with target_goals as"*) python3 - "$T/causality" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
proj = vars_map.get("project", "").strip()
goal = vars_map.get("goal", "").strip()
goals = [g for g in db["goals"] if (not proj or g.get("project") == proj) and (not goal or g.get("slug") == goal or g.get("goal_id") == goal)]
g_slugs = {g["slug"] for g in goals}
g_ids = {g["goal_id"] for g in goals}
inis = [i for i in db["initiatives"] if (not proj or i.get("project") == proj) and (not goal or i.get("goal_slug") in g_slugs)]
ini_ids = {i["initiative_id"] for i in inis}
items = [it for it in db["items"] if (not proj or it.get("project") == proj) and (not goal or (it.get("initiative_id") and it.get("goal_slug") in g_slugs))]
item_ids = {it["item_id"] for it in items}
edges = [e for e in db["edges"] if e["from_id"] in item_ids and e["to_id"] in item_ids]
initiative_edges = [e for e in db.get("initiative_edges", []) if e["from_id"] in ini_ids and e["to_id"] in ini_ids]
goal_edges = [e for e in db.get("goal_edges", []) if e["from_id"] in g_ids and e["to_id"] in g_ids]
print(json.dumps({"goals": goals, "initiatives": inis, "items": items, "edges": edges, "initiative_edges": initiative_edges, "goal_edges": goal_edges}))
PY
;;
  *"with target_goal as"*) python3 - "$T/goals_state" "$T/goal_details" "\$@" <<'PY'
import json, sys
goals = json.load(open(sys.argv[1]))
details = json.load(open(sys.argv[2]))
args = sys.argv[3:]
gid = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("id="):
        gid = args[i + 1].split("=", 1)[1]
goal = next((g for g in goals if g["goal_id"] == gid or g["slug"] == gid), None)
if not goal:
    print("null")
else:
    extra = details.get(goal["goal_id"], {})
    print(json.dumps({
        "goal": {
            "goal_id": goal["goal_id"],
            "project_id": goal["project_id"],
            "slug": goal["slug"],
            "title": goal["title"],
            "metric": goal.get("metric", ""),
            "horizon": goal.get("horizon", ""),
            "priority": goal["priority"],
        },
        "key_results": goal.get("key_results", []),
        "items_split": goal.get("items_split", {"landed": 0, "remaining": 0, "blocked": 0}),
        "allocation": goal["allocation"],
        "initiatives": extra.get("initiatives", goal["initiatives"]["items"]),
        "in_flight": extra.get("in_flight", []),
        "waiting_items": [w for w in extra.get("waiting_items", []) if w.get("status") != "blocked"],
        "blocked_items": extra.get("blocked_items", [w for w in extra.get("waiting_items", []) if w.get("status") == "blocked"]),
    }))
PY
;;
  *"from lung.goals"*) cat "$T/goals" ;;
  *"from lung.initiatives ini"*) python3 - "$T/graveyard" "\$@" <<'PY'
import json, sys
entries = json.load(open(sys.argv[1]))
args = sys.argv[2:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
limit = int(vars_map.get("limit", "20"))
offset = int(vars_map.get("offset", "0"))
kind = vars_map.get("kind", "").strip().lower()
qf = vars_map.get("q", "").strip().lower()
filtered = []
for e in entries:
    if kind and e.get("kind", "").lower() != kind:
        continue
    if qf:
        hay = f"{e.get('title','')} {e.get('ref','')} {e.get('why','')} {e.get('status','')}".lower()
        if qf not in hay:
            continue
    filtered.append(e)
filtered.sort(key=lambda e: (-e.get("died_at", 0), e.get("kind", ""), e.get("ref", "")))
print(json.dumps({"entries": filtered[offset:offset + limit], "total": len(filtered), "limit": limit, "offset": offset}))
PY
;;
  *"from lung.initiatives"*) cat "$T/initiatives" ;;
  *"insert into lung.ask_answers"*) python3 - "$T/ask_state" "\$@" <<'PY'
import json, sys
path = sys.argv[1]
asks = json.load(open(path))
vars_map = {}
args = sys.argv[2:]
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
aid = vars_map.get("ask_id", "")
choice = vars_map.get("choice", "")
note = vars_map.get("note", "")
if aid not in asks:
    print(json.dumps({"found": False, "prior_status": None, "ok": False, "ask_id": aid, "answer_id": None, "status": None, "stage": None, "choice": None, "note": None, "version": None}))
else:
    cur = asks[aid]
    if cur["status"] != "open":
        print(json.dumps({"found": True, "prior_status": cur["status"], "ok": False, "ask_id": aid, "answer_id": None, "status": None, "stage": None, "choice": None, "note": None, "version": None}))
    else:
        cur["status"] = "answered"
        cur["stage"] = "authorized"
        cur["version"] = cur.get("version", 1) + 1
        json.dump(asks, open(path, "w"))
        print(json.dumps({"found": True, "prior_status": "open", "ok": True, "ask_id": aid, "answer_id": "ans-1", "status": "answered", "stage": "authorized", "choice": choice, "note": note, "version": cur["version"]}))
PY
;;
  *"left join lung.asks a"*) python3 - "$T/ask_detail" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
aid = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("id="):
        aid = args[i + 1].split("=", 1)[1]
print(json.dumps(db.get(aid, None)))
PY
;;
  *"from lung.asks"*) cat "$T/asks" ;;
  *"from lung.decisions"*) cat "$T/decisions" ;;
  *"from lung.steward_cursors sc"*) python3 - "$T/steward_reports_all" "$T/steward_cursors" "\$@" <<'PY'
import json, sys
reports = json.load(open(sys.argv[1]))
cursors = json.load(open(sys.argv[2]))
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
proj = vars_map.get("project", "").strip()
steward_id = vars_map.get("steward_id", "").strip()
status = vars_map.get("status", "").strip().lower()
qf = vars_map.get("q", "").strip().lower()
limit = int(vars_map.get("limit", "20"))
offset = int(vars_map.get("offset", "0"))

filtered_reports = []
for r in reports:
    if proj and r.get("project") != proj and r.get("project_id") != proj:
        continue
    if steward_id and r.get("steward_identity_id") != steward_id and r.get("steward") != steward_id:
        continue
    rb = r.get("report_body") or {}
    if status and str(rb.get("status", "")).lower() != status:
        continue
    if qf:
        hay = f"{r.get('summary_text','')} {r.get('narrative','')} {r.get('steward','')} {r.get('project') or ''} {r.get('recipient','')}".lower()
        if qf not in hay:
            continue
    filtered_reports.append(r)
filtered_reports.sort(key=lambda r: (r.get("reported_at", 0), r.get("report_id", "")), reverse=True)

filtered_cursors = []
for c in cursors:
    if proj and c.get("project") != proj and c.get("project_id") != proj:
        continue
    if steward_id and c.get("steward_identity_id") != steward_id and c.get("steward") != steward_id:
        continue
    filtered_cursors.append(c)

print(json.dumps({
    "reports": filtered_reports[offset:offset + limit],
    "cursors": filtered_cursors,
    "total": len(filtered_reports),
    "limit": limit,
    "offset": offset,
}))
PY
;;
  *"from lung.steward_reports"*) python3 - "$T/steward_reports" "\$@" <<'PY'
import json, sys
reports = json.load(open(sys.argv[1]))
args = sys.argv[2:]
proj = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("project="):
        proj = args[i + 1].split("=", 1)[1]
if proj:
    reports = [r for r in reports if r.get("project") == proj or r.get("project_id") == proj]
reports.sort(key=lambda r: (r.get("reported_at", 0), r.get("report_id", "")), reverse=True)
seen = set()
dedup = []
for r in reports:
    key = (r.get("project_id"), r.get("steward"))
    if key in seen:
        continue
    seen.add(key)
    dedup.append(r)
print(json.dumps({"report": dedup[0] if dedup else None, "reports": dedup}))
PY
;;
  *"from lung.project_providers"*) cat "$T/providers" ;;
  *"from lung.project_model_routes"*) cat "$T/routes" ;;
  *"left join lung.incidents inc"*) python3 - "$T/incident_detail" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
inc_id = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("id="):
        inc_id = args[i + 1].split("=", 1)[1]
print(json.dumps(db.get(inc_id, None)))
PY
;;
  *"lung.scope_projection"*) python3 - "$T/scope_data" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
args = sys.argv[2:]
sid = ""
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and args[i + 1].startswith("id="):
        sid = args[i + 1].split("=", 1)[1]
if sid and not any(n["scope_id"] == sid or n["slug"] == sid for n in db["nodes"]):
    print("null")
else:
    print(json.dumps(db))
PY
;;
  *"public.lung_gateway_project_read("*)
    if [ -e "$T/read-grant" ]; then echo true; else echo false; fi ;;
  *"from lung.principals p"*) LUNG_MOCK_SQL="\$q" python3 - "$T/principals_db" "$T/rls_log" "\$@" <<'PY'
import json, sys
db = json.load(open(sys.argv[1]))
rls_log = sys.argv[2]
import os
sql = os.environ.get("LUNG_MOCK_SQL", "")
if "set_config('app.principal_id'" in sql:
    with open(rls_log, "a") as lf:
        lf.write(sql + "\n---\n")
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
if "supabase_uid" in sql:
    sub = vars_map.get("sub", "")
    email = vars_map.get("email", "").lower()
    hit = None
    for p in db["principals"]:
        if p.get("supabase_uid") == sub or (email and (p.get("email") or "").lower() == email):
            hit = p
            break
    print(json.dumps(hit) if hit else "")
else:
    print(json.dumps({"principals": db["principals"], "scopes": db["scopes"], "audit": db["audit"]}))
PY
;;
  *"insert into lung.principals"*) LUNG_MOCK_SQL="\$q" python3 - "$T/principals_db" "$T/rls_log" "\$@" <<'PY'
import json, sys, uuid
db = json.load(open(sys.argv[1]))
rls_log = sys.argv[2]
import os
sql = os.environ.get("LUNG_MOCK_SQL", "")
with open(rls_log, "a") as lf:
    lf.write(sql + "\n---\n")
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
pid = str(uuid.uuid4())
scope_id = vars_map.get("scope_id", "")
role = vars_map.get("role", "viewer")
mems = []
if scope_id:
    sc = next((s for s in db["scopes"] if s["scope_id"] == scope_id), {"slug": scope_id, "title": scope_id})
    mems.append({"membership_id": str(uuid.uuid4()), "scope_id": scope_id, "scope_slug": sc["slug"], "scope_title": sc["title"], "role": role})
p = {
    "principal_id": pid,
    "tenant_id": vars_map.get("tenant_id", "00000000-0000-0000-0000-000000000000"),
    "kind": vars_map.get("kind", "human"),
    "status": "invited",
    "display_name": vars_map.get("display_name", "User"),
    "email": vars_map.get("email", "") or None,
    "provider": None,
    "created_at": "2026-12-01T00:00:00Z",
    "updated_at": "2026-12-01T00:00:00Z",
    "memberships": mems,
}
db["principals"].append(p)
db["audit"].insert(0, {"audit_id": str(uuid.uuid4()), "tenant_id": p["tenant_id"], "actor_id": vars_map.get("actor_id") or None, "actor_name": "Owner", "target_id": pid, "target_name": p["display_name"], "scope_id": scope_id or None, "scope_slug": None, "action_kind": "invite", "decision": "grant", "reason": "principal invited", "created_at": "2026-12-01T00:00:00Z"})
json.dump(db, open(sys.argv[1], "w"))
print(json.dumps({"principal": p}))
PY
;;
  *"insert into lung.scope_memberships"*) LUNG_MOCK_SQL="\$q" python3 - "$T/principals_db" "$T/rls_log" "\$@" <<'PY'
import json, sys, uuid
db = json.load(open(sys.argv[1]))
rls_log = sys.argv[2]
import os
sql = os.environ.get("LUNG_MOCK_SQL", "")
with open(rls_log, "a") as lf:
    lf.write(sql + "\n---\n")
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
pid = vars_map["principal_id"]
sid = vars_map["scope_id"]
role = vars_map["role"]
p = next((x for x in db["principals"] if x["principal_id"] == pid), None)
if not p:
    print(json.dumps({"found": False, "last_owner_protected": False, "membership": None}))
    sys.exit(0)
cur_m = next((m for m in p["memberships"] if m["scope_id"] == sid), None)
other_owners = sum(1 for op in db["principals"] if op["principal_id"] != pid and op["status"] == "active" and any(m["scope_id"] == sid and m["role"] == "owner" for m in op["memberships"]))
if cur_m and cur_m["role"] == "owner" and role != "owner" and other_owners == 0:
    print(json.dumps({"found": True, "last_owner_protected": True, "membership": None}))
    sys.exit(0)
sc = next((s for s in db["scopes"] if s["scope_id"] == sid), {"slug": sid, "title": sid})
if cur_m:
    cur_m["role"] = role
    mem = cur_m
else:
    mem = {"membership_id": str(uuid.uuid4()), "scope_id": sid, "scope_slug": sc["slug"], "scope_title": sc["title"], "role": role}
    p["memberships"].append(mem)
json.dump(db, open(sys.argv[1], "w"))
print(json.dumps({"found": True, "last_owner_protected": False, "membership": mem}))
PY
;;
  *"update lung.principals p"*) LUNG_MOCK_SQL="\$q" python3 - "$T/principals_db" "$T/rls_log" "\$@" <<'PY'
import json, sys, uuid
db = json.load(open(sys.argv[1]))
rls_log = sys.argv[2]
import os
sql = os.environ.get("LUNG_MOCK_SQL", "")
with open(rls_log, "a") as lf:
    lf.write(sql + "\n---\n")
args = sys.argv[3:]
vars_map = {}
for i, a in enumerate(args):
    if a == "-v" and i + 1 < len(args) and "=" in args[i + 1]:
        k, v = args[i + 1].split("=", 1)
        vars_map[k] = v
pid = vars_map["principal_id"]
status = vars_map["status"]
p = next((x for x in db["principals"] if x["principal_id"] == pid), None)
if not p:
    print(json.dumps({"found": False, "last_owner_protected": False, "principal": None}))
    sys.exit(0)
sole_owner = False
for m in p["memberships"]:
    if m["role"] == "owner":
        sid = m["scope_id"]
        other_owners = sum(1 for op in db["principals"] if op["principal_id"] != pid and op["status"] == "active" and any(om["scope_id"] == sid and om["role"] == "owner" for om in op["memberships"]))
        if other_owners == 0:
            sole_owner = True
if status != "active" and sole_owner:
    print(json.dumps({"found": True, "last_owner_protected": True, "principal": None}))
    sys.exit(0)
p["status"] = status
db["audit"].insert(0, {"audit_id": str(uuid.uuid4()), "tenant_id": p["tenant_id"], "actor_id": vars_map.get("actor_id") or None, "actor_name": "Owner", "target_id": pid, "target_name": p["display_name"], "scope_id": None, "scope_slug": None, "action_kind": "set_status", "decision": "allow" if status == "active" else "revoke", "reason": f"status set to {status}", "created_at": "2026-12-01T00:00:00Z"})
json.dump(db, open(sys.argv[1], "w"))
print(json.dumps({"found": True, "last_owner_protected": False, "principal": p}))
PY
;;
  *"lung.cancel("*) cat "$T/cancel_ans" ;;
  *"begin;"*) cat "$T/sql_log" >/dev/null 2>&1 || true; echo "COMMIT" ;;
esac
PSQL
chmod +x "$T/bin/psql"

printf '{"msg_id":1,"gen":0,"visible":true,"exhausted":false,"host":null,"enq_at":1000,"vt_at":1000,"db_now":2000,"body":{"id":"a","deps":[],"keys":[],"class":"impl","needs":["lean"],"project":"p","retries":1,"priority":5,"intent":"first"}}
' > "$T/snapshot"
printf '{"msg_id":10,"id":"d","gen":1,"host":"h1","at":1000,"body":{"outcome":"landed","kind":"verified","landedSha":"abc1234","project":"p","spentPico":5,"wallS":7}}
' > "$T/outcomes"
cat > "$T/today_summary" <<'JSON'
{"active":0,"idle_paused":0,"total_slots":13,"fleet_status":"Queue empty","in_flight":[],"landed_24h":0,"blocked_24h":0,"spend_24h_pico":"0","open_asks_count":1,"open_asks":[{"kind":"ask","id":"A-1","title":"Approve?","reason_code":"clarification","priority_rank":0}],"recent_blocks":[{"kind":"block","id":"b-old","title":"Old raw block","project":"p","at":999,"block_kind":"runFailed"}],"self_healing":[{"kind":"incident","incident_id":"inc-1","pattern_key":"runFailed:leaseLapsed","title":"Worker lease lapses","status":"resolved","occurrence_count":1,"fix_item_id":"fix-1","resolved_by_commit":"abc9999","at":1020},{"kind":"auto_remediation","item_id":"00000000-0000-7000-8000-000000000102","item_slug":"fix-retry-1","item_title":"Retry build","supersedes_item_id":"00000000-0000-7000-8000-000000000101","supersedes_item_slug":"fix-orig-1","supersedes_item_title":"Original build","resolved_by_item_id":null,"resolved_by_commit":null,"remediation_note":"auto-retry runFailed","status":"queued","at":1015}],"portfolio":[{"key":"p","row":{"project":"p","ready":1,"held":0,"blocked":0,"running":0,"spent_pico":"0","budget_pico":null,"alerts":0}}]}
JSON
cat > "$T/kpi_detail" <<'JSON'
{"landed":{"kind":"landed","items":[{"id":"d","project":"p","goal":"P0","title":"Shipped feature d","host":"h1","outcome":"landed","outcome_kind":"verified","landed_sha":"abc1234","spent_pico":"500000000000","wall_seconds":7,"at":1000,"incident_id":null}],"failure_kinds":[],"total_spend_pico":"1500000000000","spend_by_project":[],"spend_by_goal":[],"spend_by_outcome":[]},"blocked":{"kind":"blocked","items":[{"id":"a","project":"p","goal":"P0","title":"Blocked task a","host":"h1","outcome":"blocked","outcome_kind":"runFailed","landed_sha":null,"spent_pico":"1000000000000","wall_seconds":8,"at":1001,"incident_id":"inc-1"}],"failure_kinds":[{"kind":"runFailed","count":1}],"total_spend_pico":"1500000000000","spend_by_project":[],"spend_by_goal":[],"spend_by_outcome":[]},"cost":{"kind":"cost","items":[],"failure_kinds":[],"total_spend_pico":"1500000000000","spend_by_project":[{"key":"p","count":2,"spent_pico":"1500000000000"}],"spend_by_goal":[{"key":"P0","count":2,"spent_pico":"1500000000000"}],"spend_by_outcome":[{"key":"runFailed","outcome":"blocked","count":1,"spent_pico":"1000000000000"},{"key":"verified","outcome":"landed","count":1,"spent_pico":"500000000000"}]}}
JSON
now_epoch=$(date +%s)
cat > "$T/costs_outcomes" <<JSON
[{"project":"p","route_class":"everyday","spent_pico":"1000000000000","at":$((now_epoch - 600))},{"project":"p","route_class":"frontier","spent_pico":"500000000000","at":$((now_epoch - 300))},{"project":"q","route_class":"everyday","spent_pico":"250000000000","at":$((now_epoch - 120))},{"project":"q","route_class":"fast","spent_pico":null,"at":$((now_epoch - 60))},{"project":"p","route_class":"frontier","spent_pico":"9000000000000","at":1000}]
JSON
cat > "$T/health_outcomes" <<JSON
[{"tick":$((now_epoch - 600)),"host":"h1","project":"p","outcome":"landed","kind":null,"spent_pico":"1000000000000","wall_s":10,"rounds":1,"calls":2,"prompt_tokens":100,"cached_tokens":50},{"tick":$((now_epoch - 300)),"host":"h1","project":"p","outcome":"landed","kind":null,"spent_pico":"500000000000","wall_s":30,"rounds":2,"calls":4,"prompt_tokens":300,"cached_tokens":150},{"tick":$((now_epoch - 200)),"host":"h2","project":"q","outcome":"landed","kind":null,"spent_pico":"200000000000","wall_s":50,"rounds":1,"calls":1,"prompt_tokens":null,"cached_tokens":null},{"tick":$((now_epoch - 100)),"host":"h2","project":"q","outcome":"blocked","kind":"runFailed","spent_pico":"300000000000","wall_s":10,"rounds":1,"calls":3,"prompt_tokens":200,"cached_tokens":0},{"tick":$((now_epoch - 50)),"host":"h1","project":"p","outcome":"cancelled","kind":null,"spent_pico":null,"wall_s":20,"rounds":null,"calls":null,"prompt_tokens":null,"cached_tokens":null},{"tick":$((now_epoch - 40)),"host":"h1","project":"p","outcome":"","kind":null,"spent_pico":null,"wall_s":null,"rounds":null,"calls":null,"prompt_tokens":null,"cached_tokens":null},{"tick":1000,"host":"h3","project":"p","outcome":"landed","kind":null,"spent_pico":"9000000000000","wall_s":90,"rounds":1,"calls":5,"prompt_tokens":100,"cached_tokens":100}]
JSON
cat > "$T/items_all" <<'JSON'
[{"key":"a","row":{"id":"a","project":"p","title":"first","prompt":"first\n\n## Details\n- line","state":"ready","priority":5,"class":"impl","holder":null,"deps":[],"block_kind":null,"at":1000,"spent_pico":null,"wall_seconds":null,"landed_sha":null}},{"key":"d","row":{"id":"d","project":"p","title":"","prompt":null,"state":"landed","priority":0,"class":"","holder":null,"deps":[],"block_kind":null,"at":1000,"spent_pico":"5","wall_seconds":7,"landed_sha":"abc1234"}}]
JSON
echo '{"project":"p","repoUrl":"u","version":1}' > "$T/charters/p.json"
echo '{"slug":"P0","title":"Fleet healthy","priority":0}' > "$T/goals"
echo '{"slug":"I-01","goal_slug":"P0","title":"First","status":"active","next_step":"do1","waits_on":"(none)","priority":0}' > "$T/initiatives"
echo '{"ask_id":"A-1","question":"Approve?","reason_code":"clarification","status":"open","priority_rank":0}' > "$T/asks"
printf '{"project_id":"00000000-0000-7000-8000-000000000001","project":"p","provider_ref":"api-1","provider_kind":"api-adapter","priority":0,"credential_source":"scope","credential_ref":"p-api","allowance_id":"p-usd","adapter":{},"version":1}
' > "$T/providers"
printf '{"project_id":"00000000-0000-7000-8000-000000000001","model_class":"everyday","hop_order":0,"provider_ref":"api-1","model_id":"m-1","reasoning":null,"cache_word":null,"is_default":true,"version":1}
' > "$T/routes"
printf '{"decision_id":"00000000-0000-7000-8000-000000000080","decision_number":80,"scope_type":"project","scope_id":"00000000-0000-7000-8000-000000000001","areas":["state-db"],"title":"State lives in DB","status":"accepted","decided_at":"2026-11-24T00:00:00Z","decided_by":"00000000-0000-7000-8000-000000002001","sections":{"context":"c","decision":"d","consequences":"q","open_questions":"","alternatives_considered":""},"design_doc_refs":[]}
{"decision_id":"00000000-0000-7000-8000-000000000081","decision_number":81,"scope_type":"project","scope_id":"00000000-0000-7000-8000-000000000001","areas":["gateway"],"title":"No feature flags","status":"proposed","decided_at":null,"decided_by":null,"sections":{"context":"c","decision":"d","consequences":"q","open_questions":"","alternatives_considered":""},"design_doc_refs":[]}
{"decision_id":"00000000-0000-7000-8000-000000000082","decision_number":82,"scope_type":"project","scope_id":"00000000-0000-7000-8000-000000000001","areas":["migrations"],"title":"Adopt pgroll","status":"accepted","decided_at":"2026-11-25T00:00:00Z","decided_by":"00000000-0000-7000-8000-000000002001","sections":{"context":"c","decision":"d","consequences":"q","open_questions":"","alternatives_considered":""},"design_doc_refs":[]}
' > "$T/decisions"
echo "t" > "$T/cancel_ans"
cat > "$T/item_detail" <<'JSON'
{"a":{"item":{"id":"a","slug":"a","title":"first","status":"ready","priority":5,"files":["src/main.lean"],"project":"p","initiative_slug":"I-01","initiative_title":"First","created_at":1000,"updated_at":1000},"outcome":{"msg_id":1,"host":"h1","at":1000,"outcome":"blocked","kind":"runFailed","what":"lease lapsed","landed_sha":null,"spent_pico":"12","wall_seconds":8,"cause":{"cause":"leaseLapsed"}},"lineage":[{"lineage_id":"lin-1","item_id":"a-retry","supersedes_item_id":"a","resolved_by_item_id":"a-retry","resolved_by_commit":"abc9999","remediation_note":"auto-retried","created_at":1010}],"incident":{"incident_id":"inc-1","pattern_key":"runFailed:leaseLapsed","title":"Worker lease lapses","status":"resolved","fix_item_id":"fix-1","resolved_by_commit":"abc9999"}},"blk-1":{"item":{"id":"blk-1","slug":"blk-1","title":"Blocked task","status":"blocked","priority":1,"files":["impl/Main.lean"],"project":"p","initiative_slug":null,"initiative_title":null,"created_at":1400,"updated_at":1400},"outcome":{"msg_id":2,"host":"h1","at":1405,"outcome":"blocked","kind":"runFailed","what":"build failed","landed_sha":null,"spent_pico":"10","wall_seconds":5,"cause":null},"lineage":[],"incident":null},"live-claimed":{"item":{"id":"live-claimed","slug":"live-claimed","title":"Implement live item lookup","status":"claimed","priority":2,"files":[],"project":"p","initiative_slug":null,"initiative_title":null,"created_at":1500,"updated_at":1500,"host":"worker-1","holder":"worker-1","lease_age_seconds":42,"prompt":"Implement live item lookup\nFull details here","intent":"Implement live item lookup\nFull details here","deps":["dep-1"],"class":"impl","enqueued_at":1500,"vt":2100},"outcome":null,"lineage":[],"incident":null}}
JSON
jq '.paired={item:{id:"paired",slug:"paired",title:"paired",project:"p",status:"landed",created_at:990,enqueued_at:1000,updated_at:1512},outcome:{at:1512,outcome:"landed",kind:"verified",landed_sha:"abc1234",wall_seconds:512,stages_s:{prebuild:303,agent:36,validate:164}},follow_up:{at:1513,generation:"1",outcome:"blocked",kind:"outcome_wake"}}' "$T/item_detail" > "$T/paired"
mv "$T/paired" "$T/item_detail"
cat > "$T/flight_detail" <<'JSON'
{"a":{"run_id":"a","item":{"id":"a","slug":"a","title":"first","status":"ready","project":"p","created_at":1000,"updated_at":1010,"holder":null},"queue_events":[{"msg_id":1,"gen":1,"archived":true,"enqueued_at":1002,"vt":1302,"intent":"first"}],"holds":[{"msg_id":1,"gen":1,"host":"h1","at":1005}],"outcomes":[{"msg_id":1,"gen":1,"host":"h1","at":1008,"outcome":"blocked","kind":"runFailed","what":"lease lapsed","landed_sha":null,"spent_pico":"1200000000000","wall_seconds":8}],"lineage":[{"lineage_id":"lin-1","item_id":"a-retry","supersedes_item_id":"a","resolved_by_item_id":"a-retry","resolved_by_commit":"abc9999","remediation_note":"auto-retried","created_at":1010}],"incident":{"incident_id":"inc-1","pattern_key":"runFailed:leaseLapsed","title":"Worker lease lapses","status":"resolved","fix_item_id":"fix-1","resolved_by_commit":"abc9999","created_at":1009}},"live-claimed":{"run_id":"live-claimed","item":{"id":"live-claimed","slug":"live-claimed","title":"Implement live item lookup","status":"running","project":"p","created_at":1500,"updated_at":1500,"holder":"worker-1"},"queue_events":[{"msg_id":2,"gen":1,"archived":false,"enqueued_at":1501,"vt":2100,"intent":"Implement live item lookup"}],"holds":[{"msg_id":2,"gen":1,"host":"worker-1","at":1502}],"outcomes":[],"lineage":[],"incident":null}}
JSON
cat > "$T/incident_detail" <<'JSON'
{"inc-1":{"incident":{"incident_id":"inc-1","pattern_key":"runFailed:leaseLapsed","title":"Worker lease lapses","status":"resolved","fix_item_id":"fix-1","resolved_by_commit":"abc9999","created_at":900,"resolved_at":1020},"occurrences":[{"occurrence_id":"occ-1","q":"pool","msg_id":1,"item_id":"a","created_at":1000}],"fix_item":{"item_id":"fix-1","slug":"fix-1","title":"Harden lease renewal","status":"landed"}}}
JSON
cat > "$T/initiative_detail" <<'JSON'
{"I-01":{"initiative":{"initiative_id":"ini-1","slug":"I-01","goal_slug":"P0","title":"First","summary":"active","status":"waiting_decision","next_step":"wait_for_ask","next_step_note":"Waiting for decision","waiting_on_kind":"ask","waiting_on_ref":"A-1","waiting_ask_id":"A-1","priority":0,"progress_evidence":[]},"items":[{"item_id":"a","slug":"a","title":"first","status":"ready","priority":5}],"open_asks":[{"ask_id":"A-1","question":"Approve?","reason_code":"clarification","why_yours":"Policy gate","worst_consequence":{"cost":"low"},"options":[{"id":"approve","label":"Approve"}],"silence_default":"wait","status":"open","stage":"proposed","floored":false,"priority_rank":0}]}}
JSON
cat > "$T/ask_detail" <<'JSON'
{"A-1":{"ask_id":"A-1","question":"Approve?","reason_code":"clarification","why_yours":"Policy gate","worst_consequence":{"cost":"low"},"options":[{"id":"approve","label":"Approve","recommended":true},{"id":"decline","label":"Decline"}],"silence_default":"wait","evidence_refs":{"project":"p"},"status":"open","stage":"proposed","floored":false,"priority_rank":0,"version":1,"created_at":1000,"updated_at":1000}}
JSON
cat > "$T/ask_state" <<'JSON'
{"A-1":{"status":"open","stage":"proposed","version":1}}
JSON
cat > "$T/goals_state" <<'JSON'
[{"goal_id":"g-1","project_id":"00000000-0000-7000-8000-000000000001","slug":"P0","title":"Fleet healthy","metric":"100% green","horizon":"Q4","priority":0,"key_results":[{"kr_id":"kr-1","metric_key":"block_rate_pm","label":"Block rate","comparator":"<=","target":50,"current":370,"unit":"permille","status":"red","priority":0},{"kr_id":"kr-2","metric_key":"p50_tier1_seconds","label":"Tier 1 p50","comparator":"<=","target":60,"current":18,"unit":"s","status":"met","priority":1}],"items_split":{"landed":4,"remaining":2,"blocked":1},"initiatives":{"total":1,"by_status":{"proposed":0,"active":1,"waiting_decision":0,"blocked":0,"paused":0,"completed":0,"abandoned":0},"items":[{"initiative_id":"ini-1","slug":"I-01","title":"First","status":"active","next_step":"dispatch_ready","items_split":{"landed":4,"remaining":2,"blocked":1},"priority":0}]},"allocation":{"active_workers":1,"queued_items":2,"spend_24h_pico":"1500000000000","spend_7d_pico":"5000000000000"}}]
JSON
cat > "$T/backlog_items" <<'JSON'
{"items":[{"item_id":"it-1","slug":"dag-base","title":"Base schema","status":"landed","priority":0,"files":["pool/sql/plan.sql"],"project":"p","initiative_id":"ini-1","initiative_slug":"I-01","initiative_title":"First","holder":null,"queue_state":null},{"item_id":"it-2","slug":"dag-mid","title":"Gateway route","status":"claimed","priority":1,"files":["gateway/server.ts"],"project":"p","initiative_id":"ini-1","initiative_slug":"I-01","initiative_title":"First","holder":"h1","queue_state":"claimed"},{"item_id":"it-3","slug":"dag-leaf","title":"UI panel","status":"ready","priority":2,"files":["ui/src/lib/GoalDetailView.svelte"],"project":"p","initiative_id":"ini-1","initiative_slug":"I-01","initiative_title":"First","holder":null,"queue_state":null},{"item_id":"it-4","slug":"dag-free","title":"Independent task","status":"ready","priority":3,"files":["README.md"],"project":"p","initiative_id":"ini-1","initiative_slug":"I-01","initiative_title":"First","holder":null,"queue_state":null}],"edges":[{"item_id":"it-2","depends_on_item_id":"it-1"},{"item_id":"it-3","depends_on_item_id":"it-2"}]}
JSON
cat > "$T/causality" <<'JSON'
{"goals":[{"goal_id":"g-0","slug":"ROOT","title":"Portfolio healthy","priority":0,"project":"p"},{"goal_id":"g-1","slug":"P0","title":"Fleet healthy","priority":1,"project":"p"}],"initiatives":[{"initiative_id":"ini-1","slug":"I-01","title":"First","status":"active","next_step":"plan_items","waiting_on_kind":"none","waiting_on_ref":"","waiting_ask_id":null,"priority":0,"goal_slug":"P0","goal_title":"Fleet healthy","project":"p","rests_on":[],"unlocks":[{"kind":"initiative","id":"ini-2","slug":"I-02","title":"Second","status":"proposed"}]},{"initiative_id":"ini-2","slug":"I-02","title":"Second","status":"proposed","next_step":"wait_for_upstream","waiting_on_kind":"upstream_project","waiting_on_ref":"I-01","waiting_ask_id":null,"priority":1,"goal_slug":"P0","goal_title":"Fleet healthy","project":"p","rests_on":[{"kind":"initiative","id":"ini-1","slug":"I-01","title":"First","status":"active"}],"unlocks":[]}],"items":[{"item_id":"it-dep","slug":"it-dep","title":"Upstream dep","status":"claimed","priority":0,"initiative_id":"ini-1","initiative_slug":"I-01","goal_slug":"P0","project":"p","holder":"h1","lease_age_seconds":42,"rests_on":[],"unlocks":[{"kind":"item","id":"it-wait","slug":"it-wait","title":"Waiting work item","status":"ready"}]},{"item_id":"it-wait","slug":"it-wait","title":"Waiting work item","status":"ready","priority":1,"initiative_id":"ini-2","initiative_slug":"I-02","goal_slug":"P0","project":"p","holder":null,"lease_age_seconds":null,"rests_on":[{"kind":"item","id":"it-dep","slug":"it-dep","title":"Upstream dep","status":"claimed"}],"unlocks":[]},{"item_id":"it-solo","slug":"it-solo","title":"Standalone item","status":"ready","priority":2,"initiative_id":"","initiative_slug":"","goal_slug":"","project":"p","holder":null,"lease_age_seconds":null,"rests_on":[],"unlocks":[]}],"edges":[{"from_id":"it-dep","to_id":"it-wait","kind":"rests_on","blocking":true,"from_status":"claimed","to_status":"ready","cross_initiative":true,"standalone":false},{"from_id":"it-dep","to_id":"it-solo","kind":"rests_on","blocking":true,"from_status":"claimed","to_status":"ready","cross_initiative":true,"standalone":true}],"initiative_edges":[{"from_id":"ini-1","to_id":"ini-2","kind":"rests_on","blocking":true,"from_status":"active","to_status":"proposed","item_edge_count":1,"blocking_item_count":1}],"goal_edges":[{"from_id":"g-1","to_id":"g-0","kind":"contributes_to","weight":1.0,"from_slug":"P0","to_slug":"ROOT","blocking":false}]}
JSON
cat > "$T/goal_details" <<'JSON'
{"g-1":{"initiatives":[{"initiative_id":"ini-1","slug":"I-01","title":"First","status":"active","next_step":"dispatch_ready","items_split":{"landed":4,"remaining":2,"blocked":1},"waiting_on_kind":"none","waiting_ask_id":null,"priority":0}],"in_flight":[{"item_id":"it-run","slug":"it-run","title":"Running work item","host":"h1","age_seconds":42,"initiative_slug":"I-01"}],"waiting_items":[{"item_id":"it-wait","slug":"it-wait","title":"Waiting work item","status":"ready","priority":1,"initiative_slug":"I-01","rests_on":[{"item_id":"it-dep","slug":"it-dep","title":"Upstream dep","status":"claimed"}],"unlocks":[{"item_id":"it-next","slug":"it-next","title":"Downstream work","status":"draft"}]},{"item_id":"it-blk","slug":"it-blk","title":"Historical blocked item","status":"blocked","priority":2,"initiative_slug":"I-01","rests_on":[],"unlocks":[]}]}}
JSON
cat > "$T/steward_reports" <<'JSON'
[{"report_id":"rep-1","project_id":"00000000-0000-7000-8000-000000000001","project":"p","steward":"steward:p","steward_identity_id":"00000000-0000-7000-8000-000000000601","recipient":"owner","summary_text":"2 landed, 1 waiting on ask","narrative":"### Summary\n- Landed `d`\n- Waiting on **A-1**","reported_at":1700000100,"mentioned_refs":[{"kind":"initiative","id":"I-01","label":"First"},{"kind":"decision","id":"80","label":"#0080"},{"kind":"incident","id":"inc-1","label":"Worker lease lapses"}]},{"report_id":"rep-2","project_id":"00000000-0000-7000-8000-000000000002","project":"q","steward":"steward:q","steward_identity_id":"00000000-0000-7000-8000-000000000602","recipient":"owner","summary_text":"All quiet on q","narrative":"### Assessment\nScope `q` is healthy.","reported_at":1700000050,"mentioned_refs":[]}]
JSON
cat > "$T/steward_reports_all" <<'JSON'
[{"report_id":"rep-1","project_id":"00000000-0000-7000-8000-000000000001","project":"p","steward":"steward:p","steward_identity_id":"00000000-0000-7000-8000-000000000601","recipient":"owner","summary_text":"2 landed, 1 waiting on ask","narrative":"### Summary\n- Landed `d`\n- Waiting on **A-1**","report_body":{"status":"active","steward":"steward:p","landed":2},"cursor_outcome_at_us":1700000090000000,"cursor_outcome_msg_id":42,"reported_at":1700000100,"mentioned_refs":[{"kind":"initiative","id":"I-01","label":"First"},{"kind":"decision","id":"80","label":"#0080"},{"kind":"incident","id":"inc-1","label":"Worker lease lapses"}]},{"report_id":"rep-0","project_id":"00000000-0000-7000-8000-000000000001","project":"p","steward":"steward:p","steward_identity_id":"00000000-0000-7000-8000-000000000601","recipient":"owner","summary_text":"Initial p report","narrative":"Started p.","report_body":{"status":"quiet","steward":"steward:p"},"cursor_outcome_at_us":1700000010000000,"cursor_outcome_msg_id":10,"reported_at":1700000020,"mentioned_refs":[]},{"report_id":"rep-2","project_id":"00000000-0000-7000-8000-000000000002","project":"q","steward":"steward:q","steward_identity_id":"00000000-0000-7000-8000-000000000602","recipient":"owner","summary_text":"All quiet on q","narrative":"### Assessment\nScope `q` is healthy.","report_body":{"status":"quiet","steward":"steward:q"},"cursor_outcome_at_us":1700000040000000,"cursor_outcome_msg_id":15,"reported_at":1700000050,"mentioned_refs":[]}]
JSON
cat > "$T/steward_cursors" <<'JSON'
[{"project_id":"00000000-0000-7000-8000-000000000001","project":"p","steward_identity_id":"00000000-0000-7000-8000-000000000601","steward":"steward:p","last_seen_outcome_at":"2026-11-20T00:01:30Z","last_seen_outcome_msg_id":42,"last_seen_ask_at":"2026-11-20T00:01:00Z","last_reported_at":"2026-11-20T00:01:40Z","last_reported_status":"active","updated_at":"2026-11-20T00:01:40Z"},{"project_id":"00000000-0000-7000-8000-000000000002","project":"q","steward_identity_id":"00000000-0000-7000-8000-000000000602","steward":"steward:q","last_seen_outcome_at":"2026-11-20T00:00:40Z","last_seen_outcome_msg_id":15,"last_seen_ask_at":"2026-11-20T00:00:00Z","last_reported_at":"2026-11-20T00:00:50Z","last_reported_status":"quiet","updated_at":"2026-11-20T00:00:50Z"}]
JSON
cat > "$T/graveyard" <<'JSON'
[{"kind":"initiative","id":"ini-old","ref":"I-00","title":"Legacy polling loop","status":"abandoned","why":"Replaced by event-driven pgmq wakes","superseded_by":"I-01","project":"p","died_at":1700000050},{"kind":"decision","id":"dec-12","ref":"#0012","title":"Ephemeral PR branches","status":"superseded","why":"Topology B direct landing eliminated PR queue contention","superseded_by":"#0013","project":null,"died_at":1700000040},{"kind":"incident","id":"inc-1","ref":"runFailed:leaseLapsed","title":"Worker lease lapses","status":"resolved","why":"Resolved by commit abc9999","superseded_by":"abc9999","project":null,"died_at":1700000030}]
JSON
cat > "$T/principals_db" <<'JSON'
{"principals":[{"principal_id":"00000000-0000-7000-8000-000000002001","tenant_id":"00000000-0000-7000-8000-000000000001","kind":"human","status":"active","display_name":"Owner User","email":"owner@example.com","provider":"google","supabase_uid":"sub-owner-1","created_at":"2026-12-01T00:00:00Z","updated_at":"2026-12-01T00:00:00Z","memberships":[{"membership_id":"00000000-0000-7000-8000-000000003001","scope_id":"00000000-0000-7000-8000-000000000101","scope_slug":"fleet","scope_title":"Fleet Portfolio","role":"owner"}]},{"principal_id":"00000000-0000-7000-8000-000000002002","tenant_id":"00000000-0000-7000-8000-000000000001","kind":"human","status":"invited","display_name":"Invited User","email":"invited@example.com","provider":"github","supabase_uid":"sub-invited-1","created_at":"2026-12-01T00:00:00Z","updated_at":"2026-12-01T00:00:00Z","memberships":[{"membership_id":"00000000-0000-7000-8000-000000003002","scope_id":"00000000-0000-7000-8000-000000000101","scope_slug":"fleet","scope_title":"Fleet Portfolio","role":"viewer"}]}],"scopes":[{"scope_id":"00000000-0000-7000-8000-000000000101","slug":"fleet","title":"Fleet Portfolio","kind":"portfolio"}],"audit":[]}
JSON
: > "$T/rls_log"

cat > "$T/scope_data" <<'JSON'
{"root_scope_id":"sc-root","nodes":[{"scope_id":"sc-root","kind":"portfolio","slug":"fleet","title":"Fleet Portfolio","project_id":null,"budget_pico":"10000000000000","slot_cap":12,"status":"active"},{"scope_id":"sc-proj","kind":"project","slug":"p","title":"Project P","project_id":"00000000-0000-7000-8000-000000000001","budget_pico":"5000000000000","slot_cap":6,"status":"active"},{"scope_id":"sc-orphan","kind":"shared_lib","slug":"orphan-lib","title":"Orphan Lib","project_id":null,"budget_pico":null,"slot_cap":null,"status":"active"}],"edges":[{"parent_scope_id":"sc-root","child_scope_id":"sc-proj","edge_kind":"contains"}],"objective_links":[{"child_goal_id":"g-1","parent_goal_id":"g-root","child_scope_id":"sc-proj","parent_scope_id":"sc-root","link_kind":"contributes_to","weight":1.0}],"rollups":[{"scope_id":"sc-root","reachable_count":2,"queued_items":3,"active_slots":1,"deliverables_count":1},{"scope_id":"sc-proj","reachable_count":1,"queued_items":3,"active_slots":1,"deliverables_count":1},{"scope_id":"sc-orphan","reachable_count":1,"queued_items":0,"active_slots":0,"deliverables_count":0}],"deliverables":[{"deliverable_id":"del-1","item_id":"d","scope_id":"sc-proj","project_id":"00000000-0000-7000-8000-000000000001","commit_sha":"abc1234","commit_summary":"Shipped feature d","files_changed":["impl/Main.lean"],"docs_updated":["docs/plan.md"],"unlocked_items":["e"],"recorded_at":"2026-11-25T00:00:00Z"}],"pgmq_attached":true}
JSON

jq -n '{id:"h1", queue:{host:"x", port:6000, db:"d"}, fleet_bucket_seconds:100000000000}' > "$T/profile.json"

start_gateway() {
  local psql_bin=$1
  local agent_delay=${2:-0}
  env -i PATH="$T/bin:/usr/bin:/bin" HOME="$T" LUNG_HOME="$T/home"     LUNG_HOST_PROFILE="$T/profile.json" LUNG_CHARTERS_DIR="$T/charters"     LUNG_POOL_PSQL="$psql_bin" LUNG_QUEUE_BIN="$Q"     LUNG_AGENT_BIN="$T/bin/mock-agent" LUNG_SSH_BIN="$T/bin/mock-ssh" MOCK_SSH_LOG="$T/ssh.log" MOCK_SSH_JOURNALS="$T/remote-journals" LUNG_CHAT_SESSIONS_DIR="$T/chat-sessions"     MOCK_AGENT_LOG="$T/agent.log" MOCK_AGENT_DELAY="$agent_delay"     LUNG_GATEWAY_PORT=0 LUNG_GATEWAY_TENANT=acme     node --experimental-strip-types gateway/server.ts > "$T/srv.out" 2> "$T/srv.err" &
  SRV_PID=$!
  for _ in $(seq 400); do
    grep -q '^PORT ' "$T/srv.out" && break
    kill -0 "$SRV_PID" 2>/dev/null || break
    sleep 0.05
  done
  PORT=$(sed -n 's/^PORT //p' "$T/srv.out")
  [ -n "$PORT" ] || fail "gateway did not print PORT"
}

stop_gateway() {
  [ -n "$SRV_PID" ] && kill "$SRV_PID" 2>/dev/null && wait "$SRV_PID" 2>/dev/null || true
  SRV_PID=""
}

start_gateway "$T/bin/psql"

# 1. /healthz
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/healthz")
[ "$code" = 200 ] && jq -e '.ok == true and .status == "ok"' "$T/body" >/dev/null && ran_case || fail "/healthz failed ($code)"

# 2. CORS headers on localhost origin
cors=$(curl -sS -D - -o /dev/null -H "Origin: http://localhost:5173" "http://127.0.0.1:$PORT/healthz" | grep -i '^access-control-allow-origin:' | tr -d '
')
echo "$cors" | grep -qi 'http://localhost:5173' && ran_case || fail "CORS header missing for localhost:5173 ($cors)"

# 3. /v1/views/fleet.v1 (backwards-compatible + pagination + filtering)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/fleet.v1")
[ "$code" = 200 ] && jq -e '.view == "fleet.v1" and .tenant == "acme" and .freshness == "live" and (.data.sections.queue | length) == 2 and .data.total == 2 and .data.limit == 20 and .data.offset == 0 and (.data.items | length) == 2 and (.data.summary.portfolio | length) == 1' "$T/body" >/dev/null && ran_case || fail "fleet.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/fleet.v1?limit=1&offset=1&status=landed&q=d")
[ "$code" = 200 ] && jq -e '.data.total == 1 and .data.limit == 1 and .data.offset == 1 and (.data.items | length) == 0' "$T/body" >/dev/null && ran_case || fail "fleet.v1 pagination/filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/fleet.v1?status=ready")
[ "$code" = 200 ] && jq -e '.data.total == 1 and (.data.items | length) == 1 and .data.items[0].row.id == "a"' "$T/body" >/dev/null && ran_case || fail "fleet.v1 status filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/fleet.v1?limit=abc")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "fleet.v1 invalid limit did not return 400 ($code)"


# 3b. /v1/views/queue.v1 (state, block_kind, cursor filtering, BlockDigest counts, validation, 405)
cat > "$T/queue_outcomes" <<'JSON'
[
  {"msg_id":10,"id":"d","project":"p","outcome":"landed","kind":"verified","at_us":1000000000},
  {"msg_id":11,"id":"b-rf1","project":"p","outcome":"blocked","kind":"runFailed","at_us":1000001000},
  {"msg_id":12,"id":"b-rf2","project":"p","outcome":"blocked","kind":"runFailed","at_us":1000002000},
  {"msg_id":13,"id":"b-cf1","project":"q","outcome":"blocked","kind":"checksFailed","at_us":1000003000},
  {"msg_id":14,"id":"c-1","project":"p","outcome":"cancelled","kind":null,"at_us":1000004000},
  {"msg_id":null,"id":"bad-row","project":"p","outcome":"blocked","kind":"runFailed","at_us":1000005000}
]
JSON
cat > "$T/items_all" <<'JSON'
[
  {"key":"a","row":{"id":"a","project":"p","title":"first","prompt":"first\n\n## Details\n- line","state":"ready","priority":5,"class":"impl","holder":null,"deps":[],"block_kind":null,"at":1000,"spent_pico":null,"wall_seconds":null,"landed_sha":null}},
  {"key":"d","row":{"id":"d","project":"p","title":"","prompt":null,"state":"landed","priority":0,"class":"","holder":null,"deps":[],"block_kind":null,"at":1000,"spent_pico":"5","wall_seconds":7,"landed_sha":"abc1234"}},
  {"key":"b-rf1","row":{"id":"b-rf1","project":"p","title":"Build failed 1","prompt":null,"state":"blocked","priority":1,"class":"impl","holder":null,"deps":[],"block_kind":"runFailed","at":1000,"spent_pico":"10","wall_seconds":5,"landed_sha":null}},
  {"key":"b-rf2","row":{"id":"b-rf2","project":"p","title":"Build failed 2","prompt":null,"state":"blocked","priority":1,"class":"impl","holder":null,"deps":[],"block_kind":"runFailed","at":1000,"spent_pico":"12","wall_seconds":6,"landed_sha":null}},
  {"key":"b-cf1","row":{"id":"b-cf1","project":"q","title":"Checks failed 1","prompt":null,"state":"blocked","priority":2,"class":"impl","holder":null,"deps":[],"block_kind":"checksFailed","at":1000,"spent_pico":"8","wall_seconds":4,"landed_sha":null}},
  {"key":"c-1","row":{"id":"c-1","project":"p","title":"Cancelled task","prompt":null,"state":"cancelled","priority":3,"class":"impl","holder":null,"deps":[],"block_kind":null,"at":1000,"spent_pico":null,"wall_seconds":null,"landed_sha":null}}
]
JSON

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/queue.v1?refresh=1")
[ "$code" = 200 ] && jq -e '
  .view == "queue.v1" and
  .tenant == "acme" and
  .freshness == "live" and
  .data.total == 6 and
  (.data.items | length) == 6 and
  .data.digest.blocked == 3 and
  .data.digest.landed == 1 and
  .data.digest.other == 1 and
  .data.digest.skipped == 1 and
  .data.digest.next_cursor == "1000004000:14" and
  .data.digest.by_kind == [{"kind":"runFailed","count":2},{"kind":"checksFailed","count":1}]
' "$T/body" >/dev/null && ran_case || fail "queue.v1 full failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/queue.v1?state=blocked&block_kind=runFailed")
[ "$code" = 200 ] && jq -e '
  .data.total == 2 and
  (.data.items | map(.row.id)) == ["b-rf1", "b-rf2"] and
  .data.filters.state == "blocked" and
  .data.filters.block_kind == "runFailed" and
  .data.digest.blocked == 3
' "$T/body" >/dev/null && ran_case || fail "queue.v1 state+block_kind filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/queue.v1?state=blocked&cursor=1000001000:11")
[ "$code" = 200 ] && jq -e '
  .data.total == 2 and
  (.data.items | map(.row.id)) == ["b-rf2", "b-cf1"] and
  .data.filters.cursor == "1000001000:11" and
  .data.digest.blocked == 2 and
  .data.digest.landed == 0 and
  .data.digest.other == 1 and
  .data.digest.skipped == 1 and
  .data.digest.next_cursor == "1000004000:14" and
  .data.digest.by_kind == [{"kind":"checksFailed","count":1},{"kind":"runFailed","count":1}]
' "$T/body" >/dev/null && ran_case || fail "queue.v1 cursor filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/queue.v1?project=p&state=blocked&cursor=1000001000:11")
[ "$code" = 200 ] && jq -e '
  .project == "p" and
  .data.total == 1 and
  .data.items[0].row.id == "b-rf2" and
  .data.digest.blocked == 1 and
  .data.digest.other == 1 and
  .data.digest.by_kind == [{"kind":"runFailed","count":1}]
' "$T/body" >/dev/null && ran_case || fail "queue.v1 project+cursor filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/queue.v1?state=bogus")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "queue.v1 invalid state did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/queue.v1?block_kind=../bad")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "queue.v1 invalid block_kind did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/queue.v1?cursor=not-a-cursor")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "queue.v1 invalid cursor did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST "http://127.0.0.1:$PORT/v1/views/queue.v1")
[ "$code" = 405 ] && jq -e '.error == "method_not_allowed"' "$T/body" >/dev/null && ran_case || fail "queue.v1 POST did not return 405 ($code)"

# 4. /v1/views/register.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1")
[ "$code" = 200 ] && jq -e '.view == "register.v1" and .freshness == "live" and (.data.goals | length) == 1 and (.data.initiatives | length) == 1 and (.data.open_asks | length) == 1' "$T/body" >/dev/null && ran_case || fail "register.v1 failed ($code): $(cat "$T/body")"

# 5. /v1/views/decisions.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions.v1")
[ "$code" = 200 ] && jq -e '.view == "decisions.v1" and .freshness == "live" and .data.open_asks[0].ask_id == "A-1"' "$T/body" >/dev/null && ran_case || fail "decisions.v1 failed ($code): $(cat "$T/body")"

# 6. /v1/views/providers.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/providers.v1")
[ "$code" = 200 ] && jq -e '.view == "providers.v1" and .freshness == "live" and .data.projects[0].project == "p"' "$T/body" >/dev/null && ran_case || fail "providers.v1 failed ($code): $(cat "$T/body")"

# 6b. /v1/views/decisions-log.v1 (backwards-compatible + pagination + filtering)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions-log.v1")
[ "$code" = 200 ] && jq -e '.view == "decisions-log.v1" and .freshness == "live" and .data.decisions[0].decision_number == 80 and .data.total == 3 and .data.limit == 20 and .data.offset == 0 and (.data.items | length) == 3' "$T/body" >/dev/null && ran_case || fail "decisions-log.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions-log.v1?limit=1&offset=1&status=accepted")
[ "$code" = 200 ] && jq -e '.data.total == 2 and .data.limit == 1 and .data.offset == 1 and (.data.items | length) == 1 and .data.items[0].decision_number == 82' "$T/body" >/dev/null && ran_case || fail "decisions-log.v1 pagination failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions-log.v1?q=GATEWAY")
[ "$code" = 200 ] && jq -e '.data.total == 1 and .data.items[0].decision_number == 81' "$T/body" >/dev/null && ran_case || fail "decisions-log.v1 q filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/decisions-log.v1?q=82")
[ "$code" = 200 ] && jq -e '.data.total == 1 and .data.items[0].decision_number == 82' "$T/body" >/dev/null && ran_case || fail "decisions-log.v1 number filter failed ($code): $(cat "$T/body")"

# 6b2. Detail views: item.v1, incident.v1, initiative.v1 (200, 400 missing param, 404 not found)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=a")
[ "$code" = 200 ] && jq -e '.view == "item.v1" and .data.item.id == "a" and .data.item.project == "p" and .data.outcome.kind == "runFailed" and (.data.lineage | length) == 1 and .data.lineage[0].resolved_by_commit == "abc9999" and .data.incident.incident_id == "inc-1"' "$T/body" >/dev/null && ran_case || fail "item.v1 failed ($code): $(cat "$T/body")"

# 6b2b. Case narrative hydration on item.v1 and incident.v1
jq -e '.data.case_narrative.headline != "" and (.data.case_narrative.stages | length) >= 4 and (.data.case_narrative.mentions | map(.kind) | index("incident")) != null and (.data.case_narrative.mentions | map(.kind) | index("commit")) != null' "$T/body" >/dev/null && ran_case || fail "item.v1 case_narrative missing/invalid: $(cat "$T/body")" 

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=paired")
[ "$code" = 200 ] && jq -e '.data.item.status=="landed" and .data.outcome.landed_sha=="abc1234" and .data.follow_up.outcome=="blocked" and
  (.data.case_narrative.stages | any(.stage=="Queued" and .at==1000) and
    any(.stage=="Landed" and .at==1512 and (.detail|contains("prebuild 303s, agent 36s, validate 164s"))) and
    any(.stage=="Follow-up Wake" and .at==1513 and .tone=="blocked"))' "$T/body" >/dev/null && ran_case || fail 'failed wake obscured the successful assignment or its timing'
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=live-claimed")
[ "$code" = 200 ] && jq -e '.view == "item.v1" and .data.item.id == "live-claimed" and .data.item.status == "claimed" and .data.item.holder == "worker-1" and .data.item.priority == 2 and .data.item.project == "p" and (.data.item.deps == ["dep-1"]) and .data.item.class == "impl" and .data.item.enqueued_at == 1500 and .data.item.vt == 2100 and .data.item.prompt == "Implement live item lookup\nFull details here" and .data.outcome == null' "$T/body" >/dev/null && ran_case || fail "item.v1 live claimed item failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "item.v1 missing id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=missing")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "item.v1 missing item did not return 404 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/incident.v1?id=inc-1")
[ "$code" = 200 ] && jq -e '.view == "incident.v1" and .data.incident.incident_id == "inc-1" and .data.incident.resolved_by_commit == "abc9999" and (.data.occurrences | length) == 1 and .data.fix_item.item_id == "fix-1"' "$T/body" >/dev/null && ran_case || fail "incident.v1 failed ($code): $(cat "$T/body")"
jq -e '.data.case_narrative.headline != "" and (.data.case_narrative.stages | length) >= 3 and (.data.case_narrative.mentions | map(.kind) | index("item")) != null' "$T/body" >/dev/null && ran_case || fail "incident.v1 case_narrative missing/invalid: $(cat "$T/body")" 

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/incident.v1?id=missing")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "incident.v1 missing incident did not return 404 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/initiative.v1?slug=I-01")
[ "$code" = 200 ] && jq -e '.view == "initiative.v1" and .data.initiative.slug == "I-01" and (.data.items | length) == 1 and (.data.open_asks | length) == 1 and .data.open_asks[0].ask_id == "A-1"' "$T/body" >/dev/null && ran_case || fail "initiative.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/initiative.v1?slug=missing")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "initiative.v1 missing slug did not return 404 ($code)"


# 6b2c. /v1/views/flight.v1 (200 chronological timeline, 200 live-claimed, 400 missing param, 404 not found)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/flight.v1?run_id=a")
[ "$code" = 200 ] && jq -e '.view == "flight.v1" and .data.run_id == "a" and .data.item_id == "a" and .data.project == "p" and .data.host == "h1" and (.data.events | length) == 6 and .data.events[0].seq == 1 and .data.events[0].kind == "created" and .data.events[1].kind == "enqueued" and .data.events[2].kind == "claimed" and .data.events[3].kind == "outcome" and .data.events[4].kind == "incident" and .data.events[5].kind == "remediation" and .data.summary.event_count == 6 and .data.summary.first_at == 1000 and .data.summary.last_at == 1010 and .data.summary.spent_pico == "1200000000000" and .data.summary.spent_usd == "$1.20" and .data.summary.wall_seconds == 8' "$T/body" >/dev/null && ran_case || fail "flight.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/flight.v1?id=live-claimed")
[ "$code" = 200 ] && jq -e '.view == "flight.v1" and .data.run_id == "live-claimed" and .data.host == "worker-1" and (.data.events | length) == 3 and .data.events[2].kind == "claimed" and .data.summary.spent_pico == null' "$T/body" >/dev/null && ran_case || fail "flight.v1 live-claimed failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/flight.v1")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "flight.v1 missing run_id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/flight.v1?run_id=missing")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "flight.v1 missing run did not return 404 ($code)"

# 6b3. /v1/views/ask.v1 (200, 400, 404)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/ask.v1?id=A-1")
[ "$code" = 200 ] && jq -e '.view == "ask.v1" and .data.ask_id == "A-1" and .data.why_yours == "Policy gate" and (.data.options | length) == 2' "$T/body" >/dev/null && ran_case || fail "ask.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/ask.v1")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "ask.v1 missing id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/ask.v1?id=missing")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "ask.v1 missing ask did not return 404 ($code)"

# 6b4. /v1/views/causality.v1 (full graph + goal/initiative/standalone edge supply + project/goal filter)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/causality.v1")
[ "$code" = 200 ] && jq -e '
  .view == "causality.v1" and
  (.data.goals | length) == 2 and
  (.data.initiatives | length) == 2 and
  (.data.items | length) == 3 and
  (.data.edges | length) == 2 and
  .data.edges[0].blocking == true and
  .data.edges[0].cross_initiative == true and
  .data.edges[0].standalone == false and
  .data.edges[1].standalone == true and
  (.data.initiative_edges | length) == 1 and
  .data.initiative_edges[0].from_id == "ini-1" and
  .data.initiative_edges[0].to_id == "ini-2" and
  .data.initiative_edges[0].blocking == true and
  .data.initiative_edges[0].item_edge_count == 1 and
  .data.initiative_edges[0].blocking_item_count == 1 and
  (.data.goal_edges | length) == 1 and
  .data.goal_edges[0].from_id == "g-1" and
  .data.goal_edges[0].to_id == "g-0" and
  .data.goal_edges[0].kind == "contributes_to" and
  .data.goal_edges[0].blocking == false and
  .data.edge_supply.total_edges == 4 and
  .data.edge_supply.item_edges == 2 and
  .data.edge_supply.blocking_item_edges == 2 and
  .data.edge_supply.cross_initiative_edges == 2 and
  .data.edge_supply.standalone_edges == 1 and
  .data.edge_supply.initiative_edges == 1 and
  .data.edge_supply.blocking_initiative_edges == 1 and
  .data.edge_supply.goal_edges == 1 and
  .data.edge_supply.blocking_goal_edges == 0 and
  .data.edge_supply.standalone_items == 1 and
  .data.items[0].rests_on == [] and
  .data.items[0].unlocks[0].slug == "it-wait" and
  .data.items[1].rests_on[0].slug == "it-dep" and
  .data.items[2].initiative_id == "" and
  .data.initiatives[0].unlocks[0].slug == "I-02"
' "$T/body" >/dev/null && ran_case || fail "causality.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/causality.v1?goal=P0")
[ "$code" = 200 ] && jq -e '
  .view == "causality.v1" and
  (.data.goals | length) == 1 and
  (.data.initiatives | length) == 2 and
  (.data.items | length) == 2 and
  (.data.edges | length) == 1 and
  (.data.goal_edges | length) == 0 and
  .data.edge_supply.standalone_items == 0
' "$T/body" >/dev/null && ran_case || fail "causality.v1 goal filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/causality.v1?project=other")
[ "$code" = 200 ] && jq -e '
  .view == "causality.v1" and
  (.data.goals | length) == 0 and
  (.data.items | length) == 0 and
  (.data.edges | length) == 0 and
  (.data.initiative_edges | length) == 0 and
  (.data.goal_edges | length) == 0 and
  .data.edge_supply.total_edges == 0
' "$T/body" >/dev/null && ran_case || fail "causality.v1 project filter failed ($code): $(cat "$T/body")"



# 6b4b. /v1/views/backlog.v1 (project dependency DAG over lung.items, lung.item_deps, and live queue state)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/backlog.v1?project=p")
[ "$code" = 200 ] && jq -e '
  .view == "backlog.v1" and
  .project == "p" and
  .data.project == "p" and
  (.data.items | length) == 4 and
  (.data.edges | length) == 2 and
  .data.counts.total == 4 and
  .data.counts.landed == 1 and
  .data.counts.claimed == 1 and
  .data.counts.ready == 1 and
  .data.counts.waiting_deps == 1 and
  .data.items[1].slug == "dag-mid" and
  .data.items[1].holder == "h1" and
  .data.items[1].queue_state == "claimed" and
  .data.items[1].deps == ["dag-base"] and
  .data.items[1].unmet_deps == [] and
  .data.items[2].slug == "dag-leaf" and
  .data.items[2].unmet_deps == ["dag-mid"] and
  .data.items[2].ready_to_dispatch == false and
  .data.items[3].slug == "dag-free" and
  .data.items[3].ready_to_dispatch == true
' "$T/body" >/dev/null && ran_case || fail "backlog.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/backlog.v1?project=other")
[ "$code" = 200 ] && jq -e '.view == "backlog.v1" and .data.project == "other" and (.data.items | length) == 0 and (.data.edges | length) == 0 and .data.counts.total == 0' "$T/body" >/dev/null && ran_case || fail "backlog.v1 empty project filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/backlog.v1?project=../bad")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "backlog.v1 invalid project did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST "http://127.0.0.1:$PORT/v1/views/backlog.v1")
[ "$code" = 405 ] && jq -e '.error == "method_not_allowed"' "$T/body" >/dev/null && ran_case || fail "backlog.v1 POST did not return 405 ($code)"

# 6b5. /v1/views/scope.v1 (root, ?id=p, ?id= -> 400, ?id=missing -> 404, smells & rollups)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/scope.v1")
[ "$code" = 200 ] && jq -e '.view == "scope.v1" and .data.root_scope_id == "sc-root" and .data.selected_scope_id == "sc-root" and (.data.nodes | length) == 3 and (.data.edges | length) == 1 and (.data.objective_links | length) == 1 and (.data.deliverables | length) == 1 and .data.pgmq_attached == true and (.data.smells | map(.scope_id) | index("sc-orphan")) != null' "$T/body" >/dev/null && ran_case || fail "scope.v1 root failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/scope.v1?id=p")
[ "$code" = 200 ] && jq -e '.view == "scope.v1" and .data.selected_scope_id == "sc-proj" and .data.selected_scope.slug == "p"' "$T/body" >/dev/null && ran_case || fail "scope.v1 id=p failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/scope.v1?id=")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "scope.v1 empty id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/scope.v1?id=missing")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "scope.v1 missing did not return 404 ($code)"

# 6b5b. /v1/views/oversight.v1 (LungSpec.Ui.Oversight view model: contains-only breadcrumbs, scorecards, disjoint records, next_badges, closed drawer)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/oversight.v1?scope_id=p")
[ "$code" = 200 ] && jq -e '.view == "oversight.v1" and (.data.breadcrumbs | length) == 2 and .data.breadcrumbs[0].scope_id == "sc-root" and .data.breadcrumbs[1].scope_id == "sc-proj" and .data.breadcrumbs[1].active == true and (.data.scorecards | length) == 1 and .data.scorecards[0].kr_counts.total == 2 and (.data.records | length) == 2 and (.data.records | all(.kind == "incident_case")) and .data.next_badges[0].step == "dispatch_ready" and .data.drawer.drawer == "closed"' "$T/body" >/dev/null && ran_case || fail "oversight.v1 failed ($code): $(cat "$T/body")"

# 6b6. /v1/views/worker-tail.v1/stream (400/404 validation, local journal SSE + reasoning hydration + spend, remote SSH SSE)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/worker-tail.v1/stream?id=../bad")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "worker-tail.v1 bad id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/worker-tail.v1/stream?id=a&after_seq=abc")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "worker-tail.v1 bad after_seq did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/worker-tail.v1/stream?id=missing")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "worker-tail.v1 missing item did not return 404 ($code)"

# Local worker journal SSE
mkdir -p "$T/home/journals/local-item.journal.reasoning"
local_dig="abcdef0123456789abcdef0123456789abcdef0123456789abcdef0123456789"
printf 'Local worker reasoning step.' > "$T/home/journals/local-item.journal.reasoning/$local_dig"
cat > "$T/home/journals/local-item.journal" <<JSONL
{"seq":1,"turn":1,"kind":"thinking","text":null,"tokens":12,"digest":"$local_dig"}
{"seq":2,"turn":1,"kind":"toolCall","id":"tc-1","tool":"python","input":"print(1)"}
{"seq":3,"turn":1,"kind":"toolResult","id":"tc-1","ok":true,"output":"1\n","size":2,"pointer":null}
{"seq":4,"turn":1,"kind":"notice","text":"[internal reminder]"}
{"seq":5,"turn":1,"kind":"toolCall","id":"tc-fin","tool":"finish","input":"{\"outcome\":\"done\"}"}
{"seq":6,"turn":1,"kind":"toolResult","id":"tc-fin","ok":true,"output":"ok","size":2,"pointer":null}
{"seq":7,"turn":1,"kind":"usage","promptTokens":200,"cachedTokens":50,"outputTokens":40,"spentPico":"1500000000"}
{"seq":8,"turn":1,"kind":"assistant","text":"Finished local item."}
{"seq":9,"turn":1,"kind":"turnEnd","outcome":"answered","reason":null}
JSONL
curl -s -N --max-time 1 "http://127.0.0.1:$PORT/v1/views/worker-tail.v1/stream?id=local-item&host=localhost&after_seq=0" > "$T/worker-local.sse" || true
grep -q 'event: worker-event' "$T/worker-local.sse" && grep -q 'Local worker reasoning step.' "$T/worker-local.sse" && grep -q '"tool":"python"' "$T/worker-local.sse" && grep -q '"spent_pico":"1500000000"' "$T/worker-local.sse" && ! grep -q '"tool":"finish"' "$T/worker-local.sse" && ! grep -q '"kind":"notice"' "$T/worker-local.sse" && ran_case || fail "worker-tail.v1 local SSE failed: $(cat "$T/worker-local.sse")"

# Remote worker journal SSE via mock-ssh (resolved via DB host=worker-1 on live-claimed)
mkdir -p "$T/remote-journals/live-claimed.journal.reasoning"
remote_dig="1111111111111111111111111111111111111111111111111111111111111111"
printf 'Remote worker reasoning step.' > "$T/remote-journals/live-claimed.journal.reasoning/$remote_dig"
cat > "$T/remote-journals/live-claimed.journal" <<JSONL
{"seq":1,"turn":1,"kind":"thinking","text":null,"tokens":20,"digest":"$remote_dig"}
{"seq":2,"turn":1,"kind":"toolCall","id":"tc-r1","tool":"python","input":"ls()"}
{"seq":3,"turn":1,"kind":"usage","promptTokens":300,"cachedTokens":100,"outputTokens":60,"spentPico":"2500000000"}
JSONL
curl -s -N --max-time 1 "http://127.0.0.1:$PORT/v1/views/worker-tail.v1/stream?id=live-claimed&after_seq=0" > "$T/worker-remote.sse" || true
grep -q 'event: worker-event' "$T/worker-remote.sse" && grep -q '"host":"worker-1"' "$T/worker-remote.sse" && grep -q 'Remote worker reasoning step.' "$T/worker-remote.sse" && grep -q '"spent_pico":"2500000000"' "$T/worker-remote.sse" && ran_case || fail "worker-tail.v1 remote SSE failed: $(cat "$T/worker-remote.sse")"

curl -s -N --max-time 1 -H "Last-Event-ID: 2" "http://127.0.0.1:$PORT/v1/views/worker-tail.v1/stream?id=live-claimed" > "$T/worker-remote-resume.sse" || true
grep -q '^id: 3$' "$T/worker-remote-resume.sse" && ! grep -q '^id: 2$' "$T/worker-remote-resume.sse" && ran_case || fail "worker-tail.v1 Last-Event-ID resume failed: $(cat "$T/worker-remote-resume.sse")"

# 6c. /v1/views/today.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/today.v1")
[ "$code" = 200 ] && jq -e '.view == "today.v1" and .tenant == "acme" and .freshness == "live" and .data.kpis.fleet.active == 0 and .data.kpis.fleet.idle_paused == 0 and .data.kpis.fleet.total_slots == 13 and .data.kpis.fleet.status == "Queue empty" and .data.kpis.needs_you == 1 and (.data.kpis.spend_24h_usd | startswith("$")) and (.data.needs_attention | length) == 1 and .data.needs_attention[0].kind == "ask" and .data.needs_attention[0].id == "A-1" and (.data.self_healing | length) == 2 and .data.self_healing[0].kind == "incident" and .data.self_healing[0].incident_id == "inc-1" and .data.self_healing[1].kind == "auto_remediation" and .data.self_healing[1].item_slug == "fix-retry-1" and .data.self_healing[1].item_title == "Retry build" and .data.self_healing[1].supersedes_item_slug == "fix-orig-1" and .data.self_healing[1].supersedes_item_title == "Original build" and (.data.in_flight | length) == 0' "$T/body" >/dev/null && ran_case || fail "today.v1 failed ($code): $(cat "$T/body")"

# 6c1. /v1/views/kpi-detail.v1 (landed, blocked, cost, bad kind -> 400)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/kpi-detail.v1?kind=landed")
[ "$code" = 200 ] && jq -e '.view == "kpi-detail.v1" and .data.kind == "landed" and (.data.items | length) == 1 and .data.items[0].id == "d" and .data.items[0].landed_sha == "abc1234"' "$T/body" >/dev/null && ran_case || fail "kpi-detail.v1 landed failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/kpi-detail.v1?kind=blocked")
[ "$code" = 200 ] && jq -e '.view == "kpi-detail.v1" and .data.kind == "blocked" and (.data.items | length) == 1 and .data.items[0].incident_id == "inc-1" and .data.failure_kinds[0].kind == "runFailed" and .data.failure_kinds[0].count == 1' "$T/body" >/dev/null && ran_case || fail "kpi-detail.v1 blocked failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/kpi-detail.v1?kind=cost")
[ "$code" = 200 ] && jq -e '.view == "kpi-detail.v1" and .data.kind == "cost" and .data.total_spend_usd == "$1.50" and (.data.spend_by_project | length) == 1 and (.data.spend_by_goal | length) == 1 and (.data.spend_by_outcome | length) == 2' "$T/body" >/dev/null && ran_case || fail "kpi-detail.v1 cost failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/kpi-detail.v1?kind=bogus")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "kpi-detail.v1 invalid kind did not return 400 ($code)"

# 6c1b. /v1/views/costs.v1 (default 24h window, project filter, explicit window, bad params -> 400)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/costs.v1")
[ "$code" = 200 ] && jq -e '.view == "costs.v1" and .tenant == "acme" and .project == null and .freshness == "live" and .data.window_len_s == 86400 and .data.total_spend_pico == "1750000000000" and .data.total_spend_usd == "$1.75" and .data.run_count == 4 and .data.priced_count == 3 and .data.unpriced_count == 1 and (.data.by_project | length) == 2 and .data.by_project[0].project == "p" and .data.by_project[0].spent_usd == "$1.50" and (.data.by_route_class | length) == 3 and .data.by_route_class[0].route_class == "everyday" and .data.by_route_class[0].spent_usd == "$1.25" and (.data.by_project_and_route_class | length) == 4' "$T/body" >/dev/null && ran_case || fail "costs.v1 default window failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/costs.v1?project=p")
[ "$code" = 200 ] && jq -e '.view == "costs.v1" and .project == "p" and .data.total_spend_pico == "1500000000000" and .data.total_spend_usd == "$1.50" and .data.run_count == 2 and .data.unpriced_count == 0 and (.data.by_project | length) == 1 and (.data.by_route_class | length) == 2' "$T/body" >/dev/null && ran_case || fail "costs.v1 project filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/costs.v1?window_start_s=900&window_len_s=200")
[ "$code" = 200 ] && jq -e '.view == "costs.v1" and .data.window_start_s == 900 and .data.window_end_s == 1100 and .data.window_len_s == 200 and .data.total_spend_pico == "9000000000000" and .data.total_spend_usd == "$9.00" and .data.run_count == 1' "$T/body" >/dev/null && ran_case || fail "costs.v1 explicit window failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/costs.v1?window_len_s=0")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "costs.v1 zero window_len_s did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/costs.v1?window_start_s=abc")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "costs.v1 invalid window_start_s did not return 400 ($code)"

# 6c1c. /v1/views/health.v1 (default 24h window, project filter, explicit window, empty window, bad params -> 400, POST -> 405)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/health.v1")
[ "$code" = 200 ] && jq -e '.view == "health.v1" and .tenant == "acme" and .project == null and .freshness == "live" and .data.window.length_seconds == 86400 and .data.unreadable == 1 and .data.rows == 5 and .data.landed == 3 and .data.blocked == 1 and .data.cancelled == 1 and .data.landed_per_day == [3] and .data.wall_p50_s == 30 and .data.wall_p90_s == 50 and .data.first_try_micro == 666666 and .data.calls == 10 and .data.spent_pico == "2000000000000" and .data.spent_usd == "$2.00" and .data.cache_micro == 333333 and .data.busy_workers_micro == 1388 and .data.failure_micro == 250000 and (.data.hosts | length) == 2 and .data.hosts[0].key == "h1" and .data.hosts[0].rows == 3 and .data.hosts[0].landed == 2 and .data.hosts[0].cancelled == 1 and .data.hosts[1].key == "h2" and .data.hosts[1].blocked == 1 and (.data.projects | length) == 2 and (.data.not_landed | length) == 1 and .data.not_landed[0].key == "runFailed" and .data.not_landed[0].spent_pico == "300000000000" and .data.not_landed[0].spent_usd == "$0.30"' "$T/body" >/dev/null && ran_case || fail "health.v1 default window failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/health.v1?project=p")
[ "$code" = 200 ] && jq -e '.view == "health.v1" and .project == "p" and .data.rows == 3 and .data.landed == 2 and .data.blocked == 0 and .data.cancelled == 1 and .data.wall_p50_s == 30 and .data.wall_p90_s == 30 and .data.first_try_micro == 500000 and .data.cache_micro == 500000 and .data.failure_micro == 0 and .data.spent_pico == "1500000000000" and .data.spent_usd == "$1.50" and (.data.projects | length) == 1 and (.data.not_landed | length) == 0' "$T/body" >/dev/null && ran_case || fail "health.v1 project filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/health.v1?window_start_s=900&window_len_s=200")
[ "$code" = 200 ] && jq -e '.view == "health.v1" and .data.window.start == 900 and .data.window.length_seconds == 200 and .data.rows == 1 and .data.landed == 1 and .data.wall_p50_s == 90 and .data.wall_p90_s == 90 and .data.first_try_micro == 1000000 and .data.cache_micro == 1000000 and .data.spent_pico == "9000000000000" and .data.spent_usd == "$9.00"' "$T/body" >/dev/null && ran_case || fail "health.v1 explicit window failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/health.v1?window_start_s=1&window_len_s=10")
[ "$code" = 200 ] && jq -e '.view == "health.v1" and .data.rows == 0 and .data.landed == 0 and .data.blocked == 0 and .data.cancelled == 0 and .data.unreadable == 0 and .data.wall_p50_s == null and .data.wall_p90_s == null and .data.first_try_micro == null and .data.cache_micro == null and .data.busy_workers_micro == 0 and .data.failure_micro == null and .data.hosts == [] and .data.projects == [] and .data.not_landed == []' "$T/body" >/dev/null && ran_case || fail "health.v1 empty window failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/health.v1?window_len_s=0")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "health.v1 zero window_len_s did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/health.v1?window_start_s=abc")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "health.v1 invalid window_start_s did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST "http://127.0.0.1:$PORT/v1/views/health.v1")
[ "$code" = 405 ] && ran_case || fail "POST on health.v1 was not refused with 405 ($code)"

# Six assignments, two missing measurements and an unrelated follow-up wake.
cp "$T/health_outcomes" "$T/health_orig"
jq -nc '[ ["blocked","123994875000"], ["blocked",null], ["finding","84049275000"],
  ["finding","58824000000"], ["blocked",null], ["landed","81267900000"], ["blocked",null,"outcome_wake"] ] |
  map({tick:2000,host:"fixture",project:"sample",outcome:.[0],spent_pico:.[1],message_kind:.[2]})' > "$T/health_outcomes"
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/health.v1?project=sample&window_start_s=2000&window_len_s=1")
[ "$code" = 200 ] && jq -e '.data | .rows==6 and .blocked==3 and .findings==2 and .landed==1 and .unreadable==0 and
  .priced_rows==4 and .unpriced_rows==2 and .spent_pico=="348136050000" and
  .spend_summary=="known $0.34813605 (4 priced, 2 unpriced)" and .projects[0].spend_summary==.spend_summary and
  .not_landed[0].unpriced_rows==2' "$T/body" >/dev/null && ran_case || fail "health coverage: $(cat "$T/body")"
mv "$T/health_orig" "$T/health_outcomes"

# 6c2. /v1/views/steward-update.v1 (latest report + per-steward reports + empty state)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/steward-update.v1")
[ "$code" = 200 ] && jq -e '.view == "steward-update.v1" and .data.report.report_id == "rep-1" and .data.report.steward == "steward:p" and (.data.reports | length) == 2 and (.data.report.mentioned_refs | length) == 3 and .data.report.mentioned_refs[0].kind == "initiative"' "$T/body" >/dev/null && ran_case || fail "steward-update.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/steward-update.v1?project=other")
[ "$code" = 200 ] && jq -e '.view == "steward-update.v1" and .data.report == null and (.data.reports | length) == 0' "$T/body" >/dev/null && ran_case || fail "steward-update.v1 empty state failed ($code): $(cat "$T/body")"

# 6c2b. /v1/views/reports.v1 (paginated steward reports + outcome cursors, filters, bad params -> 400, POST -> 405)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/reports.v1")
[ "$code" = 200 ] && jq -e '.view == "reports.v1" and (.tenant | type == "string" and length > 0) and .freshness == "live" and .data.total == 3 and .data.limit == 20 and .data.offset == 0 and (.data.reports | length) == 3 and .data.reports[0].report_id == "rep-1" and .data.reports[0].cursor_outcome_msg_id == 42 and .data.reports[0].cursor_outcome_at_us == 1700000090000000 and .data.reports[0].report_body.landed == 2 and (.data.reports[0].mentioned_refs | length) == 3 and (.data.cursors | length) == 2 and .data.cursors[0].last_seen_outcome_msg_id == 42 and .data.cursors[0].last_reported_status == "active"' "$T/body" >/dev/null && ran_case || fail "reports.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/reports.v1?project=p&limit=1&offset=1")
[ "$code" = 200 ] && jq -e '.view == "reports.v1" and .project == "p" and .data.total == 2 and .data.limit == 1 and .data.offset == 1 and (.data.reports | length) == 1 and .data.reports[0].report_id == "rep-0" and (.data.cursors | length) == 1 and .data.cursors[0].project == "p"' "$T/body" >/dev/null && ran_case || fail "reports.v1 pagination/project filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/reports.v1?steward_id=steward:q&q=healthy")
[ "$code" = 200 ] && jq -e '.data.total == 1 and .data.reports[0].report_id == "rep-2" and (.data.cursors | length) == 1 and .data.cursors[0].steward == "steward:q"' "$T/body" >/dev/null && ran_case || fail "reports.v1 steward_id/q filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/reports.v1?limit=abc")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "reports.v1 invalid limit did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/reports.v1?steward_id=../bad")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "reports.v1 invalid steward_id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST "http://127.0.0.1:$PORT/v1/views/reports.v1")
[ "$code" = 405 ] && ran_case || fail "POST on reports.v1 was not refused with 405 ($code)"

# 6c3. /v1/views/graveyard.v1 (list, pagination, kind & q filter, bad kind -> 400)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/graveyard.v1")
[ "$code" = 200 ] && jq -e '.view == "graveyard.v1" and .data.total == 3 and .data.limit == 20 and .data.offset == 0 and (.data.entries | length) == 3 and .data.entries[0].kind == "initiative"' "$T/body" >/dev/null && ran_case || fail "graveyard.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/graveyard.v1?limit=1&offset=1")
[ "$code" = 200 ] && jq -e '.data.total == 3 and .data.limit == 1 and .data.offset == 1 and (.data.entries | length) == 1 and .data.entries[0].kind == "decision"' "$T/body" >/dev/null && ran_case || fail "graveyard.v1 pagination failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/graveyard.v1?kind=incident&q=abc9999")
[ "$code" = 200 ] && jq -e '.data.total == 1 and .data.entries[0].id == "inc-1"' "$T/body" >/dev/null && ran_case || fail "graveyard.v1 filter failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/graveyard.v1?kind=bogus")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "graveyard.v1 invalid kind did not return 400 ($code)"

# 6d. Short read cache: cached within 5s, bypassed with ?refresh=1, invalidated by POST /v1/commands/*
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1?refresh=1")
[ "$code" = 200 ] && jq -e '.data.goals[0].title == "Fleet healthy"' "$T/body" >/dev/null || fail "cache prime for register.v1 failed ($code): $(cat "$T/body")"
echo '{"slug":"P0","title":"Updated cached","priority":0}' > "$T/goals"
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1")
[ "$code" = 200 ] && jq -e '.data.goals[0].title == "Fleet healthy"' "$T/body" >/dev/null && ran_case || fail "expected cached register.v1 response ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1?refresh=1")
[ "$code" = 200 ] && jq -e '.data.goals[0].title == "Updated cached"' "$T/body" >/dev/null && ran_case || fail "expected ?refresh=1 to bypass cache ($code): $(cat "$T/body")"

echo '{"slug":"P0","title":"After command","priority":0}' > "$T/goals"
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"a"}' "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 200 ] || fail "POST /v1/commands/cancel for cache invalidation failed ($code)"
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/register.v1")
[ "$code" = 200 ] && jq -e '.data.goals[0].title == "After command"' "$T/body" >/dev/null && ran_case || fail "expected POST /v1/commands/* to invalidate cache ($code): $(cat "$T/body")"
echo '{"slug":"P0","title":"Fleet healthy","priority":0}' > "$T/goals"

# 7. Read-only views refuse POST with 405
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST "http://127.0.0.1:$PORT/v1/views/fleet.v1")
[ "$code" = 405 ] && ran_case || fail "POST on view was not refused with 405 ($code)"

# 7b. POST /v1/commands/cancel (valid, empty id -> 400, not found -> 409)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"a"}' "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 200 ] && jq -e '.ok == true and .id == "a" and .queue == "pool"' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/cancel failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":""}' "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 400 ] && ran_case || fail "empty cancel id did not return 400 ($code)"

echo "f" > "$T/cancel_ans"
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"missing"}' "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 409 ] && ran_case || fail "missing cancel id did not return 409 ($code)"
echo "t" > "$T/cancel_ans"

# 7b1. POST /v1/commands/retry (400 invalid/empty id, 404 missing, 409 non-blocked, 409 -retry/~retry suffix, 200 blocked -> 409 duplicate retry)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":""}' "http://127.0.0.1:$PORT/v1/commands/retry")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "retry empty id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"missing"}' "http://127.0.0.1:$PORT/v1/commands/retry")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "retry missing id did not return 404 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"live-claimed"}' "http://127.0.0.1:$PORT/v1/commands/retry")
[ "$code" = 409 ] && jq -e '.error == "not_applied" and .refusal == "invalidTransition"' "$T/body" >/dev/null && ran_case || fail "retry non-blocked item did not return 409 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"blk-1-retry"}' "http://127.0.0.1:$PORT/v1/commands/retry")
[ "$code" = 409 ] && jq -e '.error == "not_applied" and .refusal == "retryExhausted"' "$T/body" >/dev/null && ran_case || fail "retry -retry suffix did not return 409 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"blk-1~retry"}' "http://127.0.0.1:$PORT/v1/commands/retry")
[ "$code" = 409 ] && jq -e '.error == "not_applied" and .refusal == "retryExhausted"' "$T/body" >/dev/null && ran_case || fail "retry ~retry suffix did not return 409 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"blk-1"}' "http://127.0.0.1:$PORT/v1/commands/retry")
[ "$code" = 200 ] && jq -e '.ok == true and .id == "blk-1" and .retry_id == "blk-1-retry" and .queue == "pool"' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/retry failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"blk-1"}' "http://127.0.0.1:$PORT/v1/commands/retry")
[ "$code" = 409 ] && jq -e '.error == "not_applied" and .refusal == "retryExhausted"' "$T/body" >/dev/null && ran_case || fail "duplicate retry did not return 409 ($code): $(cat "$T/body")"

# 7b1b. POST /v1/commands/steer (400 empty text/invalid id, 404 missing, 409 non-claimed, 200 claimed)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"live-claimed","text":"   "}' "http://127.0.0.1:$PORT/v1/commands/steer")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "steer empty text did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"missing","text":"check logs"}' "http://127.0.0.1:$PORT/v1/commands/steer")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "steer missing id did not return 404 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"blk-1","text":"check logs"}' "http://127.0.0.1:$PORT/v1/commands/steer")
[ "$code" = 409 ] && jq -e '.error == "not_applied" and .refusal == "invalidTransition"' "$T/body" >/dev/null && ran_case || fail "steer non-claimed item did not return 409 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"live-claimed","text":"Focus on unit tests"}' "http://127.0.0.1:$PORT/v1/commands/steer")
[ "$code" = 200 ] && jq -e '.ok == true and .id == "live-claimed" and (.steer_id | startswith("live-claimed-steer-")) and .queue == "pool"' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/steer failed ($code): $(cat "$T/body")"


# 7b1c. POST /v1/commands/resubmit (400 invalid id / profileWithTo / bad files, 404 missing, 409 claimed, 200 blocked with overrides)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":""}' "http://127.0.0.1:$PORT/v1/commands/resubmit")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "resubmit empty id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"blk-1","profile":"fast","to":"steward:p"}' "http://127.0.0.1:$PORT/v1/commands/resubmit")
[ "$code" = 400 ] && jq -e '.error == "bad_request" and .refusal == "profileWithTo"' "$T/body" >/dev/null && ran_case || fail "resubmit profile+to did not return 400 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"blk-1","files":[""]}' "http://127.0.0.1:$PORT/v1/commands/resubmit")
[ "$code" = 400 ] && jq -e '.error == "bad_request" and .refusal == "wrongType"' "$T/body" >/dev/null && ran_case || fail "resubmit empty file entry did not return 400 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"missing"}' "http://127.0.0.1:$PORT/v1/commands/resubmit")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "resubmit missing id did not return 404 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"live-claimed"}' "http://127.0.0.1:$PORT/v1/commands/resubmit")
[ "$code" = 409 ] && jq -e '.error == "not_applied" and .refusal == "invalidTransition"' "$T/body" >/dev/null && ran_case || fail "resubmit claimed item did not return 409 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"id":"blk-1","intent":"Fix build cleanly","done_when":"tier1 green","files":["impl/Main.lean"],"profile":"everyday"}' "http://127.0.0.1:$PORT/v1/commands/resubmit")
[ "$code" = 200 ] && jq -e '.ok == true and .accepted == true and .status == "queued" and .id == "blk-1" and .supersedes == "blk-1" and (.resubmit_id | startswith("blk-1-resubmit-")) and .queue == "pool" and (.message_id | type) == "number"' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/resubmit failed ($code): $(cat "$T/body")"

# 7b1c2. POST /v1/commands/submit (400 missing/empty intent or done_when, 400 profileWithTo, 400 unknownIdentity, 404 missing project, 200 valid with profile & to)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"project":"p","intent":"   ","done_when":"tier1 green"}' "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 400 ] && jq -e '.error == "bad_request" and .refusal == "wrongType"' "$T/body" >/dev/null && ran_case || fail "submit empty intent did not return 400 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"project":"p","intent":"Ship feature","done_when":""}' "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 400 ] && jq -e '.error == "bad_request" and .refusal == "wrongType"' "$T/body" >/dev/null && ran_case || fail "submit empty done_when did not return 400 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"project":"p","intent":"Ship feature","done_when":"tier1 green","to":"steward:p","profile":"everyday"}' "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 400 ] && jq -e '.error == "bad_request" and .refusal == "profileWithTo"' "$T/body" >/dev/null && ran_case || fail "submit profile+to did not return 400 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"project":"p","intent":"Ship feature","done_when":"tier1 green","to":"unknown-agent"}' "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 400 ] && jq -e '.error == "bad_request" and .refusal == "unknownIdentity"' "$T/body" >/dev/null && ran_case || fail "submit unknownIdentity did not return 400 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"project":"missing-proj","intent":"Ship feature","done_when":"tier1 green"}' "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "submit missing project did not return 404 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"project":"p","intent":"Add submit endpoint","done_when":"tier1 green","files":["gateway/server.ts"],"keys":["gateway"],"depends_on":["i14-gateway-holds-view"],"profile":"everyday","priority":1}' "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 200 ] && jq -e '.ok == true and .accepted == true and .status == "queued" and (.id | startswith("p-submit-")) and .queue == "pool" and .project == "p" and (.message_id | type) == "number"' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/submit with profile failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"project":"p","intent":"Ping steward","done_when":"ack","to":"steward:p","thread":"thr-1"}' "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 200 ] && jq -e '.ok == true and .accepted == true and .status == "queued" and (.id | startswith("p-submit-")) and .queue == "pool" and .project == "p" and (.message_id | type) == "number"' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/submit with to failed ($code): $(cat "$T/body")"

# 7b1d. POST /v1/commands/hold (400 bad scope/reason/ttl, 404 missing project/item, 200 place + idempotent + lift)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"bogus","target_id":"p","active":true,"reason":"maintenance"}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "hold invalid scope did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"project","target_id":"p","active":true,"reason":"   "}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "hold empty reason did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"project","target_id":"p","active":true,"reason":"pause","ttl_seconds":0}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "hold zero ttl_seconds did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"project","target_id":"missing-proj","active":true,"reason":"pause"}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "hold missing project did not return 404 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"item","target_id":"missing-item","active":true,"reason":"pause"}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "hold missing item did not return 404 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"project","target_id":"p","active":true,"reason":"Investigating red main","ttl_seconds":300}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 200 ] && jq -e '.ok == true and .scope == "project" and .target_id == "p" and .active == true and .ttl_seconds == 300 and (.hold_id | length) > 0' "$T/body" >/dev/null && ran_case || fail "hold project place failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"project","target_id":"p","active":false,"reason":"Main green"}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 200 ] && jq -e '.ok == true and .scope == "project" and .target_id == "p" and .active == false' "$T/body" >/dev/null && ran_case || fail "hold project lift failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"away","target_id":"owner","active":true,"reason":"Stepping out"}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 200 ] && jq -e '.ok == true and .scope == "away" and .target_id == "owner" and .active == true' "$T/body" >/dev/null && ran_case || fail "hold away failed ($code): $(cat "$T/body")"

# 7b1e. GET /v1/views/holds.v1 (active holds across fleet/project/item/away, filters, 400 invalid scope, 405 non-GET)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"fleet","target_id":"fleet","active":true,"reason":"Fleet maintenance"}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 200 ] && jq -e '.ok == true and .scope == "fleet"' "$T/body" >/dev/null && ran_case || fail "hold fleet place failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"project","target_id":"p","active":true,"reason":"Investigating p"}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 200 ] && jq -e '.ok == true and .scope == "project"' "$T/body" >/dev/null && ran_case || fail "hold project re-place failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"scope":"item","target_id":"blk-1","active":true,"reason":"Item paused"}' "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 200 ] && jq -e '.ok == true and .scope == "item"' "$T/body" >/dev/null && ran_case || fail "hold item place failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/holds.v1")
[ "$code" = 200 ] && jq -e '
  .view == "holds.v1" and
  .data.fleet_held == true and
  .data.away == true and
  .data.fleet_hold.scope_type == "fleet" and
  .data.away_hold.scope_type == "away" and
  (.data.project_holds | length) == 1 and .data.project_holds[0].target_id == "p" and
  (.data.item_holds | length) == 1 and .data.item_holds[0].target_id == "blk-1" and
  .data.counts.total == 4 and .data.counts.fleet == 1 and .data.counts.project == 1 and .data.counts.item == 1 and .data.counts.away == 1
' "$T/body" >/dev/null && ran_case || fail "GET /v1/views/holds.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/holds.v1?scope=project&target_id=p")
[ "$code" = 200 ] && jq -e '.view == "holds.v1" and .data.counts.total == 1 and .data.counts.project == 1 and .data.fleet_held == false and .data.away == false' "$T/body" >/dev/null && ran_case || fail "GET /v1/views/holds.v1?scope=project failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/holds.v1?scope=bogus")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "holds.v1 invalid scope did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST "http://127.0.0.1:$PORT/v1/views/holds.v1")
[ "$code" = 405 ] && jq -e '.error == "method_not_allowed"' "$T/body" >/dev/null && ran_case || fail "holds.v1 POST did not return 405 ($code)"

# 7b2. POST /v1/commands/answer_ask (400 missing fields, 404 unknown ask, 200 answer, 409 already answered)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"ask_id":"","choice":"approve"}' "http://127.0.0.1:$PORT/v1/commands/answer_ask")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "answer_ask empty ask_id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"ask_id":"missing","choice":"approve"}' "http://127.0.0.1:$PORT/v1/commands/answer_ask")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "answer_ask missing ask did not return 404 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"ask_id":"A-1","choice":"approve","note":"looks good"}' "http://127.0.0.1:$PORT/v1/commands/answer_ask")
[ "$code" = 200 ] && jq -e '.ok == true and .ask_id == "A-1" and .status == "answered" and .stage == "authorized" and .choice == "approve" and .note == "looks good" and .version == 2' "$T/body" >/dev/null && ran_case || fail "answer_ask valid failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"ask_id":"A-1","choice":"reject"}' "http://127.0.0.1:$PORT/v1/commands/answer_ask")
[ "$code" = 409 ] && jq -e '.error == "not_applied"' "$T/body" >/dev/null && ran_case || fail "answer_ask repeat did not return 409 ($code): $(cat "$T/body")"

# Native assessment history is a loopback operator read, not a remote actor view.
story_url="http://127.0.0.1:$PORT/v1/views/story.v1?project=00000000-0000-7000-8000-000000000001&q=S01"
for header in 'Origin: https://foreign.invalid' 'Authorization: Bearer fixture' 'X-Forwarded-For: 192.0.2.1'; do
  code=$(curl -sS -o "$T/body" -w '%{http_code}' -H "$header" "$story_url")
  [ "$code" = 403 ] && jq -e '.error=="operator_only"' "$T/body" >/dev/null && ran_case || fail 'story operator boundary'
done
# 7b3. /v1/views/goals.v1 + /v1/views/goal.v1 + goal-upsert, goal-reorder, goal-delete (and cache invalidation)
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/goal.v1?id=g-1")
[ "$code" = 200 ] && jq -e '.view == "goal.v1" and .data.goal.slug == "P0" and (.data.key_results | length) == 2 and .data.items_split.landed == 4 and .data.items_split.remaining == 2 and (.data.initiatives | length) == 1 and .data.initiatives[0].next_step == "dispatch_ready" and .data.initiatives[0].items_split.landed == 4 and (.data.in_flight | length) == 1 and .data.in_flight[0].host == "h1" and (.data.waiting_items | length) == 1 and .data.waiting_items[0].status == "ready" and (.data.blocked_items | length) == 1 and .data.blocked_items[0].status == "blocked" and (.data.waiting_items[0].rests_on | length) == 1 and (.data.waiting_items[0].unlocks | length) == 1' "$T/body" >/dev/null && ran_case || fail "goal.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/goal.v1")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "goal.v1 missing id did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/goal.v1?id=missing")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "goal.v1 missing did not return 404 ($code)"
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/goals.v1")
[ "$code" = 200 ] && jq -e '.view == "goals.v1" and .freshness == "live" and (.data.goals | length) == 1 and .data.goals[0].slug == "P0" and (.data.goals[0].key_results | length) == 2 and .data.goals[0].items_split.landed == 4 and .data.goals[0].items_split.remaining == 2 and .data.goals[0].initiatives.total == 1 and .data.goals[0].initiatives.items[0].next_step == "dispatch_ready" and .data.goals[0].allocation.active_workers == 1 and .data.goals[0].allocation.spend_24h_pico == "1500000000000"' "$T/body" >/dev/null && ran_case || fail "goals.v1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"slug":"","title":"Bad","priority":0}' "http://127.0.0.1:$PORT/v1/commands/goal-upsert")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "goal-upsert empty slug did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"slug":"P1","title":"Velocity","metric":"2x throughput","horizon":"2026","priority":1}' "http://127.0.0.1:$PORT/v1/commands/goal-upsert")
[ "$code" = 200 ] && jq -e '.ok == true and .slug == "P1" and .priority == 1' "$T/body" >/dev/null && ran_case || fail "goal-upsert create failed ($code): $(cat "$T/body")"
P1_ID=$(jq -r '.goal_id' "$T/body")

# Verify goal-upsert invalidated the read cache on goals.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/goals.v1")
[ "$code" = 200 ] && jq -e '(.data.goals | length) == 2 and .data.goals[1].slug == "P1"' "$T/body" >/dev/null && ran_case || fail "goals.v1 after upsert failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d "{\"goal_id\":\"$P1_ID\",\"priority\":0}" "http://127.0.0.1:$PORT/v1/commands/goal-reorder")
[ "$code" = 200 ] && jq -e '.ok == true and .slug == "P1" and .priority == 0' "$T/body" >/dev/null && ran_case || fail "goal-reorder failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"goal_id":"missing","priority":2}' "http://127.0.0.1:$PORT/v1/commands/goal-reorder")
[ "$code" = 404 ] && jq -e '.error == "not_found"' "$T/body" >/dev/null && ran_case || fail "goal-reorder missing did not return 404 ($code)"

# Refuses deleting a goal with active initiatives (409)
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"goal_id":"g-1"}' "http://127.0.0.1:$PORT/v1/commands/goal-delete")
[ "$code" = 409 ] && jq -e '.error == "not_applied"' "$T/body" >/dev/null && ran_case || fail "goal-delete with active initiatives did not return 409 ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d "{\"goal_id\":\"$P1_ID\"}" "http://127.0.0.1:$PORT/v1/commands/goal-delete")
[ "$code" = 200 ] && jq -e '.ok == true and .slug == "P1"' "$T/body" >/dev/null && ran_case || fail "goal-delete empty goal failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/goals.v1")
[ "$code" = 200 ] && jq -e '(.data.goals | length) == 1' "$T/body" >/dev/null && ran_case || fail "goals.v1 after delete failed ($code): $(cat "$T/body")"

# 7c. POST /v1/commands/providers-import (valid -> 200 providers.v1, invalid -> 400)
cat > "$T/prov_import.json" <<'JSON'
{"version":1,"projects":{"p":{"providers":[{"ref":"api-1","kind":"api-adapter","credential":{"source":"scope","ref":"p-api"},"allowance":{"id":"p-usd","unit":"credits","grant":{"unlimited":true},"period":"none","source":"counted","overage":"refused","check":["claim"]}}],"models":{"fast":[{"providerRef":"api-1","model":"m-1"}],"everyday":[{"providerRef":"api-1","model":"m-1"}],"frontier":[{"providerRef":"api-1","model":"m-1"}],"routeDefault":"everyday"},"limits":{"fusePico":100,"wallSeconds":60}}}}
JSON
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" --data-binary @"$T/prov_import.json" "http://127.0.0.1:$PORT/v1/commands/providers-import")
[ "$code" = 200 ] && jq -e '.view == "providers.v1" and .data.projects[0].project == "p"' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/providers-import failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"version":1,"projects":{}}' "http://127.0.0.1:$PORT/v1/commands/providers-import")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "invalid providers-import did not return 400 ($code): $(cat "$T/body")"

# 7c2. POST /v1/commands/project-init (valid -> 200, missing problem_statement -> 400)
cat > "$T/proj_init.json" <<'JSON'
{"slug":"beta","name":"Beta Repo","repo_url":"git@forge.example:org/beta.git","problem_statement":"Ship beta cleanly","goals":[{"slug":"g1","title":"Goal 1","metric":"100%","priority":0}],"initiatives":[{"slug":"i1","goal_slug":"g1","title":"Init 1","priority":0}],"causal_links":[{"from_id":"i1","to_id":"g1","kind":"unlocks"}],"provider_profile":{"providers":[{"ref":"api-1","kind":"openrouter","credential":{"source":"scope","ref":"beta-cred"},"allowance":{"id":"beta-usd","unit":"credits","grant":{"unlimited":true},"period":"none","source":"counted","overage":"refused","check":["claim"]}}],"models":{"fast":[{"providerRef":"api-1","model":"m-1"}],"everyday":[{"providerRef":"api-1","model":"m-1"}],"frontier":[{"providerRef":"api-1","model":"m-1"}],"routeDefault":"everyday"},"limits":{"fusePico":100,"wallSeconds":60}}}
JSON
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" --data-binary @"$T/proj_init.json" "http://127.0.0.1:$PORT/v1/commands/project-init")
[ "$code" = 200 ] && jq -e '.ok == true and .slug == "beta" and .repo_url == "git@forge.example:org/beta.git" and .has_provider_profile == true and .orientation.goal_count == 1 and .orientation.initiative_count == 1' "$T/body" >/dev/null && ran_case || fail "POST /v1/commands/project-init failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"slug":"beta","problem_statement":"   ","goals":[]}' "http://127.0.0.1:$PORT/v1/commands/project-init")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "invalid project-init did not return 400 ($code): $(cat "$T/body")"

# 7d. Steward chat: invalid session_id/steward refused (400), turn 1 + turn 2 (--continue), chat.v1 after_seq, chat-sessions.v1, SSE stream
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"session_id":"../bad","steward":"st-1","text":"hi"}' "http://127.0.0.1:$PORT/v1/commands/send_chat")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "invalid session_id on send_chat did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/chat.v1?session_id=../bad")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "invalid session_id on chat.v1 did not return 400 ($code)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"session_id":"sess-1","steward":"steward:p","project":"p","text":"Hello steward"}' "http://127.0.0.1:$PORT/v1/commands/send_chat")
[ "$code" = 202 ] && jq -e '.accepted == true and .status == "started" and .mode == "new" and .session_id == "sess-1"' "$T/body" >/dev/null && ran_case || fail "send_chat turn 1 failed ($code): $(cat "$T/body")"

for _ in $(seq 60); do
  curl -sS "http://127.0.0.1:$PORT/v1/views/chat.v1?session_id=sess-1" | jq -e '.data.status == "idle" and .data.last_seq == 4' >/dev/null 2>&1 && break
  sleep 0.05
done

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/chat.v1?session_id=sess-1&after_seq=0")
[ "$code" = 200 ] && jq -e '.view == "chat.v1" and .data.session_id == "sess-1" and .data.steward == "steward:p" and .data.project == "p" and .data.last_seq == 4 and (.data.events | length) == 4 and .data.messages[0].text == "Hello steward" and .data.usage.prompt_tokens == 150' "$T/body" >/dev/null && ran_case || fail "chat.v1 turn 1 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"session_id":"sess-1","steward":"steward:p","project":"p","text":"Follow up"}' "http://127.0.0.1:$PORT/v1/commands/send_chat")
[ "$code" = 202 ] && jq -e '.accepted == true and .status == "continued" and .mode == "continue"' "$T/body" >/dev/null && ran_case || fail "send_chat turn 2 failed ($code): $(cat "$T/body")"

for _ in $(seq 60); do
  curl -sS "http://127.0.0.1:$PORT/v1/views/chat.v1?session_id=sess-1" | jq -e '.data.status == "idle" and .data.last_seq == 8' >/dev/null 2>&1 && break
  sleep 0.05
done

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/chat.v1?session_id=sess-1&after_seq=4")
[ "$code" = 200 ] && jq -e '.data.last_seq == 8 and .data.after_seq == 4 and (.data.events | length) == 4 and .data.events[0].seq == 5 and .data.messages[0].text == "Follow up" and .data.messages[1].text == "Continued reply to: Follow up" and .data.usage.cached_tokens == 120' "$T/body" >/dev/null && ran_case || fail "chat.v1 incremental after_seq=4 failed ($code): $(cat "$T/body")"

python3 - "$T/agent.log" "$T/chat-sessions/sess-1.journal" "$T/chat-sessions/sess-1.orient.md" <<'PY' && ran_case || fail "mock-agent invocation args/env mismatch"
import json, os, sys
rows = [json.loads(l) for l in open(sys.argv[1])]
jpath = sys.argv[2]
opath = sys.argv[3]
assert len(rows) == 2, f"expected 2 invocations, got {len(rows)}"
assert rows[0]["args"] == ["chat", "Hello steward"]
assert rows[0]["LUNG_JOURNAL"] == jpath
assert rows[0]["LUNG_IDENTITY"] == "steward:p"
assert rows[0]["LUNG_ORIENT_FILES"] == opath
assert rows[0]["LUNG_JAIL_WORK_RO"] == "1"
assert os.path.exists(opath), f"missing orient file {opath}"
orient_text = open(opath).read()
assert "steward:p" in orient_text and "project `p`" in orient_text
assert rows[1]["args"] == ["chat", "--continue", jpath, "--message", "Follow up"]
assert rows[1]["LUNG_JOURNAL"] == jpath
assert rows[1]["LUNG_ORIENT_FILES"] == opath
PY

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/chat-sessions.v1")
[ "$code" = 200 ] && jq -e '.view == "chat-sessions.v1" and (.data.sessions | length) == 1 and .data.sessions[0].session_id == "sess-1" and .data.sessions[0].steward == "steward:p" and .data.sessions[0].project == "p" and .data.sessions[0].message_count == 2 and .data.sessions[0].last_seq == 8' "$T/body" >/dev/null && ran_case || fail "chat-sessions.v1 failed ($code): $(cat "$T/body")"

curl -s -N --max-time 1 "http://127.0.0.1:$PORT/v1/views/chat.v1/stream?session_id=sess-1&after_seq=6" > "$T/sse.out" || true
grep -q '^id: 7$' "$T/sse.out" && grep -q '^id: 8$' "$T/sse.out" && ! grep -q '^id: 6$' "$T/sse.out" && grep -q '^event: chat-event$' "$T/sse.out" && ran_case || fail "chat.v1/stream SSE failed: $(cat "$T/sse.out")"

# 7d2. Internal finish tool calls and notice reminders are hidden from chat.v1 and chat.v1/stream
cat > "$T/chat-sessions/sess-filter.journal" <<'JSONL'
{"seq":1,"turn":1,"kind":"user","text":"Check status"}
{"seq":2,"turn":1,"kind":"thinking","text":null,"tokens":42}
{"seq":3,"turn":1,"kind":"toolCall","id":"tc-read","tool":"python","input":"print(1)"}
{"seq":4,"turn":1,"kind":"toolResult","id":"tc-read","ok":true,"output":"1\n","size":2,"pointer":null}
{"seq":5,"turn":1,"kind":"notice","text":"[The run is not over until you call `finish`: plain text does not end it.]"}
{"seq":6,"turn":1,"kind":"toolCall","id":"tc-fin","tool":"finish","input":"{\"outcome\":\"done\"}"}
{"seq":7,"turn":1,"kind":"toolResult","id":"tc-fin","ok":true,"output":"ok","size":2,"pointer":null}
{"seq":8,"turn":1,"kind":"assistant","text":"Status looks green."}
{"seq":9,"turn":1,"kind":"turnEnd","outcome":"answered","reason":null}
JSONL
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/chat.v1?session_id=sess-filter&after_seq=0")
[ "$code" = 200 ] && jq -e '
  (.data.events | map(.kind) | index("notice")) == null and
  (.data.events | map(select(.kind == "toolCall") | .tool)) == ["python"] and
  (.data.events | map(select(.kind == "toolResult") | .id)) == ["tc-read"] and
  (.data.tool_calls | length) == 2 and
  (.data.reasoning | length) == 1 and
  (.data.messages | map(.text)) == ["Check status", "Status looks green."]
' "$T/body" >/dev/null && ran_case || fail "chat.v1 finish/notice filter failed ($code): $(cat "$T/body")"
curl -s -N --max-time 1 "http://127.0.0.1:$PORT/v1/views/chat.v1/stream?session_id=sess-filter&after_seq=0" > "$T/sse-filter.out" || true
! grep -q '"tool":"finish"' "$T/sse-filter.out" && ! grep -q '"kind":"notice"' "$T/sse-filter.out" && grep -q '"tool":"python"' "$T/sse-filter.out" && ran_case || fail "chat.v1/stream finish/notice filter failed: $(cat "$T/sse-filter.out")"

# 7d3. Out-of-line reasoning hydration from <journal>.reasoning/<sha256> and rejection of non-hex digest
valid_digest="0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
mkdir -p "$T/chat-sessions/sess-reason.journal.reasoning"
printf 'Hydrated reasoning text from sidecar.' > "$T/chat-sessions/sess-reason.journal.reasoning/$valid_digest"
printf 'should-never-be-read' > "$T/chat-sessions/secret-escape.txt"
cat > "$T/chat-sessions/sess-reason.journal" <<JSONL
{"seq":1,"turn":1,"kind":"user","text":"Explain"}
{"seq":2,"turn":1,"kind":"thinking","text":null,"tokens":15,"digest":"$valid_digest"}
{"seq":3,"turn":1,"kind":"thinking","text":null,"tokens":7,"digest":"../secret-escape.txt"}
{"seq":4,"turn":1,"kind":"thinking","text":null,"tokens":5,"sha256":"ABCDEF0123456789abcdef0123456789abcdef0123456789abcdef0123456789"}
{"seq":5,"turn":1,"kind":"assistant","text":"Done."}
{"seq":6,"turn":1,"kind":"turnEnd","outcome":"answered","reason":null}
JSONL
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/chat.v1?session_id=sess-reason&after_seq=0")
[ "$code" = 200 ] && jq -e '
  .data.reasoning[0].text == "Hydrated reasoning text from sidecar." and
  .data.reasoning[1].text == null and
  .data.reasoning[2].text == null
' "$T/body" >/dev/null && ran_case || fail "chat.v1 reasoning hydration failed ($code): $(cat "$T/body")"
curl -s -N --max-time 1 "http://127.0.0.1:$PORT/v1/views/chat.v1/stream?session_id=sess-reason&after_seq=0" > "$T/sse-reason.out" || true
grep -q 'Hydrated reasoning text from sidecar.' "$T/sse-reason.out" && ! grep -q 'should-never-be-read' "$T/sse-reason.out" && ran_case || fail "chat.v1/stream reasoning hydration failed: $(cat "$T/sse-reason.out")"

stop_gateway

# 7e. Concurrent turn on same session_id returns 409 turnInFlight
start_gateway "$T/bin/psql" "0.4"
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"session_id":"sess-busy","steward":"steward-alpha","text":"First"}' "http://127.0.0.1:$PORT/v1/commands/send_chat")
[ "$code" = 202 ] || fail "sess-busy turn 1 did not return 202 ($code)"
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{"session_id":"sess-busy","steward":"steward-alpha","text":"Second"}' "http://127.0.0.1:$PORT/v1/commands/send_chat")
[ "$code" = 409 ] && jq -e '.refusal == "turnInFlight"' "$T/body" >/dev/null && ran_case || fail "concurrent send_chat did not return 409 ($code): $(cat "$T/body")"
for _ in $(seq 60); do
  curl -sS "http://127.0.0.1:$PORT/v1/views/chat.v1?session_id=sess-busy" | jq -e '.data.status == "idle"' >/dev/null 2>&1 && break
  sleep 0.05
done

stop_gateway

# 8. Fail-closed 503 when DB is unreachable
printf '#!/bin/sh
cat > /dev/null; exit 2
' > "$T/bin/psql.down"; chmod +x "$T/bin/psql.down"
start_gateway "$T/bin/psql.down"

for ep in /healthz /v1/views/fleet.v1 /v1/views/queue.v1 /v1/views/today.v1 /v1/views/costs.v1 /v1/views/health.v1 "/v1/views/kpi-detail.v1?kind=landed" /v1/views/steward-update.v1 /v1/views/reports.v1 /v1/views/graveyard.v1 /v1/views/register.v1 /v1/views/decisions.v1 /v1/views/decisions-log.v1 /v1/views/providers.v1 "/v1/views/item.v1?id=a" "/v1/views/flight.v1?run_id=a" "/v1/views/incident.v1?id=inc-1" "/v1/views/initiative.v1?slug=I-01" /v1/views/goals.v1 "/v1/views/goal.v1?id=g-1" /v1/views/causality.v1 /v1/views/backlog.v1 /v1/views/scope.v1 /v1/views/oversight.v1 "/v1/views/worker-tail.v1/stream?id=a"; do
  code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT$ep")
  [ "$code" = 503 ] || fail "unreachable DB on $ep did not return 503 (got $code)"
done
ran_case

stop_gateway

# 9. Supabase JWT auth, fail-closed approved-only gate, RLS actor binding, and Users & Roles endpoints
start_auth_gateway() {
  env -i LUNG_DOMAIN_VIEWS="${DOMAIN_MAP:-}" PATH="$T/bin:/usr/bin:/bin" HOME="$T" LUNG_HOME="$T/home" \
    LUNG_HOST_PROFILE="$T/profile.json" LUNG_CHARTERS_DIR="$T/charters" \
    LUNG_POOL_PSQL="$T/bin/psql" LUNG_QUEUE_BIN="$Q" \
    LUNG_AGENT_BIN="$T/bin/mock-agent" LUNG_SSH_BIN="$T/bin/mock-ssh" \
    LUNG_CHAT_SESSIONS_DIR="$T/chat-sessions" \
    LUNG_GATEWAY_PORT=0 LUNG_GATEWAY_TENANT=acme \
    LUNG_SUPABASE_URL="https://example.supabase.co" \
    LUNG_SUPABASE_ANON_KEY="anon-test-key" \
    LUNG_SUPABASE_JWT_SECRET="test-jwt-secret-key" \
    node --experimental-strip-types gateway/server.ts > "$T/srv.out" 2> "$T/srv.err" &
  SRV_PID=$!
  PORT=""
  for _ in $(seq 100); do
    if [ -s "$T/srv.out" ]; then
      PORT=$(sed -n 's/^PORT //p' "$T/srv.out" | head -n1)
      [ -n "$PORT" ] && break
    fi
    sleep 0.05
  done
  [ -n "$PORT" ] || fail "auth gateway did not print PORT"
}

mint_jwt() {
  python3 - "$1" "$2" <<'PY'
import base64, hashlib, hmac, json, sys, time
sub, email = sys.argv[1], sys.argv[2]
def b64u(b): return base64.urlsafe_b64encode(b).rstrip(b"=").decode()
hdr = b64u(json.dumps({"alg": "HS256", "typ": "JWT"}).encode())
pay = b64u(json.dumps({"sub": sub, "email": email, "exp": int(time.time()) + 3600}).encode())
sig = b64u(hmac.new(b"test-jwt-secret-key", f"{hdr}.{pay}".encode(), hashlib.sha256).digest())
print(f"{hdr}.{pay}.{sig}")
PY
}

start_auth_gateway
OWNER_JWT=$(mint_jwt "sub-owner-1" "owner@example.com")
INVITED_JWT=$(mint_jwt "sub-invited-1" "invited@example.com")
STRANGER_JWT=$(mint_jwt "sub-stranger-1" "stranger@example.com")

# Unauthenticated request fails closed 401
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/users.v1")
[ "$code" = 401 ] && ran_case || fail "unauthenticated request did not return 401 ($code)"

# Invited (not active) user fails closed 403 on /v1/auth/me and /v1/views/today.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' -H "Authorization: Bearer $INVITED_JWT" "http://127.0.0.1:$PORT/v1/auth/me")
[ "$code" = 403 ] && jq -e '.approved == false and .reason == "principal_status_invited"' "$T/body" >/dev/null && ran_case || fail "invited user /v1/auth/me did not fail closed ($code): $(cat "$T/body")"

# Stranger (uninvited) fails closed 403 with not_invited
code=$(curl -sS -o "$T/body" -w '%{http_code}' -H "Authorization: Bearer $STRANGER_JWT" "http://127.0.0.1:$PORT/v1/auth/me")
[ "$code" = 403 ] && jq -e '.approved == false and .reason == "not_invited"' "$T/body" >/dev/null && ran_case || fail "stranger /v1/auth/me did not fail closed ($code): $(cat "$T/body")"

# Active owner passes /v1/auth/me and /v1/views/users.v1
code=$(curl -sS -o "$T/body" -w '%{http_code}' -H "Authorization: Bearer $OWNER_JWT" "http://127.0.0.1:$PORT/v1/auth/me")
[ "$code" = 200 ] && jq -e '.approved == true and .principal.status == "active"' "$T/body" >/dev/null && ran_case || fail "owner /v1/auth/me failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -H "Authorization: Bearer $OWNER_JWT" "http://127.0.0.1:$PORT/v1/views/users.v1")
[ "$code" = 200 ] && jq -e '(.data.principals | length) == 2 and (.data.scopes | length) == 1' "$T/body" >/dev/null && ran_case || fail "owner users.v1 failed ($code): $(cat "$T/body")"

# Invite + set-role + last-owner protection + RLS actor binding check
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" -d '{"display_name":"New Op","email":"op@example.com","kind":"human","scope_id":"00000000-0000-7000-8000-000000000101","role":"operator"}' "http://127.0.0.1:$PORT/v1/commands/auth-invite")
[ "$code" = 200 ] && jq -e '.principal.status == "invited" and .principal.memberships[0].role == "operator"' "$T/body" >/dev/null && ran_case || fail "auth-invite failed ($code): $(cat "$T/body")"

# Last-owner protection refuses revoking or demoting the sole active owner
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" -d '{"principal_id":"00000000-0000-7000-8000-000000002001","status":"revoked"}' "http://127.0.0.1:$PORT/v1/commands/auth-set-status")
[ "$code" = 409 ] && jq -e '.error == "last_owner_protected"' "$T/body" >/dev/null && ran_case || fail "last-owner revoke protection failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" -d '{"principal_id":"00000000-0000-7000-8000-000000002001","scope_id":"00000000-0000-7000-8000-000000000101","role":"viewer"}' "http://127.0.0.1:$PORT/v1/commands/auth-set-role")
[ "$code" = 409 ] && jq -e '.error == "last_owner_protected"' "$T/body" >/dev/null && ran_case || fail "last-owner demote protection failed ($code): $(cat "$T/body")"

# Verify transaction-local RLS actor binding was emitted in psql SQL
grep -q "set_config('app.principal_id', '00000000-0000-7000-8000-000000002001', true)" "$T/rls_log" &&   grep -q "set_config('app.actor_role', 'owner', true)" "$T/rls_log" && ran_case || fail "transaction-local RLS actor binding missing in rls_log"

# --- I-14: idempotency_key deduplication & two-phase confirmation (approve_confirmation) ---
# 1. idempotency_key deduplication on /v1/commands/submit (second call returns duplicate without enqueuing twice)
BEFORE_SENT=$(python3 -c 'import json,os; p=os.environ["SENT"]; print(len(json.load(open(p))) if os.path.exists(p) else 0)' SENT="$T/sent_log" 2>/dev/null || SENT="$T/sent_log" python3 -c 'import json,os; p=os.environ["SENT"]; print(len(json.load(open(p))) if os.path.exists(p) else 0)')
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d '{"project":"p","intent":"I14 idemp submit","done_when":"done","idempotency_key":"ik-sub-1"}' \
  "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 200 ] && jq -e '.ok == true and .status == "queued" and .idempotency_key == "ik-sub-1"' "$T/body" >/dev/null && ran_case || fail "I14 submit first call failed ($code): $(cat "$T/body")"
FIRST_MSG_ID=$(jq -r '.message_id' "$T/body")
AFTER_FIRST_SENT=$(SENT="$T/sent_log" python3 -c 'import json,os; p=os.environ["SENT"]; print(len(json.load(open(p))) if os.path.exists(p) else 0)')
[ "$AFTER_FIRST_SENT" = $((BEFORE_SENT + 1)) ] && ran_case || fail "I14 submit first call did not enqueue ($BEFORE_SENT -> $AFTER_FIRST_SENT)"

code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d '{"project":"p","intent":"I14 idemp submit","done_when":"done","idempotency_key":"ik-sub-1"}' \
  "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 200 ] && jq -e --argjson mid "$FIRST_MSG_ID" '.ok == true and .status == "duplicate" and .idempotency_key == "ik-sub-1" and .message_id == $mid' "$T/body" >/dev/null && ran_case || fail "I14 submit duplicate failed ($code): $(cat "$T/body")"
AFTER_DUP_SENT=$(SENT="$T/sent_log" python3 -c 'import json,os; p=os.environ["SENT"]; print(len(json.load(open(p))) if os.path.exists(p) else 0)')
[ "$AFTER_DUP_SENT" = "$AFTER_FIRST_SENT" ] && ran_case || fail "I14 submit duplicate enqueued a second message ($AFTER_FIRST_SENT -> $AFTER_DUP_SENT)"

# 2. Invalid idempotency_key fails closed 400
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d '{"project":"p","intent":"bad ik","done_when":"done","idempotency_key":""}' \
  "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 400 ] && jq -e '.error == "bad_request"' "$T/body" >/dev/null && ran_case || fail "I14 empty idempotency_key did not return 400 ($code): $(cat "$T/body")"

# 3. Two-phase Confirmation on fleet hold with require_confirmation: challenge (409) -> approve_confirmation (approved: true) -> executed
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d '{"scope":"fleet","target_id":"all","active":true,"reason":"I14 maintenance","require_confirmation":true,"idempotency_key":"ik-hold-conf-1"}' \
  "http://127.0.0.1:$PORT/v1/commands/hold")
[ "$code" = 409 ] && jq -e '.error == "confirmation_required" and .status == "confirmation_required" and (.confirmation_id | length > 0) and (.nonce | length > 0) and (.confirmation_token | length > 0)' "$T/body" >/dev/null && ran_case || fail "I14 fleet hold confirmation challenge failed ($code): $(cat "$T/body")"
CONF_ID=$(jq -r '.confirmation_id' "$T/body")
CONF_NONCE=$(jq -r '.nonce' "$T/body")

# Wrong nonce fails closed 409
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d "{\"confirmation_id\":\"$CONF_ID\",\"nonce\":\"wrong-nonce\",\"approved\":true}" \
  "http://127.0.0.1:$PORT/v1/commands/approve_confirmation")
[ "$code" = 409 ] && jq -e '.error == "not_applied"' "$T/body" >/dev/null && ran_case || fail "I14 wrong nonce did not fail closed 409 ($code): $(cat "$T/body")"

# Valid approve_confirmation executes the hold and consumes the challenge
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d "{\"confirmation_id\":\"$CONF_ID\",\"nonce\":\"$CONF_NONCE\",\"approved\":true}" \
  "http://127.0.0.1:$PORT/v1/commands/approve_confirmation")
[ "$code" = 200 ] && jq -e '.ok == true and .scope == "fleet" and .active == true and .confirmation_status == "consumed"' "$T/body" >/dev/null && ran_case || fail "I14 approve_confirmation failed ($code): $(cat "$T/body")"

# Replay of consumed confirmation fails closed 409
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d "{\"confirmation_id\":\"$CONF_ID\",\"nonce\":\"$CONF_NONCE\",\"approved\":true}" \
  "http://127.0.0.1:$PORT/v1/commands/approve_confirmation")
[ "$code" = 409 ] && jq -e '.refusal == "alreadyResolved"' "$T/body" >/dev/null && ran_case || fail "I14 confirmation replay did not fail closed 409 ($code): $(cat "$T/body")"

# 4. Rejected confirmation (approved: false) does not execute the command
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d '{"project":"p","intent":"I14 reject test","done_when":"done","require_confirmation":true}' \
  "http://127.0.0.1:$PORT/v1/commands/submit")
[ "$code" = 409 ] && ran_case || fail "I14 submit confirmation challenge failed ($code)"
CONF2_ID=$(jq -r '.confirmation_id' "$T/body")
CONF2_NONCE=$(jq -r '.nonce' "$T/body")
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d "{\"confirmation_id\":\"$CONF2_ID\",\"nonce\":\"$CONF2_NONCE\",\"approved\":false}" \
  "http://127.0.0.1:$PORT/v1/commands/approve_confirmation")
[ "$code" = 200 ] && jq -e '.ok == true and .status == "rejected"' "$T/body" >/dev/null && ran_case || fail "I14 approve_confirmation reject failed ($code): $(cat "$T/body")"

# 5. Claimed item cancel requires confirmation challenge, and confirmation_token completes it
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d '{"id":"live-claimed"}' \
  "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 409 ] && jq -e '.error == "confirmation_required" and .command_kind == "cancel"' "$T/body" >/dev/null && ran_case || fail "I14 claimed cancel did not require confirmation ($code): $(cat "$T/body")"
CONF3_TOK=$(jq -r '.confirmation_token' "$T/body")
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Authorization: Bearer $OWNER_JWT" -H "Content-Type: application/json" \
  -d "{\"id\":\"live-claimed\",\"confirmation_token\":\"$CONF3_TOK\"}" \
  "http://127.0.0.1:$PORT/v1/commands/cancel")
[ "$code" = 200 ] && jq -e '.ok == true and .id == "live-claimed"' "$T/body" >/dev/null && ran_case || fail "I14 claimed cancel with confirmation_token failed ($code): $(cat "$T/body")"

stop_gateway

# --- I-14: GET /v1/views/domain.<ns>.<name>.v<N> namespaced read-only domain view router ---
cat > "$T/domain-provider.mjs" <<'JS'
import http from "node:http";
const mode = process.env.DOMAIN_PROVIDER_MODE || "ok";
const srv = http.createServer((req, res) => {
  const url = new URL(req.url || "/", "http://127.0.0.1");
  res.setHeader("Content-Type", "application/json");
  if (url.pathname === "/mismatch") {
    res.end(JSON.stringify({ view: "domain.other.wrong.v1", tenant: "acme", project: "p", as_of_ms: 1763800000000, freshness: "live", data: {} }));
    return;
  }
  if (url.pathname === "/tenant-mismatch") {
    res.end(JSON.stringify({ view: "domain.field_ops.parcel_status.v1", tenant: "other-tenant", project: "p", as_of_ms: 1763800000000, freshness: "live", data: {} }));
    return;
  }
  if (url.pathname === "/bad-freshness") {
    res.end(JSON.stringify({ view: "domain.field_ops.parcel_status.v1", tenant: "acme", project: "p", as_of_ms: 1763800000000, freshness: "stale", data: {} }));
    return;
  }
  if (url.pathname === "/down") {
    res.statusCode = 502;
    res.end(JSON.stringify({ error: "upstream_down" }));
    return;
  }
  const tenant = url.searchParams.get("tenant") || "acme";
  const project = url.searchParams.get("project") || null;
  const filter = url.searchParams.get("status") || null;
  res.end(JSON.stringify({
    view: "domain.field_ops.parcel_status.v1",
    tenant,
    project,
    as_of_ms: 1763800123000,
    freshness: "live",
    data: {
      filter,
      parcels: [{ parcel_id: "P-42", status: "needs_audit", moisture_millionths: 185000 }]
    }
  }));
});
srv.listen(0, "127.0.0.1", () => {
  console.log("DOMAIN_PORT " + srv.address().port);
});
JS
node "$T/domain-provider.mjs" > "$T/dom.out" 2> "$T/dom.err" &
DOM_PID=$!
trap 'kill "$DOM_PID" 2>/dev/null || true; cleanup' EXIT
DOM_PORT=""
for _ in $(seq 100); do
  if [ -s "$T/dom.out" ]; then
    DOM_PORT=$(sed -n 's/^DOMAIN_PORT //p' "$T/dom.out" | head -n1)
    [ -n "$DOM_PORT" ] && break
  fi
  sleep 0.05
done
[ -n "$DOM_PORT" ] || fail "domain provider did not print DOMAIN_PORT"

DOMAIN_MAP=$(printf '{"domain.field_ops.parcel_status.v1":"http://127.0.0.1:%s/ok","domain.field_ops.mismatch.v1":"http://127.0.0.1:%s/mismatch","domain.field_ops.tenant_bad.v1":"http://127.0.0.1:%s/tenant-mismatch","domain.field_ops.fresh_bad.v1":"http://127.0.0.1:%s/bad-freshness","domain.field_ops.down.v1":"http://127.0.0.1:%s/down"}' "$DOM_PORT" "$DOM_PORT" "$DOM_PORT" "$DOM_PORT" "$DOM_PORT")

env -i PATH="$T/bin:/usr/bin:/bin" HOME="$T" LUNG_HOME="$T/home"   LUNG_HOST_PROFILE="$T/profile.json" LUNG_CHARTERS_DIR="$T/charters"   LUNG_POOL_PSQL="$T/bin/psql" LUNG_QUEUE_BIN="$Q"   LUNG_AGENT_BIN="$T/bin/mock-agent" LUNG_SSH_BIN="$T/bin/mock-ssh"   LUNG_CHAT_SESSIONS_DIR="$T/chat-sessions"   LUNG_GATEWAY_PORT=0 LUNG_GATEWAY_TENANT=acme   LUNG_DOMAIN_VIEWS="$DOMAIN_MAP"   node --experimental-strip-types gateway/server.ts > "$T/srv.out" 2> "$T/srv.err" &
SRV_PID=$!
PORT=""
for _ in $(seq 100); do
  if [ -s "$T/srv.out" ]; then
    PORT=$(sed -n 's/^PORT //p' "$T/srv.out" | head -n1)
    [ -n "$PORT" ] && break
  fi
  sleep 0.05
done
[ -n "$PORT" ] || fail "domain gateway did not print PORT"

# 1. Valid domain view route proxies envelope and query params
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/domain.field_ops.parcel_status.v1?project=p&status=needs_audit")
[ "$code" = 200 ] && jq -e '.view == "domain.field_ops.parcel_status.v1" and .tenant == "acme" and .project == "p" and .freshness == "live" and .data.filter == "needs_audit" and .data.parcels[0].parcel_id == "P-42"' "$T/body" >/dev/null && ran_case || fail "domain view valid request failed ($code): $(cat "$T/body")"

# 2. Unregistered domain view or unknown version fails closed 400 unknownViewVersion
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/domain.field_ops.parcel_status.v2?project=p")
[ "$code" = 400 ] && jq -e '.error == "bad_request" and .refusal == "unknownViewVersion"' "$T/body" >/dev/null && ran_case || fail "unregistered domain view version did not return 400 unknownViewVersion ($code): $(cat "$T/body")"

# 3. Malformed domain view name fails closed 400 wrongType
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/domain.badname")
[ "$code" = 400 ] && jq -e '.error == "bad_request" and .refusal == "wrongType"' "$T/body" >/dev/null && ran_case || fail "malformed domain view name did not return 400 ($code): $(cat "$T/body")"

# 4. Invalid project param fails closed 400
code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/domain.field_ops.parcel_status.v1?project=../bad")
[ "$code" = 400 ] && jq -e '.error == "bad_request" and .refusal == "wrongType"' "$T/body" >/dev/null && ran_case || fail "domain view bad project did not return 400 ($code): $(cat "$T/body")"

# 5. Read-only enforcement: POST on domain view returns 405
code=$(curl -sS -o "$T/body" -w '%{http_code}' -X POST -H "Content-Type: application/json" -d '{}' "http://127.0.0.1:$PORT/v1/views/domain.field_ops.parcel_status.v1")
[ "$code" = 405 ] && jq -e '.error == "method_not_allowed"' "$T/body" >/dev/null && ran_case || fail "POST on domain view did not return 405 ($code): $(cat "$T/body")"

# 6. Provider envelope mismatch / tenant mismatch / bad freshness / upstream 502 fail closed 503
for bad_v in domain.field_ops.mismatch.v1 domain.field_ops.tenant_bad.v1 domain.field_ops.fresh_bad.v1 domain.field_ops.down.v1; do
  code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/$bad_v?project=p")
  [ "$code" = 503 ] && jq -e '.error == "store_unreachable"' "$T/body" >/dev/null && ran_case || fail "domain view $bad_v did not fail closed 503 ($code): $(cat "$T/body")"
done

stop_gateway
# A role alone never authorizes an authenticated read, including a cached one.
start_auth_gateway
url="http://127.0.0.1:$PORT/v1/views/domain.field_ops.parcel_status.v1?project=p"
touch "$T/read-grant"
code=$(curl -sS -o "$T/body" -w '%{http_code}' -H "Authorization: Bearer $OWNER_JWT" "$url")
[ "$code" = 200 ] && ran_case || fail "granted owner read failed ($code)"
unlink "$T/read-grant"
code=$(curl -sS -o "$T/body" -w '%{http_code}' -H "Authorization: Bearer $OWNER_JWT" "$url")
[ "$code" = 403 ] && ran_case || fail "revoked read still allowed ($code)"
kill "$DOM_PID" 2>/dev/null || true
wait "$DOM_PID" 2>/dev/null || true
stop_gateway

# Steward chat: the compiled tool calls the configured client once, regardless
# of output format. Inspect the actual next model request, not just its reply.
cat > "$T/chat-client" <<'CLIENT'
#!/bin/bash
set -eu
[ "$1" = fixture ]; shift
if [ "${@: -2:1}" != -c ]; then cat >/dev/null; echo null; exit; fi
jq -cn --arg sql "${!#}" '$sql' >> "$HOME/db-calls"
case "$CASE_ID" in
  plain) echo ready;;
  json) echo '{"state":"ready"}';;
  error) echo 'fixture refusal' >&2; exit 3;;
esac
CLIENT
chmod +x "$T/chat-client"
env -i PATH="$PATH" HOME="$T" LUNG_HOME="$T/isolated" LUNG_QUEUE_BIN="$Q" LUNG_POOL_PSQL="$T/chat-client fixture" \
  LUNG_UNIFIED_CHAT=1 OPENROUTER_API_KEY=fixture LUNG_FAST_STATUS_MODEL=status LUNG_CHAT_MODEL=primary \
  timeout 40 node --experimental-strip-types --input-type=module <<'JS' && ran_case || fail 'native chat query boundary'
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createGatewayServer,configFromEnv} from './gateway/server.ts';
const local = fetch, server = createGatewayServer(configFromEnv());
await new Promise(resolve => server.listen(0,'127.0.0.1',resolve));
let calls = 0;
for (const [id,expected] of [['plain','ready\n'],['json','{"state":"ready"}\n'],['error','fixture refusal']]) {
  process.env.CASE_ID = id;
  const sql = 'select state from jobs;';
  let observed;
  globalThis.fetch = async (_, opts) => {
    const req = JSON.parse(opts.body);
    const tool = req.messages.find(m => m.role === 'tool');
    if (tool) observed = tool.content;
    const message = req.model === 'status' || tool ? {content:'fixture'} :
      {tool_calls:[{id:'q',type:'function',function:{name:'db_query',arguments:JSON.stringify({sql})}}]};
    return Response.json({choices:[{message}]});
  };
  const res = await local(`http://127.0.0.1:${server.address().port}/v1/commands/send_chat`, {
    method:'POST',headers:{'Content-Type':'application/json',Accept:'text/event-stream'},
    body:JSON.stringify({session_id:id,steward:'steward:demo',project:'demo',text:'What is the job state?'})});
  await res.text(); assert.equal(res.status,200); assert.equal(observed,expected);
  const queries = readFileSync(process.env.HOME+'/db-calls','utf8').trim().split('\n').map(line=>JSON.parse(line));
  assert.equal(queries.length,++calls);
  assert.equal(queries.at(-1),`BEGIN TRANSACTION READ ONLY;\nSET LOCAL statement_timeout = '10s';\n${sql}\nCOMMIT;`);
}
server.close();
JS

# 10. Real Postgres SQL check for item.v1 landed_sha (full landedCommit vs legacy landedSha vs plan_wave sentinel)
IMG=$(<pool/PGIMAGE)
docker image inspect "$IMG" >/dev/null 2>&1 || IMG=$(<pool/PGIMAGE.plain)
PG_ID=$(docker run -d --rm --network none -e POSTGRES_HOST_AUTH_METHOD=trust "$IMG")
# Wait for the final server, not the temporary initdb socket.
timeout 60 docker exec "$PG_ID" sh -ec 'until pg_isready -q -U postgres -h 127.0.0.1; do sleep 0.2; done' || fail 'scratch postgres not ready'

cat > "$T/bin/psql-real" <<PSQL
#!/bin/sh
exec docker exec -i "$PG_ID" psql -U postgres -d postgres "\$@"
PSQL
chmod +x "$T/bin/psql-real"

LUNG_HOME="$T/home" LUNG_POOL_HOST=localhost LUNG_POOL_DB=postgres LUNG_POOL_USER=postgres LUNG_POOL_PSQL="$T/bin/psql-real" pool/db-bootstrap >/dev/null || fail "pool/db-bootstrap failed"

FULL_SHA="0123456789abcdef0123456789abcdef01234567"
FULL_SHA256="0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"

"$T/bin/psql-real" -X -qtA -v ON_ERROR_STOP=1 >/dev/null <<SQL
insert into pgmq.a_pool (msg_id, read_ct, enqueued_at, archived_at, vt, message) values
  (9001, 1, now() - interval '5 minutes', now(), now(), '{"id":"item-full-40","project":"p","intent":"full 40"}'::jsonb),
  (9002, 1, now() - interval '5 minutes', now(), now(), '{"id":"item-full-64","project":"p","intent":"full 64"}'::jsonb),
  (9003, 1, now() - interval '5 minutes', now(), now(), '{"id":"item-legacy","project":"p","intent":"legacy"}'::jsonb),
  (9004, 1, now() - interval '5 minutes', now(), now(), '{"id":"item-plan","project":"p","intent":"plan wave"}'::jsonb),
  (9005, 1, now() - interval '5 minutes', now(), now(), '{"id":"item-invalid-commit","project":"p","intent":"invalid commit"}'::jsonb),
  (9006, 1, now() - interval '5 minutes', now(), now(), '{"id":"item-recovered-partial","project":"p","intent":"recovered partial cost"}'::jsonb),
  (9007, 1, now() - interval '5 minutes', now(), now(), '{"id":"item-zero-exact","project":"p","intent":"zero exact cost"}'::jsonb),
  (9008, 1, now() - interval '5 minutes', now(), now(), '{"id":"item-absent-spend","project":"p","intent":"absent cost"}'::jsonb);

insert into lung.outcome (q, msg_id, host, gen, at, body) values
  ('pool', 9001, 'h1', 1, now() - interval '4 minutes', jsonb_build_object('id','item-full-40','outcome','landed','kind','verified','what','landed full 40','landedSha','0123456','landedCommit','$FULL_SHA')),
  ('pool', 9002, 'h1', 1, now() - interval '3 minutes', jsonb_build_object('id','item-full-64','outcome','blocked','kind','checksFailed','what','blocked with 64','landedSha','0123456','landedCommit','$FULL_SHA256')),
  ('pool', 9003, 'h1', 1, now() - interval '2 minutes', jsonb_build_object('id','item-legacy','outcome','landed','kind','verified','what','legacy short','landedSha','abcdef1')),
  ('pool', 9004, 'h1', 1, now() - interval '1 minutes', jsonb_build_object('id','item-plan','outcome','landed','kind','verified','what','plan wave','landedSha','plan_wa','landedCommit','plan_wave')),
  ('pool', 9005, 'h1', 1, now(), jsonb_build_object('id','item-invalid-commit','outcome','landed','kind','verified','what','bad commit falls back','landedSha','fedcba9','landedCommit','not-a-git-sha')),
  ('pool', 9006, 'h1', 1, now(), jsonb_build_object('id','item-recovered-partial','outcome','landed','kind','recovered','what','recovered with partial agent spend','spentPico',null,'spentExact',false,'recovery',jsonb_build_object('observedAgentPico','292202625000'))),
  ('pool', 9007, 'h1', 1, now(), jsonb_build_object('id','item-zero-exact','outcome','landed','kind','verified','what','exact zero spend','spentPico','0','spentExact',true)),
  ('pool', 9008, 'h1', 1, now(), jsonb_build_object('id','item-absent-spend','outcome','landed','kind','verified','what','absent spend'));
SQL

start_gateway "$T/bin/psql-real"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=item-full-40")
[ "$code" = 200 ] && jq -e --arg sha "$FULL_SHA" '.data.outcome.outcome == "landed" and .data.outcome.landed_sha == $sha' "$T/body" >/dev/null && ran_case || fail "item.v1 real DB full 40 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=item-full-64")
[ "$code" = 200 ] && jq -e --arg sha "$FULL_SHA256" '.data.outcome.outcome == "blocked" and .data.outcome.landed_sha == $sha' "$T/body" >/dev/null && ran_case || fail "item.v1 real DB full 64 failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=item-legacy")
[ "$code" = 200 ] && jq -e '.data.outcome.outcome == "landed" and .data.outcome.landed_sha == "abcdef1"' "$T/body" >/dev/null && ran_case || fail "item.v1 real DB legacy failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=item-plan")
[ "$code" = 200 ] && jq -e '.data.outcome.outcome == "landed" and .data.outcome.landed_sha == null' "$T/body" >/dev/null && ran_case || fail "item.v1 real DB plan_wave failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=item-invalid-commit")
[ "$code" = 200 ] && jq -e '.data.outcome.outcome == "landed" and .data.outcome.landed_sha == "fedcba9"' "$T/body" >/dev/null && ran_case || fail "item.v1 real DB invalid landedCommit fallback failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=item-recovered-partial")
[ "$code" = 200 ] && jq -e '.data.outcome.outcome == "landed" and .data.outcome.spent_pico == null and .data.outcome.spent_exact == false and .data.outcome.observed_agent_pico == "292202625000" and (.data.case_narrative.summary | contains("spend unknown (observed agent $0.29, partial)"))' "$T/body" >/dev/null && ran_case || fail "item.v1 real DB recovered partial spend failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=item-zero-exact")
[ "$code" = 200 ] && jq -e '.data.outcome.outcome == "landed" and .data.outcome.spent_pico == "0" and .data.outcome.spent_exact == true and .data.outcome.observed_agent_pico == null and (.data.case_narrative.summary | contains("spend $0.00"))' "$T/body" >/dev/null && ran_case || fail "item.v1 real DB zero exact spend failed ($code): $(cat "$T/body")"

code=$(curl -sS -o "$T/body" -w '%{http_code}' "http://127.0.0.1:$PORT/v1/views/item.v1?id=item-absent-spend")
[ "$code" = 200 ] && jq -e '.data.outcome.outcome == "landed" and .data.outcome.spent_pico == null and .data.outcome.spent_exact == null and .data.outcome.observed_agent_pico == null' "$T/body" >/dev/null && ran_case || fail "item.v1 real DB absent spend failed ($code): $(cat "$T/body")"

stop_gateway
ran_done test_gateway_read
