---
name: lung
description: "Use a Lung agent as a subagent to do real work on a witt3rd repository: start a run (the pool with pool/task, or the direct route with scripts/task), monitor it (pool/task --status, the journal, lung-agent usage, the reasoning log), stop it by its own handle (queue.off, lung-agent stop, stop-all), read its typed outcome and land or verify the result, and report its behaviour (calls, seconds, cost, inference share, prompt sizes, landed sha). Use when delegating a small single-outcome task to Lung, or when asked how Lung is behaving."
---

# Using a Lung agent as a subagent (a guide for an agent such as a pi session)

Written 2026-11-07 against lung main `18ecc57`. Every command below was run on et and mcfeely (read-only on x, chef) against a scratch repository, unless it says **(not run)**. Lung is a Lean+C agent harness: you hand it one small, checkable change; it works in a jail with its own model and money cap; a mechanical check, not you, says whether it is done. **You still read the diff.** The check is only as strong as the repo's own check (see sharp edge 1).

## 0. Pick a route
| | pool route | direct route |
|---|---|---|
| use when | a witt3rd repo; you want it off your machine, serialised and landed for you | one run now, on a repo you hold, landed by you |
| runs on | a worker host's loop (`lung-serve` via `pool/loop`, every 20 s): x, mcfeely and chef each run one (systemd user unit `lung-pool-loop`) | the machine you are on |
| result | `landed(verified)` with a sha on that repo's main, or a typed `blocked` / `needsClarification` | a commit on branch `agent/<id>` in a worktree; nothing pushed |

## 1. Start
**Pool route.** From a lung clone (roger has `~/src/witt3rd/lung`; needs `psql jq python3 column doppler`):
```
cd ~/src/witt3rd/lung && git pull -q --ff-only
doppler run -p fleet -c dev_work --command 'h=$(hostname -s); pw=LUNGPOOL_${h^^}_PASSWORD
  export LUNG_POOL_HOST=100.65.5.5 LUNG_POOL_PORT=54322 LUNG_POOL_USER=h_$h PGPASSWORD=${!pw}
  pool/task REPO "intent" --done-when "one mechanical check" [--files a,b] [--priority 0-9] [--labels lean,...]'
```
It prints the item id and nothing else (exit 2 = refused, reason on stderr; exit 3 = pool database unreachable, nothing started). Every `pool/...` command below needs the same `export` line (the connection variables; password only from Doppler, never typed). `REPO` is a witt3rd repository name; the worker clones it itself. **Model, money and wall belong to the host, not the item**: deepseek-v4.1-flash via OpenRouter, $0.40 a run, 1800 s wall, 400 model calls/hour machine-wide, 6 verify rounds (`~/.lung/host.json` on the worker). The brief cannot raise them. A worker skips its tick when load1 > 0.75 x cores, free RAM < 8 GB or free disk < 20 GB, so an item can sit `pending`.

**Direct route** (I ran it on a scratch repo with `LUNG_TASK_REPO`):
```
cd <lung clone, built: .lake/build/bin/lung-agent> && \
LUNG_TASK_REPO=/path/to/repo LUNG_HOME=/tmp/run-home LUNG_PROVIDER=openrouter \
LUNG_MODEL=openrouter:deepseek/deepseek-v4.1-flash-1017 LUNG_MAX_TASKS=1 LUNG_CALLS_PER_HOUR=100 LUNG_BUDGET=400000 \
  timeout 900 mise exec -- scripts/task <task-id> "<intent>

Done when: <check>.
Files: <a, b>"
```
`scripts/task` (its default launcher wraps the agent in `doppler run -p fleet -c dev_work --`) makes worktree `<repo>.wt/agent-<id>` on branch `agent/<id>` from the repo's `main`, runs the agent in the jail, runs the repo's own `LAND_GATES_CMD` (`scripts/land.conf`) outside the jail, and commits. Your limits: wall = `timeout`; money = `LUNG_BUDGET` (cost units: uncached input 1, cached 1/10, output 4); `LUNG_MAX_TASKS` and `LUNG_CALLS_PER_HOUR` guard calls. Without `LUNG_TASK_REPO` it works on lung itself (needs `wt`; **not run**: it would make a worktree in the shared lung repo). The id must be one safe path component; reusing it reworks that worktree.

**The brief** (pool: intent + `--done-when` + `--files`; direct: the same as paragraphs):
- **Intent**: one outcome per item, imperative; name the function, the file, the behaviour; say what not to touch ("Edit only textutil.py; do not touch tests/"). One line (whitespace is flattened).
- **Done-when**: one line the repo's *own check* enforces (`bash scripts/check.sh exits 0 ...`). Whatever you want true must be inside that check (a test), or it is only a hope.
- **Files**: name every file to be written. Pool: `--files` also serialises two items on the same file and refuses at once, with no model call, a path the jail keeps read-only (`readOnlyPath`). For a non-lung repo `--files` makes the *producer host* clone the repo to check (needs its GitHub ssh); otherwise `refused: the repository X cannot be read`, so name files in the intent instead.
- **Writable**: the whole repo except the lander's own files (`scripts/land-direct`, `scripts/land.conf`, signing keys: the repo's `protected-paths.txt` or `LAND_PROTECTED`), which are read-only. No network in the jail.
- **Size**: about 150 changed lines, one or two files. Many big files, proofs and refactors fail (section 6).

**Worked example (ran on et -> pool -> mcfeely, 2026-11-07, scratch repo `scratchguide`):**
```
pool/task scratchguide "Add word_count(text) to textutil.py: the number of whitespace-separated words (0 for empty or blank text). Add tests/test_wordcount.py with at least 3 tests for it. Touch no other file." \
  --done-when "bash scripts/check.sh exits 0 and tests/test_wordcount.py defines at least 3 test methods and only textutil.py and tests/test_wordcount.py changed" --labels lean,scoutlab
-> scratchguide-add-word-count-text-to-textutil-e5fe33
pool/task --status scratchguide-add-word-count-text-to-textutil-e5fe33
-> ... finished  11  15  landed(verified)  574c924  Add word_count(text) to textutil.py ...
```
(`--labels scoutlab` kept it for my own worker; normally omit it: the default label `lean` is the crew's toolchain.)

## 2. Monitor
- **Pool**: `pool/task --status [ID]` (no ID = every item): STATE `pending`, `running@<host>`, `finished`, then calls, seconds, outcome, landed sha (`-` until the run ends). Raw numbers: `pool/lung-q outcomes pool | jq 'select(.id=="ID").body'` (calls, wallS, inferS, promptTokens, cachedTokens, landedSha, host, branch, final).
- **On the worker** (`ssh x|mcfeely|chef`; loops use `LUNG_HOME=~/.lung/pgmq`): claim loop log `~/.lung/pgmq/loop.log` (`claimed`, `reported`, `LANDED`, `skipped: load1...`). While a run is live, `~/.lung/pgmq/runs/<id>/scratch` names its scratch dir: `agent.out` (stdout, epoch-stamped lines) and `journals/task-<id>.journal`; the dir is deleted when the run ends. **Kept** copies (`~/.lung/kept/<id>/{agent.out,change.patch,summary.json,journals/}`) exist only on x and chef (their loops set `LUNG_KEEP_RUN`); mcfeely keeps nothing.
- **Journal**: direct runs write `$LUNG_HOME/journals/task-<id>.journal` (printed as `task: agent exit N; journal ...`). `lung-agent usage JOURNAL` works on a live journal: one row per model call (prompt, cached, hit%, completion, reasoning, units, model_ms, tool_ms, harn_ms, wait_ms, t_s, route, tools), totals, **"share of wall time in model inference"**, and the rest split into tools/harness/waiting. `lung-agent ls` (set the run's `LUNG_HOME`): id, state, alive/dead, ages, `ok|idle|ALARM|retired`, journal. `lung-agent watch JOURNAL [FROM]` prints records; `verify-journal JOURNAL` checks chain and signature (needs that `LUNG_HOME`'s key).
- **Reasoning log** (on by default): the model's thinking is in `<journal>.reasoning/<sha256>`; `watch` shows the `reasoning` records naming each hash (`"h"`). Never in the model's context.

## 3. Stop
| what | how | tested effect |
|---|---|---|
| one agent | `LUNG_HOME=<its home> lung-agent stop <id> [reason]` (`ls` gives the id) | `stop requested for <id>`; ends at its next turn boundary with `[failed: ...interrupted]`, marked `retired`. Unknown id: `no instance X`, exit 1 |
| every agent under a dir | `LUNG_HOME=... lung-agent stop-all <DIR>` (**DIR required**: bare `stop-all` stopped 0) | `stop requested for N member(s): ids` |
| owner off switch | `touch $LUNG_HOME/queue.off`, or env `LUNG_QUEUE=off`; the file wins; delete it to lift | no call is sent after the one in flight; `[failed: ...off]` |
| a pool item | `pool/enqueue cancel ID`: **admin only** (a host role gets `permission denied for function cancel`; I used the owner role on my own item) | the worker's lease renewal is refused within ~30 s; it kills the run, destroys worktree and scratch, reports nothing; row shows `cancelled` |
| a pool host | `touch ~/.lung/pgmq/pool.off` there | it skips new claims; a run in flight finishes |

`stop` and `queue.off` do not preempt a call in flight. A pool run's agent has its own `LUNG_HOME` (`<scratch>/home`), so target that dir on the worker; the host-wide `~/.lung/queue.off` belongs to the standing chief queue, not the pool. `touch <scratch>/home/queue.off` ended a pool run `blocked(agentFailed)` in 41 s. Never `pkill`; signal only a pid you started.

## 4. Read the outcome, verify, land
Pool outcome, as `outcome(kind)` in the status row:
| outcome | means / do |
|---|---|
| `landed(verified)` + sha | repo check passed and the repo's **own lander** (lung: `scripts/land-direct`: whole Tier 1 on the rebased tip, fast-forward push) put it on main. Read it: `git fetch && git show <sha>`. Wrong: lung `scripts/land-revert --culprit <sha>` **(not run)** |
| `blocked(noChange)` | nothing changed (already true, or it could not). Read `final` in `outcomes` |
| `blocked(finishCheckFailed)` | its check failed; commit kept on `agent/<id>` in that host's clone (`~/.lung/pgmq/repos/<repo>`) |
| `blocked(landRefused / noLander / noWorktreeToLand)` | verified, not landed (lander refused / repo has none); branch kept; nothing is pushed by another route |
| `needsClarification(agentAsked)` | it asked; the question is in `final`; enqueue anew with the answer in the intent |
| `needsClarification(finishUnjudged)` | the check could not judge; work kept, unvouched |
| `blocked(noOutcome)` | the journal holds no outcome record: the run was killed at the wall, crashed, or its route never answered. calls=0 at 1800 s is a wall kill: split the task |
| `blocked(timeout / taskFailed)` | the task wrapper's 124/137 / the harness itself failed |
| `blocked(kind)` for the run's own kinds | `runFailed`, `providerStall`, `budget`, `noFinish`, `badPath`, `missingInput`, `noAccess`, `contradiction`, `readOnlyPath`, `protectedPath`, `redBase`: the run typed the stop itself (`lung-agent outcome JOURNAL`). `providerStall` means the model route never answered, twice: retry later |
| `blocked(badProject / noRepoForProject / repoUnreadable / worktreeFailed / prepFailed / buildFailed)` | host or repo setup; no model spent |
| `cancelled` | withdrawn |

The pool derives these from TYPED DATA: `lung-work` runs every item with `LUNG_OUTCOMES=1`, so the run ends in one typed `Outcome` record in its journal (`done | done_with_assumptions | blocked(kind, reason) | needs_clarification(question, default)`; kinds readOnlyPath, protectedPath, redBase, missingInput, noAccess, contradiction, budget, runFailed, noFinish, providerStall), read with `lung-agent outcome JOURNAL` (one JSON line; `{"outcome":"none"}` for a run with no outcome record: a wall kill, a crash) and mapped by a table; the exit of `scripts/task` (0 verified, 1 check failed, 2 nothing committed, 3 could not judge) decides only among the done kinds, and a run that did not end done is committed nothing. The agent's `report from agent:` line is text for a human and decides nothing. For a direct run: `LUNG_OUTCOMES=1 lung-agent ...`, then `lung-agent outcome <journal>`.

**Direct route.** `scripts/task` exit: 0 = committed and verified (`task: committed on agent/<id> for review (... verified ...)`); 1 or 3 = committed but **not** verified; 2 = nothing committed (either nothing changed, or — under `LUNG_TASK_OUTCOME=1`, which the pool sets — the run did not end done: its work is left in the worktree for inspection and is not committed; remove the worktree with `git worktree remove`). Review: `git -C <repo>.wt/agent-<id> show --stat`, `git diff main..agent/<id>`. Land with the repo's own lander: `(cd <repo>.wt/agent-<id> && scripts/land-direct)` (tested with a scratch lander: last stdout line `{"sha":"..."}`). Lung's `scripts/land-direct`: 0 landed, 11 rebase conflict (resolve in the worktree, rerun), 12 touches lander files, 13 Tier 1 fails, 17 main moved (rerun) **(not run on lung)**. Do **not** use `scripts/task --land` or the printed `scripts/wt merge` hint: lung's AGENTS.md forbids `wt merge`. My second branch hit a real rebase conflict at landing (an earlier item had edited the same file); I fixed it in the worktree and reran.

## 5. Report
One-line row: `ID | outcome(kind) | landed sha | calls | wall s | cost $ | inference % | prompt avg, max`. From a journal (cost is not recorded by lung; prices are the worker's: $0.15 in, $0.003 cached, $0.60 out per Mtok):
```
lung-agent usage J | awk '/^ +[0-9]+ +[0-9]+ +[0-9]+ /{n++;s+=$2;if($2>m)m=$2}
  /^calls /{gsub(",","");P=$7;C=$10;O=$13;w=$4/1000} /^share of wall/{sh=$NF}
  END{printf "calls %d | %.0fs | $%.4f | inference %s | prompt avg %d max %d\n",n,w,((P-C)*.15+C*.003+O*.6)/1e6,sh,s/n,m}'
```
From the pool alone (no journal; no max prompt):
```
pool/lung-q outcomes pool | jq -r 'select(.id=="ID").body | "\(.outcome)(\(.kind)) | \(.landedSha) | calls \(.calls) | \(.wallS)s | inference \((.inferS*100/.wallS)|floor)% | prompt avg \((.promptTokens/.calls)|floor)"'
```
Real rows from this scout:
```
scratchguide-add-word-count-text-to-textutil-e5fe33 | landed(verified)  | 574c924 | calls 11 | 14s | $0.0045 | inference 97.3% | prompt avg 4964 max 6022
scout-truncate (direct)                              | verified, on branch| 7189996 | calls 8  | 13s | $0.0012 | inference 84.8% | prompt avg 1920 max 2934
scratchguide-check-readme (pool, noChange)           | blocked(noChange)  | -       | calls 21 | 62s | $0.0170 | inference 99.3% | prompt avg 6905 max 11217
```
`usage`'s inference % is model time over the calls' span; the pool's `inferS/wallS` also counts start-up and the commit, so it reads lower (89% vs 97.3% for the first row).

## 6. Sharp edges I hit
1. **The repo's check is the only judge.** I asked "slugify('abc') == 'cba' while all tests pass"; the check never tested the first clause, the agent special-cased already-canonical input, and it **landed** as `verified` (scratch main 5552011). Put every acceptance clause in the check; read every diff.
2. **Same-file items collide** at landing. The pool serialises by `file:` keys from `--files`; on the direct route you rebase by hand.
3. **`--files` on a foreign repo** needs the producer to clone it (above); a lander file in `--files` is refused outright.
4. **Host load.** During the scout x load1 was 35, chef 83, mcfeely 12-15 on 20 cores; mcfeely skipped a tick at 15.2/20. Items wait; nothing preempts load.
5. **Wall 1800 s, $0.40.** Earlier pool items on big multi-file or proof-like work ended `agentFailed` with calls=0 at 1800 s, or at 99-100 calls (cause not checked); my small single-file edits took 5-30 calls, 8-60 s, under $0.02. A vague ask spent 33 calls searching before it asked.
6. **Pool journals vanish** unless the host keeps them (x, chef; not mcfeely); the commit's `Agent-Run:` trailer then names a deleted path. The outcome row keeps the totals, not the max prompt.
7. **`lung-agent <anything that is not a verb>` is a prompt and starts a live run** (`--help` did; here it failed with 401). Use `--version`.
8. `cancel` and `release` are admin-only. A cancelled item shows REPO `-`. Finished items stay in the pool table for good (my six scratch items are there).
9. Do not give it: lander files, secrets, anything needing the network (the host profile's `prep` does installs), proofs or multi-module refactors, vague asks, several outcomes in one item.

## 7. A blocked pool item: what to do when it is not yours and nobody is watching

Read the outcomes with `pool/lung-q outcomes pool` (owner credentials; `kind` is typed). The host that ran the item keeps the evidence in `~/.lung/kept/<id>/`: `report.json` (the typed outcome and its reason), `orch-report.json`, `change.patch` (the worker's whole change), `journals/` (what the agent saw, including the lander's report) and `trace.jsonl`. The block digest (`lung-queue blocks CURSORFILE`, exit 10 when something new was blocked) is what tells you one exists.

| kind | what it means now | what to do |
|---|---|---|
| `checksFailed` | the lander's Tier 1 failed and the worker could not turn it green. Since decision 0052 the worker is told a red gate is its to resolve whoever caused it, and a resumed round that changes nothing is validated again; so a block here means the SAME commit failed twice, or the worker's repair did not hold | read the failing test in the journal. A failure the change did not cause (a test that depends on the machine's load, a stale generated file) is a bug in the tests: fix its cause and land that, then rescue the item |
| `noProgress` | a FIRST round changed nothing, or the Judge said the rounds were not converging | check `change.patch`: if it is non-empty the work is there; rescue it |
| `noAccess` | the provider refused (401 or a quota) | check the key on that host (`doppler run ... -- env | grep OPENROUTER`), then resubmit |
| `runFailed` | infrastructure, not the change: the workspace did not build or prepare, the lander was held or unreachable | resubmit the same brief with `pool/task` (a new id) once the cause is gone |
| `fuse`, `timeout` | the money ceiling or the wall deadline | the item was too big: split it |

**Rescue** (the worker's change is good but the gate refused it): in a worktree (`scripts/wt switch -c agent/<id>`), `git apply --3way --index ~/.lung/kept/<id>/change.patch` (copy the patch from the host that holds it), `scripts/build-all.sh`, `scripts/regen-maps.sh`, `LUNG_GATE_CACHE=off .lake/build/bin/lung-check`, `scripts/scoreboard.sh` (bank improved floors with `--write`), commit with a `Task-ID:`, and land with `.land/land-direct`. Say in the commit which pool item it rescues and why it was refused.

**Do not** retry in a loop, cancel a blocked item (it stays as the record), or add a skip for the test that failed: a failure is a root-cause question (AGENTS.md).
