# What an instance start costs today (study, read only)

Question (decision 0057, part 3 of the delay): what does it cost from the claim of an item to the agent's first model call, and from the last model call to the item's outcome, for a builder item, and what would an interactive item need? Written 2026-11-18 from inside a running builder item on one host. **Read this first: the 20-run distributions the task asked for could not be made** (section 1). What is below is one fully timed run, per-call numbers from the same run, stand-alone timings of the pieces, sizes, and a plan to get the 20-run numbers.

## 1. What I could and could not read

| source named by the task | result |
|---|---|
| `~/.lung/kept/*/` (trace.jsonl, report.json, orch-report.json, journals, agent.out) | **not present.** My `$HOME` is `/tmp`; `/home/dt` is an empty tmpfs holding only this worktree and the lung clone's `.git`; there is no `~/.lung`. |
| `~/.lung/pgmq/loop.log` (`claimed`, `reattach`, `reported`), `~/.lung/pgmq/runs/*` | **not present** (same reason). Claim times are therefore unknown. |
| `~/.lung/pool/bin` | **not present.** I used the same-named binaries of this worktree's `.lake/build/bin` as the stand-in for sizes (they are what the pool pins, but I did not compare the files). |
| the one kept-run-like directory that exists | `/var/tmp/lung-pool/lung-run.cArT7m/`: the scratch directory of **this very run** (build.log, route.item.json, orch-spec.json, trace.jsonl, agent.out, journals/, home/, state/). It is live (the run has not ended), so its end is unknown. |
| `du` of warm build cache | read: this worktree's `.lake` (copied from the clone's cache, see 2). The repository cache `$LUNG_HOME/repos/<name>` is for foreign projects only (`pool/repo-cache`, `spec/LungSpec/WorkSetup.lean`: the `cache` step runs only when the project is foreign); lung itself has none, so I sized the lung clone's `.git`. |
| `impl/Lung/WorkMain.lean` | I only grepped it for `cache` (as told); I did not read the worker's step order from it. The step order is from `spec/LungSpec/WorkSetup.lean`'s header table. |

So the sample is **n = 1 builder run** (n = 29 model calls inside it). For a single run median, p90 and maximum are all the one value; I do not dress it up as a distribution. The per-call figures in 3 are over calls, not over runs.

How each timestamp was read (all one host, one clock, so they subtract):

- **birth** = `stat %w` (statx btime, ns) of a file or directory the step creates: the scratch dir (made by the worker when it starts the run), the worktree dir, `.git`, `.lake`, `route.item.json`, `orch-spec.json`, `trace.jsonl`, `agent.out`, `home/instances/*`, `home/journal.key`.
- **mtime** of the last file written by the build: `find .lake -newermt ...` over the 1,356 files rewritten since the copy (first and last mtime).
- **stamp** = the `$EPOCHREALTIME` prefix that the wrapper in `scripts/task` puts on every line of the agent's output when it reads the line from the pipe (µs; includes pipe latency, which I believe is small and did not measure). `[core] LLM call` is the stamp at which the request is sent; `[core] usage` the stamp at which the reply is complete.
- Time zone PST; `epoch 1795025882` is 10:18:02.

## 2. The builder item, one run, claim to first model call

T0 = birth of the scratch dir = **10:16:04.795**. The claim itself is earlier by an unknown amount (no loop.log).

| step (spec order: project, tool, cache, repo, worktree, prep, build) | evidence | time of day | since T0 | duration |
|---|---|---|---|---|
| scratch dir made | birth of `lung-run.cArT7m` | 10:16:04.795 | 0 | |
| worktree (`wt switch -c`, 3,502 tracked files, 27 MB tree) | birth of worktree dir .816, `.git` .817, `docs` .825, `vendor` .866 | 10:16:04.82 to .87 | +0.02 | **about 0.05 s** to a checked-out tree |
| warm build cache present (`wt step copy-ignored`, `.worktreeinclude` = `.lake/`) | birth of `.lake` .996, mtime of `.lake/packages` .014 and `.lake/config` .018 (next second) | 10:16:05.0 | +0.20 | **about 0.2 s** to the point the top directories exist. The file mtimes in the copy are the originals (2026-11-06 to 11-18), the link count is 1, and 1.5 GB cannot have been byte-copied in 0.2 s, so I believe it was a copy-on-write copy; **I did not observe when the copy ended and did not read the filesystem type of the worktree** (`stat -f` says tmpfs for the path, which contradicts the inode numbers: I leave it open). |
| prep + prebuild (`mise exec -- <targets>`; `lake build`, 2 targets) | first rewritten artifact 10:16:12.087, last 10:18:01.093, `build.log` last write 10:18:01.225 | 10:16:05 to 10:18:01.2 | +0.2 to +116.43 | **about 116.2 s** in all; 7.3 s of it before the first artifact is written (prep, mise, lake start, manifest: not separated) and 109.0 s of building |
| hand-off to the agent: `route.item.json` born | birth | 10:18:01.225 | +116.43 | |
| ... `orch-spec.json` | birth 10:18:01.890 | | +117.10 | 0.67 s (orchestrator start and plan; not separated) |
| ... `trace.jsonl`, `agent.out` | birth .920 / .922 | | +117.13 | 0.03 s |
| ... `task: worktree ...` line | stamp 10:18:02.040 | | +117.245 | 0.12 s (`scripts/task` up to the worktree line) |
| ... `[model] ...` line | stamp 10:18:02.539 | | +117.744 | 0.50 s (`lung-protected`, `mise exec -- lean --print-prefix`, `doppler run` if present, `mise exec -- lung-agent`, agent boot to its model line) |
| ... `home/instances/<id>` born, `journal.key` born, `state/handles/0` | .538, .730, .773 | | +117.74 to +117.98 | (journal and memory attach, inside the next row) |
| first model call sent | stamp `[core] LLM call` 10:18:02.795 | | **+118.000** | 0.26 s after the `[model]` line |
| first reply complete | stamp `usage` 10:18:04.966 | | +120.171 | 2.17 s model latency, prompt 14,811 tokens, cached 0 |
| first tool call finished | `python call 0` 10:18:05.074 | | +120.279 | 0.108 s, which includes the first start of the python guest in the jail (`state/guest.py` written 10:18:05.012) |

Check: 0.2 + 116.2 + 1.57 = 118.0 s. **The prebuild is 98.5 % of the time from workspace to the first model call** in this run; everything the instance does to boot (jail, agent, journal, first call) is 1.57 s together, and the worktree is 0.2 s.

The prebuild was not warm: it rewrote 1,356 files (1,364 MB) and built 217 of 897 jobs (192 of them `Lung*`/`LungSpec*` modules; the 217 reported job times add to 1,053 s of CPU, a median of 3.7 s, p90 9.6 s, maximum 33.0 s per job; 86 jobs took 5 s or more). Why the copied cache was behind is an inference, not a measurement: the cache's newest older files date from 2026-11-18 05:08 and main's tip is from 10:11:34, so the clone's `.lake` was not rebuilt after the last landings. The study's real lesson is this one: **the cache is exactly as warm as the last build of the clone it is copied from.**

### Stand-alone timings of the pieces (this host, 21 runs each, first dropped, so n = 20, warm page cache, my own run running beside them)

| piece | median | p90 | max |
|---|---|---|---|
| `/usr/bin/true` (fork and exec floor) | 0.4 ms | 0.4 | 0.6 |
| `git rev-parse HEAD` in the worktree | 0.9 ms | 0.9 | 1.1 |
| `git status --porcelain` in the worktree (n = 5) | 66.1 ms | 66.4 | 66.5 |
| `bwrap` (the jail's flags from `impl/Lung/JailGolden.lean`, `true` inside) | 1.9 ms | 2.1 | 2.1 |
| `python3 -c pass` | 8.8 ms | 9.1 | 9.4 |
| same inside that `bwrap` | 10.5 ms | 10.8 | 11.5 |
| `mise exec -- true` | 14.0 ms | 14.3 | 15.2 |
| `mise exec -- lean --print-prefix` | 48.9 ms | 49.9 | 51.7 |
| `lung-protected <worktree>` | 20.7 ms | 21.0 | 21.1 |
| `lung-agent models` (process start, model table, exit) | 29.8 ms | 30.3 | 30.7 |

These sum to well under the 0.5 s I see between the `task:` line and the `[model]` line; the rest is not accounted for. `doppler run` (secrets fetch) is the first suspect and I could not measure it: there is no `doppler` binary in this jail.

## 3. The model side of the same run (for context; "the model is not ours")

29 calls so far (`claude-sonnet-5.5`, reasoning high): latency per call median **13.7 s**, p90 44.3 s, maximum 60.2 s; the first 12 calls median 3.5 s (prompts 14.8k to 35k tokens), the last 17 median 25.2 s (up to 71k tokens). This is confounded by output length and reasoning and I did not separate them. The harness's own part of each turn, reply complete to the next tool result: median 0.096 s, p90 0.392 s, maximum 1.564 s (n = 29). The first call has no cache (cached 0 of 14,811), the second caches 14,807 of 15,183: **an instance starts with a prompt of about 14.8k tokens, and only the second call onward is cached.**

## 4. Last model call to the outcome (validation, landing)

**Not measured.** This run has not ended, and the kept runs are not readable. What the code does after the agent exits (`scripts/task`): reads the typed outcome from the journal, checks the tree changed, runs the finish check outside the jail (`scripts/gate-finish.py --jail`: figures and the build, cheap), commits; then the lander runs Tier 1 once on the rebased commit and pushes. The only number I have for it is written in `AGENTS.md`, "Tier 1 about 50 s", which I did not measure. For this study's item (docs only, under inert `docs/studies/*`) Tier 1 is skipped by `LAND_INERT`, so its tail will be short. A builder item that edits code pays the full Tier 1 and possibly rounds of repair.

## 5. An interactive item: what a read-only light profile would skip

No interactive run exists. From the measurements above:

| part of today's start | cost seen | needed by a read-only answer? |
|---|---|---|
| scratch dir, worktree, copied `.lake` | 0.2 s here (more on a slower disk or a bigger tree) | no worktree, no copy |
| prep and prebuild | **116 s** (this run); 0 when the cache is already current (not measured) | no: nothing is built or written |
| orchestrator plan and hand-off | 0.67 s (orch-spec) | its plan is for builder items (`finish`, landing); an answer needs the item's prompt only |
| `lung-protected`, `mise exec` x2, toolchain prefix | about 20.7 + 14 + 48.9 ms | no: protected paths and the toolchain exist for writes and builds |
| jail (bwrap 1.9 ms) and python guest start (about 9 to 11 ms) | the first tool call took 108 ms | only if a tool runs; a profile without code tools skips both. A retrieval tool in a guest still costs about 0.1 s per call here |
| git (`status` 66 ms, `rev-parse` 0.9 ms) | | no |
| finish check, commit, Tier 1, landing | unmeasured | no: the outcome is the answer |

**The floor** (what stays): process start (`lung-agent models` 29.8 ms, resident 14 MB, per `docs/measurements.md` m6), open the journal and attach memory plus build the first request (observed 0.26 s from the `[model]` line to the first call here, but that includes things a light profile may not do: instance index, journal key, guest handles; **not separated**), the model connection (TCP and TLS inside the first call; **not separated**: the first call's 2.17 s includes it) and the model itself (2.2 s for a 14.8k prompt, uncached). So the floor from process start to a sent request is **about 0.05 to 0.3 s** with today's agent, and the first answer is dominated by the model, not by the instance.

Against that, decision 0057's measured parts 1 and 2 (enqueue to claim: median 10.9 s, p90 41 s, maximum 181 s, 75 claims, 2026-11-18; cited from the decision, not remeasured) are 40 to 400 times the floor.

## 6. Cold spawned instance: what it must fetch (sizes from this host)

| item | size on disk | transfer form | builder | interactive (read-only) |
|---|---|---|---|---|
| `lung-agent` | 123.8 MB (`gzip -1`: 40.6 MB; `ldd`: libc, libm, libpthread, libdl, librt only, so no toolchain needed to run it) | one file | yes | **yes, the only binary** |
| other pool binaries (`lung-work`, `-orchestrate`, `-dispatch`, `-queue`, `-serve`, `-protected` 4.5 MB, `-check` 133.8 MB, ...) | 11 executables, 1,226 MB in all; the seven named here 727 MB | files | `lung-work`, `-orchestrate`, `-protected`, `-agent`, ... | no (unless the claim runs there) |
| Lean toolchain 4.35.0 (`mise`) | 3.0 GB (`lib/lean` 2.7 GB, `bin` 76 MB, `src` 34 MB) | release tarball | yes (build, `lean --print-prefix`, read-only in the jail) | no |
| repository | working tree 27 MB (3,502 files) + `.git` 23 MB (pack 5.6 MiB + loose 13.4 MiB) for lung; any other project: unmeasured | `git clone` / `fetch` | yes | only if the profile reads it (then a read-only snapshot of 27 MB, no `.git`) |
| warm build cache `.lake` | 1.6 GB (`build` 1.5 GB: `bin` 1.2 GB, `lib` 260 MB, `ir` 87 MB; `packages` 48 MB; `config` 2.8 MB); `vendor/` 84 MB of the tree | copy (CoW) | yes | no |
| OS bits | `bwrap` 84 KB, `python3`, `git`, `mise`, `doppler` | image | yes | `python3` and `bwrap` only if tools run |
| host profile, `mesh.json`, secrets | sizes not read | | yes | yes (small) |

Time to fetch cold, **arithmetic, not measured** (I measured no network and the sandbox may not reach any): at 1 Gbit/s (125 MB/s) the builder set is about 1.6 GB cache (or building it cold, which this host's 109 s of 217 jobs suggests is minutes, **unmeasured for the full 897 jobs**) + 3.0 GB toolchain, so about 40 s to 1 minute of transfer and then the build; the interactive set is 40.6 MB compressed, so about 0.3 s. At 100 Mbit/s: 6 min versus 3 s.

## 7. Warm image or volume

| layer | contents | size | when it changes | what is left cold |
|---|---|---|---|---|
| base image | OS, `bwrap`, `python3`, `git`, `mise`, `doppler`, the Lean toolchain at its `mise` path | about 3.0 GB | toolchain pin (`mise.toml`, `lean-toolchain`) | nothing |
| binaries | `lung-agent` (and for builders the other pool binaries) at the version the host profile pins | 40.6 MB compressed / 124 MB for the agent | each release | nothing |
| repository volume | the clone (`.git` 23 MB) fetched to a recent main | 23 MB + 27 MB tree | every landing | `git fetch` of the delta: a few seconds at most (per-claim fetch time **unmeasured**) |
| build-cache volume | `.lake` built **at the same main** | 1.6 GB | every landing that touches `spec/`, `impl/`, `vendor/`, `substrate/` | the incremental build of the diff since the volume's commit: this run shows the cost of a stale volume (109 s of building) |
| interactive image | `lung-agent` + profile + mesh + a memory attach point; no toolchain, no cache, no clone | about 41 MB compressed | each release | the model connection (a warm resident instance keeps it) |

With that, the cold part of a builder start is the fetch of a delta and one incremental build (seconds when the volume is current), and the cold part of an interactive start is the process start and the connection (tenths of a second).

## 8. Ranked: what to optimise

**Builder items** (by time seen in this run):
1. **Keep the build cache current with main** (about 116 s of 118 s). A refresh of the cache volume after each landing (or a CoW source that always follows main's tip) turns 109 s into the incremental build of the diff. Also make the prebuild's two targets overlap if they are sequential (92 and 897 jobs; I did not check how they run).
2. **The tail after the last call** (Tier 1, about 50 s per `AGENTS.md`, unmeasured by me): the largest remaining piece once 1 is done; gather its numbers first (`reported` minus last `usage`).
3. **Hand-off 1.57 s**: the 0.67 s between `route.item.json` and `orch-spec.json` and the 0.5 s of `scripts/task` before the `[model]` line (find what in it is slow, perhaps `doppler run`: unmeasured here).
4. **Worktree and copy** (0.2 s): not worth work. **Jail and guest** (about 12 ms standalone, 0.1 s for the first tool call): not worth work.
5. **First-call prompt of 14.8k tokens, uncached**: a stable prefix shared across instances would cache from the first call; the 2.17 s vs 2.36 s of calls 1 and 2 shows no gain visible in one run, so do not expect much.

**Interactive items**:
1. **Wake and capacity** (decision 0057 parts 1 and 2: median 10.9 s, p90 41 s): two orders of magnitude above any start cost here. The start work below is irrelevant until these are done.
2. **No prebuild, no worktree, no jail, no git** (the light profile): removes 116 s (stale cache) or whatever the current-cache build costs (unmeasured), plus about 0.3 to 1.4 s of setup.
3. **A pre-started warm instance** (profile and memory attached, model connection warm): removes the 0.05 to 0.3 s floor and the connect cost (not separated).
4. **A small image** (41 MB compressed binary, no toolchain): makes a cold spawn a fetch of seconds, not minutes; relevant only for scale-to-zero.
5. **Prompt size** (14.8k tokens before the first word of the answer: `AGENTS.md` alone is 17 KB here) and cache use for the first call; the model's own time is not ours.

## 9. Measurements I could not make (and how to get them)

- The 20-run distributions of claim to first model call and last call to outcome: no `~/.lung` in this jail. On the pool host, for each of at least 20 kept runs take: claim time = the `claimed` line of `loop.log` (or `runs/<id>/claimed.json`); worktree and cache = birth of the worktree dir and of `.lake` in the run's worktree, or the mtimes of the first and last artifacts in `build.log`'s scratch dir; hand-off = births of `route.item.json`, `orch-spec.json`, `agent.out`; first call = the first `[core] LLM call` stamp in `agent.out` (or `journals` `usage` record's `at` minus `m` in ms, per `docs/measurements.md`); last call = the last `usage` stamp; outcome = the `reported` line of `loop.log` or `orch-report.json`. Median, p90 (nearest rank) and maximum per step. Note which runs had a stale cache.
- Claim to scratch dir (the worker's own start), the `repo-cache` fetch for foreign projects, `prep`.
- Last call to outcome, Tier 1 and landing time, repair rounds.
- `doppler run` cost; the TLS connect inside the first call; journal open and memory attach separately; the cost of a current-cache prebuild (0 jobs rebuilt), which is the real floor of the builder start; whether the two build targets run in parallel.
- The filesystem of the worktree and whether the cache copy is copy-on-write; how long the copy took.
- The size of `~/.lung/pool/bin` itself (I used `.lake/build/bin`), the size of any foreign project's clone or cache, `host.json`, `mesh.json`.
- Any network time (clone, toolchain download); the transfer figures in 6 are arithmetic.
- Resident memory and page faults of a light profile: I cite `docs/measurements.md` (m5, m6) without remeasuring.
- Claims in decision 0057 about Cloudflare (container cold start and so on) were not checked and are not used here.

Cleanup: the stand-alone timings used a temporary home directory and one scratch file, both removed; no worktree, venv, cache or container was created by this study. Nothing outside `docs/studies/instance-start/` was changed.
