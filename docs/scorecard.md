# Scorecard

Status: draft by a worker, 2026-11-18; goals and targets are the owner's to set.

How lung is doing against its own goals, for a steward to judge health, measure progress and set priorities. The format is decision 0058 (`docs/decisions/0058-vbm-scoreboard.md:10`): metrics with a direction, a floor that only moves toward better, a target, a history. `scripts/scoreboard.sh` (decision 0047, `docs/decisions/0047-factor-for-disjointness.md:21`) is the first provider and already holds floors for seven binaries in `scripts/scoreboard/<binary>.txt`; this page widens it to the other goals the repository states. Every goal below is quoted from a file, none is invented. Measured on `main` at `3fdd0d7`, 2026-11-18, in a jail with no network.

## Goals as the repository states them

- **G1. Correctness first; verification of everything mechanical** (loop, context, tools, errors, fleet), by proofs and witnessed theorems, not tests. `docs/decisions/0001-direction.md:10-12`; `AGENTS.md:14`, `AGENTS.md:74`, `AGENTS.md:67`.
- **G2. Decisions live in the spec; the code outside it only moves bytes.** "Code decides; a model judges; there is no third way"; a boundary never decides; deciding glue goes to 0. `AGENTS.md:11`, `AGENTS.md:59`, `AGENTS.md:65`; `docs/roadmap-to-vbm.md:14` and `:74` (G3 there).
- **G3. Full VBM compliance: the specified share rises, the unverified and handler mass shrinks to named ports, and every boundary has a ledger entry.** `docs/roadmap-to-vbm.md:16-25`, `:96-99`; `docs/trust-ledger.md:3-5`; `AGENTS.md:66`.
- **G4. Thousands of concurrent, mostly LLM-waiting agents with small per-agent memory.** `README.md:5-6`; `docs/decisions/0001-direction.md:10-11`; `docs/measurements.md:38` ("efficiency is the cost of ONE MORE AGENT").
- **G5. No heuristics anywhere:** no word list, regex or string match over text written for a reader; a judge model's typed answer or typed data decides. `AGENTS.md:11`; `docs/heuristic-audit-gates.md:1`.
- **G6. Factor for disjointness:** fewer files every change edits, fewer hubs, narrower stages, so changes do not conflict and validation is not repeated. `docs/decisions/0047-factor-for-disjointness.md:3`, `:21`; `docs/roadmap-to-vbm.md:116-120`.
- **G7. Observability as proved metrics over typed events:** block rate, enqueue-to-claim latency, cost and wall per landing, cache hit, queue depth. `docs/decisions/0054-observability-direction.md:10`; `docs/studies/telemetry-audit/README.md:42` and `:97` (plan item 4); `docs/decisions/0058-vbm-scoreboard.md:14`.
- **G8. No caps or limits of our own on what a model reads or does;** each limit that remains names the harm it prevents. `AGENTS.md:51`; `docs/limits.md:3`, `docs/limits.md:40`.
- **G9. Trunk-based landing with a verified release:** Tier 1 on the rebased commit, a full suite on the release candidate, temporary patches listed and deleted. `AGENTS.md:12`, `AGENTS.md:34`, `AGENTS.md:37`, `AGENTS.md:59`; `docs/temporary.md:3`.

## Metrics

Units are in each metric's name. `floor` is set equal to `now` as asked; the floor the repository itself enforces today is different where noted (note 1). `target` is left blank: it is the owner's to set (decision 0058, "Not decided here", line 28).

| metric | direction (higher or lower is better) | goal it serves | how to measure (the exact command, from the repository root) | now (value and date) | floor (= now) | target (blank: the owner sets it) |
|---|---|---|---|---|---|---|
| `unspecified-mass-lung-agent` | lower | G3 | `scripts/scoreboard.sh \| awk '$1=="lung-agent"{print $2}'` | see `scripts/scoreboard/<binary>.txt` (decision 0064; was the specified share in hundredths of a percent, higher) | its floor in that file |  |
| `unspecified-mass-lung-orchestrate` | lower | G3 | `scripts/scoreboard.sh \| awk '$1=="lung-orchestrate"{print $2}'` | see `scripts/scoreboard/<binary>.txt` (decision 0064; was the specified share in hundredths of a percent, higher) | its floor in that file |  |
| `unspecified-mass-lung-dispatch` | lower | G3 | `scripts/scoreboard.sh \| awk '$1=="lung-dispatch"{print $2}'` | see `scripts/scoreboard/<binary>.txt` (decision 0064; was the specified share in hundredths of a percent, higher) | its floor in that file |  |
| `unspecified-mass-lung-queue` | lower | G3 | `scripts/scoreboard.sh \| awk '$1=="lung-queue"{print $2}'` | see `scripts/scoreboard/<binary>.txt` (decision 0064; was the specified share in hundredths of a percent, higher) | its floor in that file |  |
| `unspecified-mass-lung-work` | lower | G3 | `scripts/scoreboard.sh \| awk '$1=="lung-work"{print $2}'` | see `scripts/scoreboard/<binary>.txt` (decision 0064; was the specified share in hundredths of a percent, higher) | its floor in that file |  |
| `unspecified-mass-lung-serve` | lower | G3 | `scripts/scoreboard.sh \| awk '$1=="lung-serve"{print $2}'` | see `scripts/scoreboard/<binary>.txt` (decision 0064; was the specified share in hundredths of a percent, higher) | its floor in that file |  |
| `unspecified-mass-lung-protected` | lower | G3 | `scripts/scoreboard.sh \| awk '$1=="lung-protected"{print $2}'` | see `scripts/scoreboard/<binary>.txt` (decision 0064; was the specified share in hundredths of a percent, higher) | its floor in that file |  |
| `deciding-glue-nodes-all-binaries` | lower | G2 | `scripts/scoreboard.sh \| awk '$1 ~ /^lung-/ && $3 ~ /^[0-9]+$/ {s+=$3} END{print s}'` | 0 (2026-11-18) | 0 |  |
| `binaries-below-floor` | lower | G3 | `scripts/scoreboard.sh \| grep -c 'BELOW FLOOR'` | 1 (lung-agent: 8037 against a floor of 8038; 2026-11-18) | 1 |  |
| `handler-nodes-lung-agent` | lower | G3 | `lake env lean --run scripts/ClosureGate.lean \| sed -nE 's/^closure gate: spec [0-9]+ \| refined [0-9]+ \| handler ([0-9]+) \|.*/\1/p'` | 56606 (2026-11-18) | 56606 |  |
| `unverified-nodes-lung-agent` | lower | G3 | `lake env lean --run scripts/ClosureGate.lean \| sed -nE 's/.*\| unverified ([0-9]+) \|.*/\1/p'` | 7750 (2026-11-18) | 7750 |  |
| `spec-nodes-no-theorem-mentions-lung-agent` | lower | G1 | `lake env lean --run scripts/ClosureGate.lean \| sed -nE 's/.*theorem statement mentions: ([0-9]+) .*/\1/p'` | 62887 (2026-11-18) | 62887 |  |
| `deciding-debt-entries` | lower | G2 | `grep -v '^#' scripts/closure-deciding-debt.txt \| grep -c .` | 3 (2026-11-18) | 3 |  |
| `trust-ledger-entries` | lower | G3 | `.land/tool/bin/land-lean trust \| sed -nE 's/^trust ledger: ([0-9]+) entries.*/\1/p'` | 39 (2026-11-18) | 39 |  |
| `trust-ledger-gaps` | lower | G3 | `.land/tool/bin/land-lean trust \| sed -nE 's/.*; ([0-9]+) with no written.*/\1/p'` | 13 (2026-11-18) | 13 |  |
| `proof-ledger-proved-claims` | higher | G1 | `.land/tool/bin/land-lean ledger \| awk -F'[ ,]+' '/^ledger: [0-9]+ proved/{print $2}'` | 31 (of 84 claims; 2026-11-18) | 31 |  |
| `proof-ledger-gaps` | lower | G1 | `.land/tool/bin/land-lean ledger \| awk -F'[ ,]+' '/^ledger: [0-9]+ proved/{print $4+$6}'` | 45 (37 partial + 8 open; 2026-11-18) | 45 |  |
| `proof-ledger-theorems-not-reached` | lower | G1 | `.land/tool/bin/land-lean ledger \| sed -nE 's/^ledger: reached by the entry points: [0-9]+ yes, [0-9]+ partly, ([0-9]+) no of.*/\1/p'` | 102 (of 278 cited theorems; 2026-11-18) | 102 |  |
| `vectors` | higher | G1 | `cat vendor/vbm-*/vectors/*.jsonl \| wc -l` | 62 (vbm-dispatcher 32, vbm-orchestrator 30; 2026-11-18) | 62 |  |
| `lung-check-suites` | higher | G1 | `.lake/build/bin/lung-check \| awk '/^lung-check: [0-9]+ suites run/{print $2}'` | 89 (2026-11-18) | 89 |  |
| `lung-check-failures` | lower | G1 | `.lake/build/bin/lung-check \| awk '/^lung-check: [0-9]+ suites run/{print $5}'` | 0 (2026-11-18) | 0 |  |
| `warnings` | lower | G1 | `scripts/build-all.sh \| grep -c 'warning:'` | 0 (2026-11-18) | 0 |  |
| `forbidden-constructs` | lower | G1 | `grep -rnE '\b(sorry\|admit\|axiom\|unsafe\|implemented_by\|csimp)\b' --include='*.lean' spec impl \| grep -v 'tier1-allow' \| wc -l` | 0 (2026-11-18) | 0 |  |
| `pin-failures` | lower | G3 | `.land/tool/bin/land-pin verify \| grep -c -v -E ' ok( \|$)'` | 0 (8 pins; 2026-11-18) | 0 |  |
| `generated-c-alloc-sites` | lower | G4 | `python3 scripts/cgate.py \| sed -nE 's/.*: [0-9]+ functions, ([0-9]+) allocation sites.*/\1/p'` | 360 (2026-11-18; target recorded in scripts/cgate-baseline.txt is 323) | 360 |  |
| `generated-c-ratchet-regressions` | lower | G4 | `python3 scripts/cgate.py \| grep -c -E 'rose\|not in the baseline'` | 7 (2026-11-18; the gate prints FAILED; see note 3) | 7 |  |
| `parked-agent-bytes` | lower | G4 | `scripts/fgate.sh \| awk '/^footprint: m1_bytes_per_agent/{print $3}'` | 512 (2026-11-18) | 512 |  |
| `swarm-bytes-per-agent` | lower | G4 | `.lake/build/bin/lung-sim --swarm 1000 1 \| grep -o '[0-9]* bytes/agent' \| awk '{print $1}'` | 2097 (2026-11-18) | 2097 |  |
| `footprint-ratchet-regressions` | lower | G4 | `scripts/fgate.sh \| grep -c 'rose'` | 7 (2026-11-18; the gate prints FAILED; see note 3) | 7 |  |
| `shell-and-python-lines-outside-the-gate` | lower | G2 | `wc -l pool/pool-fold pool/lung-q pool/loop pool/git/fold scripts/task \| awk '/total/{print $1}'` | 400 (2026-11-18; pool/claim and pool/lung-q-git are gone) | 400 |  |
| `temporary-patches` | lower | G2 | `awk '/^[|] /{n++} END{print n-2}' docs/temporary.md` | 5 (2026-11-18) | 5 |  |
| `heuristic-judgment-sites-in-gate-scripts` | lower | G5 | `grep -c ' judgment$' docs/heuristic-audit-gates.md` | 6 (a count of lines in a static audit, not a live scan; 2026-11-18) | 6 |  |
| `overlap-aggregates-over-5-percent` | lower | G6 | `scripts/scoreboard.sh \| sed -n '/aggregates:/,/hubs:/p' \| grep -c '%  '` | 6 (2026-11-18) | 6 |  |
| `overlap-hubs-over-20-percent` | lower | G6 | `scripts/scoreboard.sh \| sed -n '/hubs:/,$p' \| grep -c '%  '` | 3 (2026-11-18) | 3 |  |
| `telemetry-gaps-listed` | lower | G7 | `grep -o -E '\*\*(G\|N)[0-9]+[.*]' docs/studies/telemetry-audit/README.md \| sort -u \| wc -l` | 16 (G1-G5 and N1-N11 as the study lists them; some are fixed since, see note 4; 2026-11-18) | 16 |  |
| `metrics-input-fields-missing` | lower | G7 | `for f in enqAtS claimedAtS wallS promptTokens cachedTokens; do grep -qw $f spec/LungSpec/PoolRowsRead.lean \|\| echo $f; done \| wc -l` | 5 (2026-11-18) | 5 |  |
| `metrics-modules-wired` | higher | G7 | `grep -rl 'LungSpec.Metrics' impl \| wc -l` | 0 (2026-11-18) | 0 |  |
| `block-rate-permille` | lower | G7 | none runs today: `LungSpec.Metrics.blockRate` is unwired and no command reads the pool's outcome rows | unmeasured (needs a reader that turns the pool store's outcome rows into `Metrics.OutRow`, and the pool database) | unmeasured |  |
| `cost-per-landing-picodollars` | lower | G7 | none runs today: `LungSpec.Metrics.perLanding` over `spentPico` of landed rows | unmeasured (same inputs; `PoolRowsRead.Out` does not yet read `spentPico`, `wallS`, `promptTokens` or `cachedTokens`) | unmeasured |  |
| `limits-without-a-named-harm` | lower | G8 | none: docs/limits.md is prose and there is no typed list of limits | unmeasured (needs a typed list of limits, each with a harm field) | unmeasured |  |
| `release-tags` | higher | G9 | `git tag \| wc -l` | 0 (2026-11-18) | 0 |  |
| `tier1-seconds` | lower | G9 | `time mise exec -- scripts/tier1.sh` | unmeasured (not run: the harness runs Tier 1 and this item allows no full suite; AGENTS.md:34 says about 50 s, docs/roadmap-to-vbm.md:121 measured 196 s warm) | unmeasured |  |
| `release-candidate-seconds` | lower | G9 | `LAND_RC=1 time scripts/tier1-clean` (`LAND_RC_CMD` in .land/land.conf, timeout 3600 s) | unmeasured (a full suite with the gate cache off, plus a built tree and the network for mise) | unmeasured |  |

**Executable size (`exe-bytes-<name>`, one per shipped binary: `lung-agent`, `lung-orchestrate`, `lung-dispatch`, `lung-queue`, `lung-work`, `lung-serve`, `lung-protected`, `lung-judge-report`).** Unit `bytes`, direction lower, goal G4. `scripts/scoreboard.sh` reads the exact size of `.lake/build/bin/<name>` with `stat` (an integer, no rounding) and compares it with the floor in the fourth column of `scripts/scoreboard/<binary>.txt`: the size may fall and never rise (`--check`, which Tier 1 runs, is red above the floor; `--write` banks a fall and never a rise; its `--selftest` plants a binary one byte over its floor and shows the check fail). A binary that is not built is a typed refusal of that metric (`refused`, red under `--check`), never a size of zero and never a floor. It is measured because a verified bare-metal agent that links its own compiler (the whole Lean frontend, tens of megabytes of code nothing runs) is a defect, and because a cloud worker image carries every executable, so each byte is paid for on every host and every start. The floors are data in the baseline file, set to the sizes the build produced when the metric was added (82428904 for `lung-agent`, 2843576 for `lung-protected`); the other executables (`lung-check`, `lung-sim`, `lung-footprint`, `skeleton`) are test or probe binaries and are not shipped, so they carry no floor.

Notes.
1. The scoreboard commands need `lake` on the path; here `mise exec --` could not install the toolchain (no network), so the commands were run with the pinned `lake` directly (`mise exec --` is only a wrapper). `scripts/scoreboard.sh` prints the share to two decimals and the floor file holds hundredths of a percent, so the awk above reproduces the script's own number. The floor in `scripts/scoreboard/<binary>.txt` is 8038, 8279, 7629, 6174, 6424, 7480, 9004 and 0 deciding for each, in the order of the first seven rows; the table's floors are the values measured today, as the item asked, which hides the one binary below its real floor (lung-agent).
2. `now` was measured with the built tree of this worktree (`scripts/build-all.sh` succeeded with zero warnings; the committed tree was not changed). `lung-check` ran 89 suites in under a second because the build was warm.
3. `scripts/cgate.py` and `scripts/fgate.sh` both print FAILED against their baselines in this tree (for example `m4_allocs_turn0` 12998 against a baseline of 3002 and a budget of 3600; `m3_allocs_d0` 64 against 62; three `LungSpec` modules with `rc` or `alloc` up, two not in the baseline). I did not establish whether these are real regressions on `main` or an artefact of measuring in this jail (a mock or build path missing); the counts are reported as measured and must be rechecked on the host before anyone acts on them. The baselines were not edited.
4. `telemetry-gaps-listed` counts the headings of a study written before several items landed (for example `BlockDigest.natOf` now reads a `null` as 0, and `LungSpec.TickEvent` exists, unwired); it is a count of a document, not a live scan, and wants a typed gap list (decision 0058, order of work 4).
5. `docs/roadmap-to-vbm.md` says 50 ledger entries and a share floor of 76.05 % for `lung-agent` only; both are stale (the ledger has 39 entries, the scoreboard covers seven binaries). Re-measured values above replace them.
6. Not in the table because nothing measures it: the "outside the gate" shell and Python beyond the five files counted, and compiler trust (`docs/trusted-compiler.md`, roadmap G7).

## Health today

From the table alone:

- **Regressed:** `binaries-below-floor` is 1: `lung-agent` is at 8037 hundredths of a percent against a floor of 8038 (`scripts/scoreboard.sh --check` fails, and the release-candidate audit runs that check, so a release is blocked). `generated-c-ratchet-regressions` and `footprint-ratchet-regressions` are 7 each, and both gates print FAILED (unconfirmed, note 3).
- **Unmeasured:** `block-rate-permille`, `cost-per-landing-picodollars`, `limits-without-a-named-harm`, `tier1-seconds` and `release-candidate-seconds`. The first two are the numbers G7 exists for; `metrics-input-fields-missing` is 5 of 5 and `metrics-modules-wired` is 0, so `LungSpec.Metrics` still lacks its inputs `enqAtS` and `claimedAtS` (not in the outcome body yet; audit gap G1), and `wallS`, `promptTokens` and `cachedTokens` (written by `PoolEvent.event` but not read by `PoolRowsRead.Out`), and it is imported by no `impl/` module.
- **Far from where the goals point:** the specified share of `lung-queue` (6323) and `lung-work` (6466) is far under `lung-protected` (9004), while `deciding-glue-nodes-all-binaries` is already 0. `proof-ledger-gaps` is 45 against 31 proved claims, and 102 of 278 cited theorems are about code the entry points never run. `trust-ledger-gaps` is 13 of 39 entries. `release-tags` is 0, so no release exists to verify. `generated-c-alloc-sites` (360) is above its own recorded target (323).
- **Healthy:** `warnings`, `forbidden-constructs`, `lung-check-failures` and `pin-failures` are all 0; deciding glue is 0 in every shipped binary; `parked-agent-bytes` is 512 against the budget of 600 in `docs/measurements.md:45`.

## What a steward would do first

1. Restore the `lung-agent` floor and find out whether the cgate and fgate regressions are real: bring `binaries-below-floor` to 0 (and `generated-c-ratchet-regressions` and `footprint-ratchet-regressions` to 0, if the host confirms them), by locating the commit that lowered the share by one hundredth and fixing or reverting it, because a floor that only moves toward better is the one gate the release candidate runs.
2. Give `LungSpec.Metrics` its inputs and wire it, so that `block-rate-permille` and `cost-per-landing-picodollars` stop being `unmeasured`: this moves `metrics-input-fields-missing` from 5 to 0 and `metrics-modules-wired` above 0 (telemetry audit plan items 2 to 4), and it is the only way G7 gets a number.
3. Raise the lowest specified shares (`specified-share-lung-queue-hundredths-of-percent`, then `specified-share-lung-work-hundredths-of-percent`) and close `trust-ledger-gaps` entry by entry, because those two binaries are the farthest from the standard in `docs/roadmap-to-vbm.md:14-25` and every gap is a boundary with no written contract or no test.

## Questions for the owner

- What is the target for each metric? None is stated in the repository; in particular the target for each binary's specified share (100 % is the VBM ideal, but `docs/roadmap-to-vbm.md` gives no date or interim value) and for `trust-ledger-gaps` and `proof-ledger-gaps` (0?).
- Is the 1-hundredth shortfall of `lung-agent` a regression to fix, or a wobble that you reset as a recorded event (decision 0058, line 7)?
- Are `generated-c-ratchet-regressions` and `footprint-ratchet-regressions` real on `main`? `docs/measurements.md:38` says footprint is the efficiency yardstick and `scripts/cgate.py` a diagnostic, yet both are listed here; which is the goal, and should `generated-c-alloc-sites` stay?
- Which goals are missing? The repository states uptime ("rock-solid uptime", `README.md:5`) and recovery by replay, but no command measures them; compiler trust (`docs/trusted-compiler.md`) has no number either.
- Should targets live in this file or in a steward charter (decision 0058, line 28 leans to the charter)?
- What is the unit and bound for time metrics: is `tier1-seconds` meant to hold at about 50 s (`AGENTS.md:34`) or at the 196 s measured warm (`docs/roadmap-to-vbm.md:121`)?
- Is a count of editing files over 5 % of the last 150 commits (`overlap-aggregates-over-5-percent`) the right measure for G6, given that `scripts/scoreboard/<binary>.txt` itself is now the top aggregate (10.7 %)?
- May `docs/limits.md` gain a typed list so `limits-without-a-named-harm` can be measured (G8)?
