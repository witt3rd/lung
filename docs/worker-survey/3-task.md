# What `scripts/task` decides: in `spec/` or only in the script

- Worktree made by `scripts/wt switch -c agent/$id`, reused when branch `refs/heads/agent/$id` is already listed; other repos get `git -C "$target" worktree add "$target.wt/agent-$id" -b agent/<id> main` — script only (no `wt` anywhere in `spec/`).
- The spec knows a worktree only as text read back from the crew's output: `spec/LungSpec/Reading.lean:53` (`worktree`, `between out "task: worktree "`) and `spec/LungSpec/Records.lean:154` (`worktree := ""`).
- Task id must be one path component (`^[A-Za-z0-9][A-Za-z0-9._-]*$`, no `..`) else exit 2 — script only (`spec/LungSpec/Jail.lean` `safeComponent` is skill names, not task ids).
- Jail env assembled in the script: `LUNG_WORKDIR`, `LUNG_JAIL_RO`, `LUNG_JAIL_PATH`, `LUNG_JAIL_PROTECT`, `LUNG_PY_TIMEOUT_MS`, `LUNG_BUDGET` (default 1500000) — the mounts are spec: `spec/LungSpec/Jail.lean` `Policy` (`workdir`, `protect`, `roExtra`, `pathExtra`), theorem `home_hidden`.
- The read-only protected set is `scripts/protected-jail.sh "$work"` (script only); the refusal of a write to it is spec: `spec/LungSpec/Steward.lean:264` `refusedInfeasible (.paths [⟨.readOnly, "scripts/land-direct"⟩])`.
- In-jail gate `python3 scripts/gate-finish.py --jail`, `LUNG_VERIFY_ROUNDS` default 6, `LUNG_REQUIRE_CHANGE=1` — the decision is spec: `spec/LungSpec/FinishCheck.lean` (`Check` = finished / open_ / pattern / change / verify, `plan`, `run`, `requireChange`); the python argv is script only.
- Harness verdict runs `scripts/gate-finish.py --outside` (real HOME) and greps `done, with inherited red` — script only (`inherited red` has no match in `spec/`).
- Exit codes 0 verified / 1 check failed / 3 could not judge, plus 2 for bad usage, bad id, nothing changed, `--land` on another repo — script only (`could not judge` has no match in `spec/`).
- Other-repo fast check: `LAND_GATES_CMD` read from `HEAD:scripts/land.conf`, run as `scripts/verify-committed <rev-parse HEAD> <cmd>` — script only (`land.conf`, `verify-committed` have no match in `spec/`).
- Empty `git -C "$work" status --porcelain` means "nothing changed", exit 2, worktree left for inspection — script only.
- The harness commits: `git -C "$work" add -A` then `commit -q -m "feat: <72-char subject> <id>"`, in every case, before the verdict branch — script only; the spec only reads the fact (`spec/LungSpec/Reading.lean:63` `.crewDone id true`, `spec/LungSpec/Steward.lean` `Slot.committed`).
- Trailer `Agent-Run: kept/$id` added unless `LUNG_KEEP_RUN=off` (kept dir `LUNG_KEEP_RUN` else `${LUNG_HOME:-$HOME/.lung}/kept`) — script only (`Agent-Run` has no match in `spec/`).
- Landing: `--land` runs `(cd "$work" && "$repo/scripts/wt merge --yes)`; refused for another repo with exit 2 — script only; the spec's landing act is `scripts/land-direct` instead: `spec/LungSpec/StewardPlan.lean:77` `.startLand`.
- The id the steward hands the crew (`<request>-t<n>`) and the crew command `c.script "task"` are spec: `spec/LungSpec/StewardPlan.lean:60` `PlanCtx.taskName`, line 75 `.startCrew`.
