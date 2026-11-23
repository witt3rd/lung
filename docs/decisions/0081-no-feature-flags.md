# 0081: No feature flags

Status: accepted (2026-11-22).

Supersedes `0075` (proposed: flags have exits). Amends `0011`, `0016`, `0020`, `0023`, `0024`, `0025`, `0026`, `0027`, `0030`, `0032`, `0041`, `0057`, `0071`, `0072`, `0073`, `0076`, `AGENTS.md` ("Features" and "Defensive coding"), and `docs/worker-brief.md` (step 3) wherever they mandate or permit feature flags, default-off rollout switches, exit dates for flags, or branch by abstraction with a flag. Aligns with `0080` (no feature flags in the database schema).

## Why (the owner's ruling)

Feature flags are a bad idea: they pollute the code, keep parallel execution paths alive, and mean that adding a feature often does not also remove the feature it replaces, leaving outstanding work. Banish them. Either we use a feature or we do not.

The repository audit (`docs/studies/flags-audit/`) measured the cost: 32 behaviour-switching `LUNG_*` environment variables (16 already ready to delete, 4 already on in production but still gated behind default-off switches), 21 on/off host-profile keys (6 dead in documentation with zero readers), 2 shadow modes, and 58 unwired spec modules (36 ready to delete, 9,020 lines of spec plus suites). Adding exit dates (`0075`) still leaves parallel paths in the tree; only banishing flags removes the mechanism that accumulates them.

## The rule

**No boolean switch that selects between two implementations or two execution paths of the same behaviour**, whether in an environment variable, a host profile, a database table, or the code.

## What replaces them

1. **Incremental delivery without a flag (branch by abstraction).**
   The spec change lands first as an unwired proved module (imported by nothing). Then **one wiring change** switches the implementation to it **and deletes what it replaces**. The wiring commit is the switch, and `git revert` is the rollback. There is no intermediate state where both paths live behind a toggle.

2. **Replacing something requires deleting it.**
   A change that replaces an existing behaviour lands with the deletion of what it replaces, or belongs to an initiative that cannot close until the deletion has landed. In the plan layer, this is enforced by a `'replaces'` link (the plan layer's rule once that exists; until then, the brief of the item names the deletion item).

3. **Expand-and-contract stays bounded.**
   Expand-and-contract for an interface or a schema stays (add beside the old, migrate callers, delete at zero references), but the contract step is planned in the same initiative and is never left over.

4. **Staged confidence is data or equivalence, not a flag.**
   How much a new behaviour is trusted is **data about where it applies** (a class's learned autonomy, a project's route), not a second code path. A new implementation of an existing function is proved equivalent by a differential check against the old implementation, and then replaces it outright.

5. **What is NOT a flag and stays.**
   - **Configuration values an operator varies**: which provider route, a runaway ceiling for money or the machine (`docs/limits.md`), a path, a credential, or a model name—because a value picks among data and never between two copies of the logic.
   - **Harness seams**: the seams a test needs to substitute a boundary.

## The line between flags and configuration (examples from lung)

From `docs/studies/flags-audit/` (which audited 164 distinct `LUNG_*` environment names and 21 host-profile keys):

- **Forbidden behaviour switches (flags to retire):**
  - Environment switches that select between old and new execution paths of the same behaviour: `LUNG_OUTCOMES`, `LUNG_TASK_OUTCOME`, `LUNG_SESSION`, `LUNG_TASK_SESSION`, `LUNG_SPEND`, `LUNG_EDIT_STEER`, `LUNG_FINISH_JAIL_TESTS`, `LUNG_MEMORY`, `LUNG_CALL_PROGRESS`, and dead/legacy switches such as `LUNG_LAND=mock` and `LUNG_REVIEW_ENFORCE`.
  - Host-profile switches that gate rollout paths: `addressed`, `identities`, `stage_timing`, `memory`, `judge_shadow_model`, and dead keys still in docs (`work`, `serve`, `dispatch`, `supervise`, `orchestrate`, `review_enforce`).
- **Configuration values and harness seams that stay (not flags):**
  - Provider routes, models, and endpoints (data): `LUNG_MODEL`, `LUNG_PROVIDER`, `LUNG_BASE_URL`, `LUNG_JUDGE_MODEL`, `classes`, `route_default_class`, `route_default_level`.
  - Runaway ceilings and machine limits (`docs/limits.md`): `LUNG_FUSE_USD`, `LUNG_ALLOWANCE_USD`, `LUNG_CALLS_PER_HOUR`, `LUNG_TIMEOUT_MS`, `claim_reserve_gb`, `orchestrate_fuse_usd`.
  - Paths and credential pointers: `LUNG_HOME`, `LUNG_WORKDIR`, `LUNG_API_KEY`, `oauth_dir`, `LUNG_MEMORY_PROFILE`.
  - Harness seams and test hooks: `LUNG_TASK_BIN`, `LUNG_TASK_LAUNCH`, `LUNG_JAIL_RO`, `LUNG_GATE_JUDGE`, `--test-crash-after` (replacing `LUNG_CRASH_AFTER`), and test-only CLI opt-outs (`--no-orient`, `--no-skills`, `--no-sig`).
  - Distinct operational modes invoked as explicit CLI subcommands/flags (not rollout toggles): `lung-agent review`, `lung-agent chat`.

## The transition

Existing flags remain in the codebase today and are retired by a dedicated plan queued after this decision (`docs/studies/flags-audit/slices.md` provides the starting inventory).

- **No gate is added now.**
- **Exit criterion:** a rule that must be obeyed needs a gate; the transition closes when the last existing flag is retired and a check that refuses any new behaviour-switching flag lands (dated by the retirement plan).
