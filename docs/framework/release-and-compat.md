# Release, Pinning, and Compatibility Reference

Status: consumer reference (documents only, 2026-11-25). No `spec/`, `impl/`, `pool/`, or `scripts/` files are modified by this document.

Depends on `docs/framework/02-contract.md`, `docs/framework/04-roadmap.md` (§3.2, Gap 11), `docs/decisions/0081-no-feature-flags.md`, `docs/decisions/0082-pgroll-for-schema-migrations.md`, `docs/decisions/0083-lung-is-an-application-framework.md`, `spec/LungSpec/ReleaseManifest.lean`, `spec/LungSpec/ProtectedPlan.lean`, `.land/tool/docs/pin.md`, and `docs/studies/vendoring-lung/README.md`.

**Strict 6-state status vocabulary** (used throughout):
- **SPECIFIED**: Lean specification and proofs exist in `spec/LungSpec/` or `vendor/vbm-*/` (zero `sorry`).
- **BUILT**: Implemented in `impl/Lung/` or `scripts/`/`pool/`, tested in isolation or unwired.
- **WIRED**: Connected into product binaries (`lakefile.lean`) or pool/lander scripts.
- **RUNNING**: Observed live in the local fleet (cited from repository measurements, not probed from this sandbox).
- **PLANNED**: Exists only as a decision (`docs/decisions/`) or study (`docs/studies/`).
- **MISSING**: Neither specified nor implemented, or blocked on unverified inputs.

---

## 1. Overview: What Is Pinned, Fetched, and Migrated

An application built on `lung` + `vbm-*` + `vbm-land` separates small, signed control/metadata files in git from large platform binaries and shared database state:

| Surface | Location in App Repo | What Lives There | Current Status |
|---|---|---|---|
| **Lander & locks** | `.land/` (`PIN`, `land.conf`, `land.signers`, `pins.lock`, `skills.lock`, `tool/`) | Pinned `vbm-land` tool, direct-landing config, and signed dependency lock | **RUNNING** |
| **Framework runtime tree** | `.lung/` (`PIN`, `lung.signers`, `VERSION`, `MANIFEST.sha256`, `sql/`, `scripts/`, `pool/`, `skills/`) | Text manifests, SQL, worker scripts, skills; **no** compiled binaries in git | **SPECIFIED** (`LungSpec.ReleaseManifest`) / **MISSING** (distribution tree & `VERSION` `0.1.0`) |
| **Platform binaries** | Out-of-line on worker hosts (`$LUNG_HOME/bin/<sha256>`) | Stripped platform executables (`lung-agent`, `lung-serve`, `lung-work`, `lung-dispatch`, `lung-queue`, `lung-orchestrate`, `lung-protected`) fetched from `lung/artifacts.conf` mirror | **PLANNED** (`vendoring-lung/README.md` §2.2) |
| **Lean libraries** *(Lean-extended apps only)* | `vendor/<name>/` | Signed `vbm-*` library sources pinned in `.land/pins.lock` | **RUNNING** |
| **Database schemas** | `pool/sql/lung.sql` (queue) + `pool/migrations/NNNN_<name>.json` (`StatePort`) | Queue functions (`lung.*` / `pgmq.*`) and `pgroll`-managed state/domain tables | **RUNNING** (`lung.sql` queue) / **PLANNED** (`pgroll`, `[min, max]` `SchemaCompat`) |

**Why binaries are not committed to git or Git LFS (`vendoring-lung/README.md` §1.2, §2.2):**
1. Measured stripped size of all seven executables on `x86_64-linux-gnu` is ~483 MB (~182 MB gzip, ~75 MB `zstd -19`). Every worker creates per-item worktrees (`wt` / `git worktree`), and every landing creates a scratch clone; storing binaries in git or LFS multiplies disk and smudge cost by every worktree and every platform (`x86_64-linux-gnu`, `aarch64-linux-gnu`).
2. `land-pin verify` hashes the committed tree; with Git LFS it would hash pointer stubs rather than executable bytes.
3. Instead, `.lung/MANIFEST.sha256` (a few hundred bytes of text) commits the `<sha256> <bytes> <platform> <path>` table under the signed tree hash, and worker hosts fetch and verify binaries by digest during host roll.

---

## 2. Pinning `.land/` and `.lung/`

### 2.1 Tree Hash & Chain of Trust (`.land/tool/docs/pin.md`)

`vbm-land` defines one deterministic **tree hash** for any directory:
- Every regular file under the directory, **excluding** `.lake/` and `.git/` at any depth.
- One line per file: `<sha256> <path relative to directory>\n`, sorted bytewise (`C` locale) and hashed with SHA-256.
- Symlinks, special files, and paths containing newlines or backslashes are hard errors.

For `.lung/`, the chain of trust reuses this mechanism with no new cryptography:
1. **Signed annotated tag (`vX.Y.Z`):** Created by `land-release` on the distribution tree; SSH-signed by a key in `.land/land.signers` / `.lung/lung.signers`, with `tree_sha256=<hash>` in the tag message. Tags are immutable (never moved or deleted).
2. **Lock entry in `.land/pins.lock`:** One line per pinned dependency (`#` comments allowed):
   ```text
   NAME URL TAG REV TREE_SHA256
   ```
   Where `TAG` is `vX.Y.Z`, `REV` is 40 hex chars, and `TREE_SHA256` is 64 hex chars. Because `MANIFEST.sha256` lives inside `.lung/`, the lock's `TREE_SHA256` covers `MANIFEST.sha256` and every SQL/script/skill file.
3. **Manifest digest check:** Each binary fetched during host roll must match its `<sha256>` and `<bytes>` in `.lung/MANIFEST.sha256` for the host's platform triple.

### 2.2 Pinning Commands (`land-pin`)

| Command | Tier / Network | Purpose | Exit Codes |
|---|---|---|---|
| `land-pin verify` | Fast gate (offline) | Verifies every `.land/pins.lock` row matches its vendored tree hash, rejects unlocked dirs or mismatched nested copies, and runs `land-pin skill verify` (`.land/skills.lock`). | `0` ok, `1` drift/unreviewed, `2` malformed lock |
| `land-pin outdated [--json]` | Slow / scheduled (online, read-only) | Checks `library` (`.land/pins.lock`), `skill` (`.land/skills.lock`), and `tool` (`.land/PIN`) against upstream sources without modifying the working tree. | `0` current, `1` behind, `2` misuse, `3` unreachable |
| `land-pin online` | Slow / scheduled (online) | Verifies each `TAG^{}` on upstream still equals `REV` in `.land/pins.lock` (catches moved/deleted tags). | `0` ok, non-zero on mismatch/error |
| `land-pin vendor NAME URL TAG` | Maintainer / bump (online) | Fetches `TAG`, verifies SSH tag signature against `.land/land.signers` and `tree_sha256=`, exports tree, verifies tree hash, and writes `.land/pins.lock`. Never fetches on missing during `verify`. | `0` ok, non-zero on refusal |
| `land-pin update [--all] [--only NAME...] [--dry-run]` | Maintainer / bump (online, clean tree) | Atomically updates behind libraries, skills (resetting `REVIEWED` to `pending`), and `.land/tool/`, without committing. | `0` done/current, `1` refused, `2` misuse, `3` unreachable |

> **Current packaging note (`vendoring-lung/README.md` §5.3):** `land-pin vendor` today exports to `vendor/NAME/`. Targeting `.lung/` directly requires destination-directory support in `vbm-land` (**PLANNED**); until then, `vendor/lung/` works with identical verification semantics.

### 2.3 Read-Only Protection in Jails and Landers

Application agents must **never** edit `.land/`, `.lung/`, or `.land/pins.lock` locally; framework fixes go upstream and return as signed pin bumps.

1. **Worker jail (`lung-protected`, `LungSpec.ProtectedPlan` — WIRED):**
   - Reads `scripts/protected-paths.txt` if present, else `LAND_PROTECTED` from `scripts/land.conf`, else `LAND_PROTECTED` from `.land/land.conf` (`LungSpec.ProtectedPlan.chooseConf`).
   - App repositories using `.land/land.conf` must set:
     ```ini
     LAND_PROTECTED=.land/* .lung/*
     ```
     This mounts `.land/` and `.lung/` read-only inside `bwrap` worker jails.
2. **Lander (`.land/land-direct` — RUNNING):**
   - `.land/land.conf` is read from `origin/main` so a branch cannot weaken its own gates.
   - Changes to `*.signers` require explicit owner authority (`LAND_OWNER=1`).
   - **Post-rebase hook (`PLANNED`, `vendoring-lung` §3.2):** When `.land/pins.lock` or `.lung/` is touched, `.land/land.d/` re-verifies the signed tag and tree hash against `.lung/lung.signers` and refuses hand-edited `.lung/` changes that lack a matching signed lock update.
3. **Fast gate (`LAND_TEST_CMD`):** Runs `land-pin verify` offline on every landing commit.

---

## 3. `VERSION` and `.lung/MANIFEST.sha256` Verification

The pure specification for `VERSION` and `.lung/MANIFEST.sha256` is **SPECIFIED** (unwired) in `spec/LungSpec/ReleaseManifest.lean`.

### 3.1 `VERSION` SemVer Policy

- `.lung/VERSION` holds a strict `MAJOR.MINOR.PATCH` string (`SemVer.parse?`):
  - No leading `v` (e.g., `0.1.0`, not `v0.1.0`).
  - Canonical decimal components with no leading zeros on multi-digit numbers (e.g., `01.0.0` is rejected).
  - An optional single trailing newline is stripped.
- **Pre-`1.0.0` compatibility rule (`vendoring-lung/README.md` §5.2, `0083`):**
  - Any consumer-visible change—CLI verbs or exit codes of the seven binaries, host profile keys, `LUNG_*` environment variables, `lung.*` SQL function signatures or item JSON keys, or the `vbm-work` outcome alphabet—is a **minor bump** (`0.X.0`) with a `CHANGELOG` entry.
  - Internal fixes that preserve the consumer-visible surface are **patch bumps** (`0.X.Y`).
  - Major bumps (`X.0.0` post-`1.0`) and pre-`1.0` minor bumps (`0.X.0`) require an explicit maintainer/owner decision before upgrading.

### 3.2 `MANIFEST.sha256` Grammar and Completeness

Each non-empty line of `.lung/MANIFEST.sha256` has four space-separated fields (`Entry.parseLine?`):

```text
<sha256> <bytes> <platform> <path>
```

| Field | Strict Validation Rule (`LungSpec.ReleaseManifest`) | Failure (`ParseError`) |
|---|---|---|
| `sha256` | Exactly 64 lowercase ASCII hex characters (`0-9`, `a-f`). | `invalidSha256` |
| `bytes` | Canonical decimal natural number strictly greater than `0` (no leading zeros). | `invalidBytes` / `zeroBytes` |
| `platform` | Non-empty triple matching `[A-Za-z0-9_-]+` (e.g. `x86_64-linux-gnu`, `aarch64-linux-gnu`). | `invalidPlatform` |
| `path` | Non-empty relative path; must not start with `/`; no `.` or `..` segments; no empty `//` segments; no whitespace, `\`, or NUL. | `unsafePath` |
| Whole file | Non-empty manifest; no duplicate `(platform, path)` keys (`noDuplicateKeys`). | `emptyManifest` / `duplicateArtifact` / `badColumnCount` |

**Completeness (`ReleaseManifest.complete`):** A release manifest is valid only when every entry is well-formed, no `(platform, path)` key is duplicated, and every binary in `requiredBins` appears **exactly once** for every platform listed in the manifest.

### 3.3 Host Roll Verification Procedure (Fail-Closed)

At host roll, verification uses only standard host tools (`git`, `ssh-keygen`, `sha256sum`, `stat`)—never a `lung` binary as its own root of trust (`vendoring-lung/README.md` §2.3):

1. **Verify the vendored tree:** Run `land-pin verify` so `.lung/MANIFEST.sha256` is proven to match the signed `.land/pins.lock` tree hash.
2. **Filter for host platform:** Select entries where `<platform>` equals `$(uname -m)-linux-gnu` (`ReleaseManifest.forPlatform`). If zero entries match, fail closed (`unsupportedPlatform`).
3. **Fetch and verify each artifact:** Download each binary by `<sha256>` from the project's configured mirror (`lung/artifacts.conf`) into `$LUNG_HOME/bin/<sha256>`, then verify:
   - `sha256sum -c` matches `<sha256>  <path>` (`digestMismatch` fails closed).
   - `stat -c %s <file>` equals `<bytes>` (`sizeMismatch` fails closed).
   - Missing artifacts fail closed (`missingArtifact`).
4. **Quarantine on failure:** Any binary failing digest or size verification is deleted from the cache immediately, never placed on `PATH`, and the roll exits non-zero.

---

## 4. Database Schema Compatibility (`[min, max]` and `pgroll`)

Under decision `0080`, all operational state lives in shared Postgres while worker hosts roll independently. Two complementary mechanisms prevent version skew across rolling deploys:

### 4.1 Queue Layer: `[min, max]` Schema Range (`pool/sql/lung.sql`)

The `pgmq.*` and `lung.*` queue layer (`pool/sql/lung.sql`, `pool/lung-q`) is unmanaged by `pgroll` (`0082` §3); `lung.*` functions pin `SET search_path = lung, pgmq, pg_temp`.

**Target `[min, max]` compatibility contract (`PLANNED` / `MISSING` — `vendoring-lung/README.md` §5.4, `plan-I-21-1.json`):**
1. **Single schema version row:** `lung.meta` holds one row (`schema_version int`), updated idempotently by `lung.sql` (`INSERT ... ON CONFLICT DO UPDATE`, monotonically upward—never lowered).
2. **Compiled-in `[min, max]` range:** Each `lung` release declares `[min, max]` schema versions it supports (`LungSpec.SchemaCompat`, **MISSING**).
3. **Two-release expand-and-contract overlap:**
   - Release `N` accepts `[N - 1, N]` (works with both the previous schema `N - 1` and the expanded schema `N`).
   - Release `N + 1` accepts `[N, N + 1]` (may drop compatibility columns/functions needed only by `N - 1`).
   - Because `[N - 1, N]` and `[N, N + 1]` overlap at `N`, no schema version is orphaned across a single minor bump. **Never skip a minor release that bumps `schema_version`.**
4. **Fail-closed connect check:** `lung-serve`, `lung-dispatch`, and `lung-queue` read `lung.schema_version()` on connect and refuse with a typed error naming both the observed version and the binary's `[min, max]` range when out of bounds.
5. **Deploy order:** Apply `lung.sql` (expand) as the pool `ADMIN` role first (worker roles lack DDL privileges per `pool/sql/grants.sql`), then roll worker hosts one by one. Contract DDL waits for a later release.

### 4.2 State & Domain Tables: `pgroll` Expand-and-Contract (`0082`)

All operational state tables (`state-db` / plan layer) and app domain tables use `pgroll` (`pool/migrations/NNNN_<name>.json` — **PLANNED** per `0082`):

1. **Migration runner:** One designated migration runner executes `pgroll` over a direct TLS/session connection; worker hosts never run `pgroll`.
2. **Expand (`pgroll start`):** Creates dual-write triggers and a new versioned schema view beside the old view without breaking running hosts.
3. **Transaction-local `search_path`:** Each binary carries its compiled-in `StatePort.schemaVersion : String` (data, never a feature flag per `0081`) and runs:
   ```sql
   SELECT set_config('search_path', '<versioned_schema>, public', true);
   ```
   inside each transaction, issuing unqualified table names so old and new binaries read/write their respective `pgroll` views concurrently.
4. **Contract (`pgroll complete`):** Executed only after all worker hosts have rolled to the new binary; `pgroll rollback` reverts cleanly if the roll aborts before completion.

### 4.3 Host Profile Compatibility

Host profile keys (`~/.lung/host.json`) follow the absent-means-off rule ("switch idiom"): new capabilities introduced in a minor release default to off when absent, so existing host profiles remain valid without synchronous edits (`vendoring-lung/README.md` §5.4).

---

## 5. Safe Upgrade Runbook

Follow this sequence when upgrading `.land/` or `.lung/` in an application repository:

1. **Detect behind pins:** Run `land-pin outdated` (or check the scheduled `land-pin outdated` / `land-pin online` report). Never auto-apply updates without review.
2. **Check version bump & changelog:** Inspect `VERSION` / tag delta. Major bumps and pre-`1.0` minor bumps (`0.X.0`) require maintainer approval; verify whether `schema_version` or `pool/migrations/` changed (never skip a minor release that bumps `schema_version`).
3. **Bump in a clean worktree:**
   - For `.land/` or `vbm-*` libraries: `land-pin update --only <name>` (or `land-pin vendor NAME URL vX.Y.Z`).
   - For `.lung/`: update `.lung/` and `.land/pins.lock` together in one dedicated commit (do not mix application code changes into a pin-bump commit).
   - If skills updated, inspect the review aid and diffs, then run `land-pin skill review <skill> --by <reviewer>`.
4. **Land through `.land/land-direct`:** The fast gate runs `land-pin verify` offline and your project's `LAND_TEST_CMD` on the rebased commit.
5. **Apply expand SQL before rolling hosts:**
   - Run `pgroll start` (for `pool/migrations/`) and/or admin-role `lung.sql` (for queue schema expansions) before restarting workers.
6. **Roll worker hosts one at a time:**
   - Drain active leases on the host (`lung-serve` / `pool/loop`).
   - Run `land-pin verify` against the updated repo checkout.
   - Fetch platform binaries by digest from `lung/artifacts.conf`, verify SHA-256 and byte size against `.lung/MANIFEST.sha256`, and atomically swap `$LUNG_HOME/bin` / `PATH`.
   - Restart `pool/loop` and confirm healthy `lung-queue snapshot` / `lung-queue health`.
7. **Complete contract migrations:** Once every host runs the new release, run `pgroll complete` (if a `pgroll` migration was started in step 5).

---

## 6. Status Summary & Candour

| Component / Contract | Status | Where It Lives / What Remains |
|---|---|---|
| **`.land/` pinning (`land-pin verify`, `vendor`, `online`, `outdated`, `update`)** | **RUNNING** | `.land/tool/bin/land-pin`, `.land/tool/docs/pin.md`, `.land/pins.lock`, `.land/skills.lock` |
| **Protected-path enforcement (`.land/land.conf` fallback)** | **WIRED** | `spec/LungSpec/ProtectedPlan.lean`, `impl/Lung/ProtectedMain.lean` |
| **`VERSION` & `.lung/MANIFEST.sha256` verification spec** | **SPECIFIED** | `spec/LungSpec/ReleaseManifest.lean` (unwired; `ReleaseManifestCheck` & release builder pending) |
| **`.lung/` distribution tree, `VERSION` `0.1.0`, artifact upload, `vbm-land` dest dir** | **MISSING** | `docs/framework/04-roadmap.md` Gap 11, `vendoring-lung/README.md` §5.1, §5.3 |
| **Post-rebase `.land/pins.lock` tag/tree re-derivation hook** | **PLANNED** | `vendoring-lung/README.md` §3.2 |
| **`pgroll` migrations & `StatePort.schemaVersion` `search_path`** | **PLANNED** | `docs/decisions/0082-pgroll-for-schema-migrations.md` |
| **`LungSpec.SchemaCompat` (`[min, max]`) & `lung.meta` (`schema_version`)** | **MISSING** | `docs/plans/plan-I-21-1.json`, `vendoring-lung/README.md` §5.4 |

*Candour note: No `lake build`, `scripts/tier1.sh`, `land-pin`, or `psql`/`pgroll` commands were executed while authoring this document in this offline sandbox; **RUNNING** and **WIRED** statuses cite `spec/LungSpec/`, `.land/`, `docs/framework/04-roadmap.md`, and `docs/studies/vendoring-lung/README.md`.*
