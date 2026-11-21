# Vendoring lung into a project (study, docs only)

Status: a study and a plan, not a decision. Nothing here is built. Written 2026-11-18 from the tree at `61d52dd` (main, with decision 0056 proposed). The first project is a TypeScript, SQL and edge-platform product with **no Lean toolchain** and Git LFS configured; every "project" below means a repository like it.

## 0. What was read, what was measured, what was not

**Read in full:** `docs/decisions/0056-one-product-many-deployments.md`, `0036-lung-takes-the-family.md`; `lakefile.lean`; `.land/PIN`, `.land/land.conf`, `.land/pins.lock`, `.land/land.signers`, `.land/lean.conf`, `.land/land.d/*`; `.land/tool/docs/pin.md`; the skills `vendor-a-library`, `update-vbm-land`, `release-a-library`, `release`; `scripts/protected-paths.txt`, `scripts/pin-roots.txt`; `pool/loop`, `scripts/wt`; `docs/pool-hosts.md` (the first 80 lines); `pool/README.md` (all but the tail).

**Read in part:** `scripts/task` (lines 1 to 112 and the greps below them); `impl/Lung/WorkMain.lean` (lines 165 to 262: the claim to the launch); `impl/Lung/ProtectedMain.lean` (the `main`); `spec/LungSpec/JailProtect.lean` (the header and the first 60 lines); `spec/LungSpec/WorkRun.lean` (the `landCmd` clause only); `.land/tool/bin/land-direct` (the protected-set, hook and drift-check lines); `.land/tool/bin/land-release` (its header and the tag lines); `pool/sql/lung.sql` (the first 60 lines and a grep for `version`/`migrat`/`schema`); `docs/trust-boundary.md` (the first rows); `docs/studies/mesh-wiring/README.md` (sections 0 to 3, step 4 head).

**Not read (every claim about them is an inference):** decisions 0043, 0047, 0053, 0055 and `docs/roadmap-to-vbm.md` (the task named them as the reason for the style, not for this study); `.land/tool/bin/land-pin`, `land-update`, `land-release` and `lib/*.sh` beyond the lines named above (I rely on `pin.md` for what `land-pin` does, not on its code); vbm-land's README, `docs/signing.md` and `install`; `spec/LungSpec/ProtectedPlan.lean` (its body); `impl/Lung/Python.lean` and the jail (`bwrap`) beyond a grep; `pool/conformance.sh`; `pool/sql/grants.sql` beyond a grep; `pool/enqueue`, `pool/task`, `pool/repo-cache` bodies; `docs/limits.md`; any host's `host.json` (none exists on this machine).

**`LungSpec.Deployment` is not landed:** `ls spec/LungSpec | grep -i depl` and `grep -rl Deployment spec` find nothing. Section 4 therefore describes today's deployment data (the host profile), not a spec.

**Measured here, on x86-64 Linux (glibc), in this worktree's `.lake/build/bin`** (built 2026-11-18 08:3x; `~/.lung/pool/bin`, the directory the task named, does not exist on this machine, so I measured the build output, which is what a release would copy). Stripping and compressing were done on COPIES in a `mktemp -d` directory that was removed. **Not run:** any lung binary (I did not run a stripped binary: that a stripped `lung-agent` still works is untested), a build, Tier 1, a second build for reproducibility, any aarch64 or musl build.

## 1. What lung would ship as a release

### 1.1 The artifacts

| artifact | what | source in this tree | size (measured) |
|---|---|---|---|
| executables | `lung-agent`, `lung-serve`, `lung-work`, `lung-dispatch`, `lung-queue`, `lung-orchestrate`, `lung-protected` | `lakefile.lean` (`lean_exe`), `substrate/http.c` | table 1.2 |
| SQL layers | `lung.sql`, `grants.sql`, `producer-role.sql`, `pgmq.sql` (pgmq v1.13.1 as plain SQL), `PGIMAGE`, `PGIMAGE.plain` | `pool/sql/`, `pool/` | `pool/sql` 90,039 bytes (`pgmq.sql` 76,859 of them); `pool/` 165,134 bytes with the shell |
| the pool's shell | `loop`, `task`, `enqueue`, `lung-q`, `repo-cache`, `inbox`, `dump`, `pool-fold`; `scripts/task` (14,632), `scripts/wt` (1,060), `scripts/verify-committed` (1,835) | `pool/`, `scripts/` | about 90 KB of text |
| skills and profiles | the `lung` skill (the vbm-land skills are the project's `.land` skills, not lung's); the host profile and `mesh.json` are DATA, shipped as an example only | `.agents/skills/` (10 skills, 41,682 bytes in all) | tens of KB |
| contracts | the specs (`spec/LungSpec/*.lean`: 196 files, 2,829,264 bytes) read as documents; the port contracts of 0007 §11 | `spec/` | 2.8 MB as source |
| conformance suites | `pool/conformance.sh` (21,521 bytes: the queue port's laws against a real Postgres+pgmq) is the one a DEPLOYMENT must run; the `lung-check` suites (`impl/Lung/*Check.lean`) judge lung's own tree and stay upstream | `pool/`, `impl/` | `lung-check` 133,761,088 bytes: NOT shipped |

NOT shipped (development machinery or lung-only): `lung-check`, `lung-sim`, `lung-footprint`, `skeleton`, `scripts/tier1*`, the closure gates, `vendor/` (76,002,386 bytes of Lean source: the project needs the compiled result, not the proofs' sources), `.land/tool/lean`.

### 1.2 The executables: linking and sizes

All seven are one ELF each, x86-64, **dynamically linked against glibc only** (`readelf -d` on `lung-agent` lists `libc`, `ld-linux`, `libpthread`, `libdl`, `librt`, `libm`; no `libssl`, no `libcrypto`, no `libleanshared`). The Lean runtime, the Lean libraries they import and OpenSSL 3.6 (`-lssl -lcrypto`, taken static from the toolchain, `docs/trust-boundary.md`) are inside. `lung-agent` and `lung-orchestrate` are `-no-pie` (the lakefile says so; `file` reports the other five as PIE). All are `with debug_info, not stripped`: that is why each of the six large ones is about 119 to 124 MB.

| binary | raw bytes | stripped (`strip` on a copy) | gzip -6 |
|---|---:|---:|---:|
| `lung-agent` | 123,733,224 | 82,296,160 | 31,762,864 |
| `lung-orchestrate` | 122,525,584 | 81,331,168 | 31,377,290 |
| `lung-serve` | 119,193,152 | 79,169,240 | 29,432,845 |
| `lung-dispatch` | 119,122,224 | 79,114,584 | 29,406,986 |
| `lung-work` | 119,059,104 | 79,064,728 | 29,388,068 |
| `lung-queue` | 118,947,152 | 78,973,656 | 29,351,899 |
| `lung-protected` | 4,452,208 | 2,842,552 | 933,717 |
| **the seven** | **727,032,648** | **482,792,088** | **181,653,669** |

More: `lung-agent` alone, zstd -19: 21,075,141; xz -6: 20,061,000. The seven stripped, in one tar, `zstd -19 --long=27`: **74,739,352 bytes** (about 75 MB per platform per release). `sha256sum` of the stripped `lung-agent` takes 0.15 s; zstd decompression 0.10 s. Six of the seven carry the same Lean runtime and library closure, so the cost is dominated by what each reaches; a single multi-call binary would be smaller on disk: **not measured, not proposed here.**

**Platform matrix.**

| platform | needed? | status |
|---|---|---|
| `x86_64-linux-gnu` | yes: every host named in `docs/pool-hosts.md` (x, chef, et, mcfeely, roger) is Linux; this machine is x86-64 | built and measured. Highest glibc symbol version referenced: 2.25 (`lung-agent`), 2.17 (`lung-work`, `lung-protected`). That is what THIS build host's libc linked, not a floor tested on an older one: a release must be built on the oldest glibc it promises. |
| `aarch64-linux-gnu` | yes if any worker is aarch64. The fleet skill's description says "twins are aarch64"; I did not read it further | NOT built. The vendored `vbm-simd` has a NEON path (its `docs/SPEC.md` says so) and a portable one, so the libraries are not the obstacle; whether `substrate/http.c` and the lakefile build there is untested |
| macOS, Windows, musl | no | the worker's jail is `bwrap` (`impl/Lung/Python.lean` mentions it; the pool uses systemd slices): Linux-only by construction. A developer laptop is not a worker |

A worker host also needs, by what the scripts call: `bash`, `git`, `python3`, `jq`, `psql`, `column`, `timeout`, `mise`, `wt` (Worktrunk), `bwrap`, and (today's default launcher) `doppler`. The project's own build tools (Node, a package manager) are NOT lung's: the host profile has data keys for them (`tools.<project>`, `ro`, `prep`, read in `WorkMain.lean`), run outside the jail (the jail has no network), which the TypeScript project must fill in.

## 2. How a project consumes it

### 2.1 The directory and the chain of trust

`.lung/` in the project, the sibling of `.land/`, holding only what is small and text, plus a manifest of the big bytes:

```
.lung/
  PIN                  source, version, commit, tree_sha256   (like .land/PIN)
  lung.signers         the release signer(s) (an ssh allowed-signers file, taken out of band on first install)
  MANIFEST.sha256      one line per artifact:  <sha256> <bytes> <platform> <path>
  scripts/ pool/       task, wt, verify-committed, loop, enqueue, ... (text)
  sql/                 lung.sql, grants.sql, producer-role.sql, pgmq.sql, PGIMAGE
  skills/              the lung skill
  VERSION
```

`.land/pins.lock` gets one line, `lung URL vX.Y.Z REV TREE_SHA256`, exactly like the eight libraries today (`.land/pins.lock`). The chain is the one that already exists, with ONE new link at the end:

1. **a signed annotated tag** `vX.Y.Z` on lung's release tree (made by `land-release`; its message holds `tree_sha256=`; `pin.md` §2);
2. **the tree hash** (`pin.md` §1: sha256 over the sorted `sha256 path` lines of every file) binds every file of `.lung/`, **including `MANIFEST.sha256`**;
3. **the manifest** binds each binary: its digest and size, per platform.

So one signature, one existing tool, no new cryptography: change a digest in the manifest and the tree hash changes; change the tree and the tag no longer matches.

### 2.2 Where the bytes live: fetched and verified at deploy (the choice), not Git LFS

**Proposal: the binaries are NOT in the project's repository.** The manifest is (a few hundred bytes). A worker host, when it is rolled (`docs/pool-hosts.md` "Rolling a host", step 3: copy the binaries to `~/.lung/pool/bin`), fetches each binary of its platform by digest into a content-addressed directory `$LUNG_HOME/bin/<sha256>`, verifies it, and only then puts it on its `PATH`. Where it fetches from is the PROJECT's data (a mirror URL template in `lung/artifacts.conf`, its own file): the digest makes any mirror safe, so nothing in the release names a host or a forge (the AGENTS.md rule: generic).

**Why Git LFS loses**, each reason from a measured or read fact:
1. **Size times worktrees.** One platform is about 483 MB stripped (182 MB gzip; LFS stores objects as they are, so the 483 MB). Every worker makes a worktree per item (`scripts/task`, `WorkMain.lean`: `git worktree add` or `wt switch`), every landing makes a scratch clone: each would smudge `.lung/bin/` or run with pointer files. A pointer file executes nothing: a worktree made with `GIT_LFS_SKIP_SMUDGE` has no binary at all.
2. **History.** Each pin bump adds 75 to 480 MB to LFS storage and to the quota of the project's host, per platform, forever (a tag is never moved or deleted: `release-a-library`).
3. **The tree hash covers the pointer, not the bytes.** `land-pin verify` hashes the files in the tree: with LFS those are pointers, so the drift check would pass while the binary is anything. LFS does check the object's sha256 on smudge, but that is LFS's check, outside the lander's gate and outside the signature chain; the chain above has to be re-established by a second step anyway. With the manifest in the tree and the bytes outside, there is ONE verification and it is ours.
4. **The builder must not carry the runtime's weight.** The edge-platform product's CI and its builders clone the repository too; 0056 wants the project's repository to hold the product, not the harness's executables.
5. **Platform multiplication.** x86-64 and aarch64 would double it; the manifest just gets lines.

**What the fetch loses:** an offline roll needs the cache or a mirror, and a missing artifact is a hard failure, never a download from elsewhere (the `pin.md` rule, "there is no fetch-on-missing mode", applied: the fetch is a step of the ROLL, never of a run). Accepted.

### 2.3 The exact verification step

At **two moments**, with only tools that exist on every host (`git`, `ssh-keygen`, `sha256sum`), and none of lung's own binaries (a binary cannot be the root of trust for itself):

**(a) At a pin bump** (the project's item, section 3): `land-pin vendor lung URL vX.Y.Z` (today's command; its destination and the tree to export are in 5.3) REFUSES unless the tag is annotated, signed by a key in `.land/land.signers` (for lung: `.lung/lung.signers` appended, see 5.3), its message has exactly one `tree_sha256=`, and the exported tree hashes to it (`pin.md` §4).

**(b) At every roll, on the host, offline against the repository's `.lung/`:**
```
land-pin verify                                    # the tree of .lung/ equals the lock line (so MANIFEST.sha256 is the signed one)
p=$(uname -m)-linux-gnu
awk -v p="$p" '$3==p {print $1"  "$4}' .lung/MANIFEST.sha256 > /tmp/want      # <sha256>  <path>
# for each line: fetch the artifact by digest from the mirror (project data), then:
sha256sum -c /tmp/want                             # every binary equals its digest, else exit 1 and nothing is put on PATH
stat -c %s <file>                                  # equals the size column
```
A binary that fails is deleted from the cache, never run. `land-pin verify` already refuses an edited, added or deleted file under the vendored tree; the `sha256sum -c` step is what is new.

**What I ran** (in a throwaway directory, removed): `ssh-keygen -Y sign -n lung-release` over a manifest file and `ssh-keygen -Y verify -f signers -I lung-release -n lung-release -s M.sig < M`: `Good "lung-release" signature`, exit 0; a one-character change to the manifest: `Could not verify signature`, exit 255; the wrong namespace: exit 255. This is the primitive an alternative detached signature would use; the proposal needs only the git-tag signature `land-release` already makes (`gpg.format=ssh`), which I did NOT exercise.

## 3. The upgrade flow and the read-only rule

### 3.1 A bump is an item that lands through the PROJECT's lander

1. `land-update --check`'s analogue: a scheduled item, `land-pin online` (the slow tier, `pin.md` §4), reports a newer tag of `lung` ("newer tags are reported, never applied").
2. An item (a worker of the project, or a person) runs `land-pin vendor lung URL vX.Y.Z` in a worktree, rolls the SQL (section 5.4) in the commit only as files, and commits `.lung/` and `.land/pins.lock` together, one commit, nothing else in it (`update-vbm-land` step "Do not mix").
3. The commit lands with the project's own `.land/land-direct`: the rebase onto main, the project's Tier 1, the vendored-copy drift check (`land-check` runs in `land-direct`, read at line 311 of the tool: it is for `.land/` only, see 3.2).
4. After the landing, hosts are rolled one at a time (drain, fetch and verify as 2.3, restart `pool/loop`; `docs/pool-hosts.md`). **A major or pre-1.0 minor bump needs a person's decision** (`update-vbm-land`'s rule for majors).

### 3.2 Read-only: three layers, and the gap I found in each of two

An agent in the project must not edit `.lung/` and must not edit the lock line that blesses it. The existing mechanism is the **protected set**: `LAND_PROTECTED` in `.land/land.conf` (the project's; lung's is `.land/*`) and the jail's read-only list (`lung-protected`).

| layer | what it does today | what it needs for `.lung/` |
|---|---|---|
| **The jail** (the worker's own writes) | `lung-protected ROOT` prints the read-only set from `scripts/protected-paths.txt`, else `LAND_PROTECTED` in **`scripts/land.conf`**, else `scripts/land-direct` plus `*.signers` and `*.pub` (`ProtectedMain.lean` reads exactly those two paths; `JailProtect.lean` header). | **GAP.** A project with vbm-land has `.land/land.conf`, not `scripts/land.conf`: the set falls to the default and `.land/*` and `.lung/*` are writable in the jail. The project can add a `scripts/protected-paths.txt` listing `.lung/`, `.land/` and `.land/pins.lock` today (its own list wins) at the price of one more file; the principled fix is that `LungSpec.ProtectedPlan` reads `.land/land.conf` as well (plan item 6). |
| **The lander** (what may land) | `.land/land.conf` `LAND_PROTECTED`; in the code I read, touching a protected path is NOT a refusal: `land-direct` prints `protected set: TOUCHED (...): allowed, every gate must pass`, exports `LAND_PROTECTED_TOUCHED`, and the **post-rebase hook** decides (a hook that exits non-zero is exit 12, "refused"). A changed `*.signers` that exists refuses unless `LAND_OWNER=1`. | **GAP.** `land-pin verify` alone does not stop an agent from editing a file under `.lung/` AND the lock line to match: the check is "tree equals the lock". The project needs a post-rebase hook, in `.land/land.d/` (protected by `.land/*`), that for every changed `.land/pins.lock` line of `lung` **re-derives the evidence**: fetch the tag, verify its signature with the signers file, recompute the tree hash of the exported tree, and compare it with the committed `.lung/`; and that refuses any change under `.lung/` with no such matching lock change. A hand-edited `.lung/` then cannot land, and a legitimate bump (signed) lands whoever makes it. The signers file stays owner-only (`LAND_OWNER=1`, already enforced). |
| **The gate** | The project's `LAND_TEST_CMD` runs on the rebased commit. | `land-pin verify` in it (the `vendor-a-library` skill's step 3) and the hosts' `sha256sum -c` at roll. The gate and its runner belong in the protected list too, as in lung's own (`scripts/tier1.sh`, `scripts/tier1-clean`). |

**A fix goes upstream.** A defect in lung found by a project's agent becomes an item in LUNG's queue (`pool/task lung "..."` for a person; 0056 says a project's agent may `send` it to lung's steward, which needs the mesh `send` step, not built: `docs/studies/mesh-wiring`). The fix lands through lung's own gates, is released, and returns as step 3.1. **Open:** the project's builders and lung's queue are two deployments; who may enqueue across them and with which database role is not designed here (`pool/sql/grants.sql` has roles for host, door, admin and view; I did not read how a foreign enqueuer would be granted).

## 4. The project's OWN files (not vendored)

| file | whose | content |
|---|---|---|
| `lung/deployment.json` (or `LungSpec.Deployment`'s file when it lands, 0056 order step 1) | the project | the typed binding of each port to an adapter, secrets by NAME only. **Today the nearest thing is the host profile** (`~/.lung/host.json`, a HOST's file, not the project's): id, labels, `queue` {host, port, db}, `repos` and `repo_url(s)`, `landers`, `tools`, `ro`, `prep`, `model`, `classes`, route defaults, `usd_cap`, `work`/`serve` switches (`docs/pool-hosts.md`, `pool/README.md`). Per host and machine specific, so it stays out of the repository; the project's repository holds the TEMPLATE and the validated binding. |
| `lung/artifacts.conf` | the project | the mirror URL template for the digest fetch of 2.2. Not in the release. |
| `lung/profiles/*.json` | the project | the agent profiles: roles are DATA (AGENTS.md invariant 2): tool sets, the finish gate, model class routing |
| `lung/charter.md` | the project | the project's charter: budgets per project and per tenant (0056 consequences; 0055 is the source and I did not read it) |
| `AGENTS.md`, `.agents/skills/*` | the project | the project's instructions, stacked along the path tree (`docs/instructions.md`: every `AGENTS.md` from the root down is read by the agent; the closest skill of a name wins). Lung's `AGENTS.md` is lung's: it does not ship, and **an agent working in the project must never be told lung's principles** by accident |
| `.land/land.conf`, `.land/land.d/*` | the project | its lander settings (the vbm-land model: "the repository's own `scripts/` stays its own"). `LAND_PROTECTED` lists `.land/* .lung/*` |
| `.lung/` | **lung** | read-only; never in this table |

**Two builder-versus-runtime rules from 0056 that decide where these live:** a builder host never holds a runtime credential, and a runtime agent never edits code. The pool database, the host profile and the worker's secrets of the BUILDER deployment are the project's (and are not the product's customer database).

## 5. What lung must change to be vendorable

Found by reading; each is a gap, not a guess, unless marked.

### 5.1 A release pipeline for the binaries
`land-release` makes a signed annotated tag on `origin/main`'s head whose message records `tree_sha256=` of the exported HEAD (header of the tool; `pin.md` §2). **Missing:**
- **A VERSION and a first tag.** `ls VERSION` fails and `git tag` is empty: lung has never been released.
- **A tree to release that is not the source tree.** The tag's tree is lung's whole source (the 76 MB of `vendor/` among it), which a project does not want vendored. The release needs a **distribution tree** (the layout of 2.1) made from main, and a tag on THAT. `land-release` tags HEAD, so the distribution is a commit on a release branch (`rc/vX.Y.Z` already exists in the tool for candidates) or in a repository of its own: undecided, see the plan.
- **A build that is the same on every host.** `scripts/build-all.sh` builds with whatever `cc` and libc the host has; the artifacts' digests are the release. Nothing tests that two builds of one commit give the same bytes (Lean's output includes absolute paths in `debug_info`? **not tested**), nor which glibc is the floor. The release is built ONCE, on the release candidate (`LAND_RC_CMD`, already the place for the full suite), on a build host with the oldest glibc, stripped, and the digests are what is signed. If the binaries are not reproducible, the manifest says "built on <host>", and a second builder cannot check it: accept, state it.
- **An artifact store keyed by digest** and a way to put the seven files there. Not designed: no step of lung uploads anything today.
- **A release key and signer file.** `.land/land.signers` in this tree lists vbm-land's release key. Lung's own release key is a new line (rotation: "a new key is a NEW LINE", `land.signers` header), custody on the maintainer's host (`release-a-library`: "Copy the release key off its host" is forbidden). A project copies lung's signers file out of band on its first install.
- **The gates for a release.** `land-release --rc` runs `LAND_RC_CMD` (`scripts/tier1-clean && scripts/scoreboard.sh --check && python3 scripts/cgate.py`, `.land/land.conf`); a distribution check (manifest well-formed, every shipped binary present once per platform, size and digest match) is new.

### 5.2 Versioning and what counts as the surface
`release-a-library`: before 1.0 a change a consumer can see is a minor version; one that alters none is a patch; first release `0.1.0`. **Lung's consumer-visible surface**, stated once so that "visible" has a meaning: the verbs and exit codes of the seven binaries; the host profile keys and their meaning; the environment variables read and set (`LUNG_*`); the SQL functions' signatures and the item JSON keys (`lung.send/claim/renew/finish`, `pool/sql/lung.sql`); the typed outcome alphabet (`vbm-work`). A change to any is a minor bump with a line in a CHANGELOG (lung has none today). This is also the compatibility surface of 5.4.

### 5.3 The vendored layout and the tool that places it
`land-pin vendor NAME URL TAG` "exports the tagged commit to `vendor/NAME/`" (`pin.md` §4) and refuses an unlocked directory under `vendor/` (check 2 of `verify`). `.lung/` therefore needs either a small upstream change (a destination directory per lock line, a vbm-land item) or a project accepting `vendor/lung/`. This study prefers `.lung/` (the protected-set globs and the humans' habit follow `.land/`) and counts the vbm-land change as plan item 9. Until it lands, `vendor/lung/` works with no tool change and everything else here holds with the path renamed. `lung.signers` in 2.1 is then simply an addition to the project's `.land/land.signers`; I kept it listed because a second signer's keys deserve a visible line in review (`land.signers` rule: "a change is a key change: it is reviewed like one").

### 5.4 The compatibility rule with the project's pool database
**Today there is no schema version.** `pool/sql/lung.sql` is idempotent (`create schema/table if not exists`, `create or replace function`); a grep of `pool/sql/lung.sql` for `version`, `migrat` finds none (the hits are in `pgmq.sql`). `pool/README.md` and `docs/pool-hosts.md` show a rolled binary and a re-run of the SQL as the migration (`lung-queue blocks --requeue` "needs `lung.original` in the store: re-run `lung.sql` and `grants.sql`"): the database and the binaries move together by hand. A project's pool database is its own and may be several releases behind a host's binary. The rule to adopt:
1. **The schema has a number** (`lung.meta`: one row, `schema_version int`) set by `lung.sql` (idempotent: `insert ... on conflict do update` only upward) and **each release states `[min, max]` it works with**: its binaries read the number at connect and refuse, with a typed error naming both numbers, outside the range.
2. **Expand, then contract, over two releases** (AGENTS.md "Expand-and-contract for any interface or schema"): release N adds beside the old and works with schema N-1 and N; release N+1 may drop what N-1 needed. A project therefore never skips a minor that bumps the schema.
3. **Order of a roll:** apply the SQL (the expand) first, by the pool's ADMIN role (never a worker's: `grants.sql` gives a host role six functions and nothing else), then roll hosts as in `docs/pool-hosts.md`; the contract step is a LATER release's SQL.
4. **The host profile has the same rule**: a key a release starts requiring is a minor bump and is absent-means-off ("Switch idiom": `work`, `serve`, `route`...), so an old profile keeps working.

### 5.5 The minimal embedding interface
What a project must be able to rely on, and nothing else (every other detail is lung's):
- **Commands:** `lung-serve HOST_PROFILE QUEUE LEASE BEAT` (a host's tick), `lung-work run|reap`, `lung-queue`, `lung-dispatch tick`, `lung-orchestrate`, `lung-agent`, `lung-protected ROOT [REV]`; `pool/task REPO "intent" --done-when ...` and `pool/enqueue` to put work in; their exit codes (`pool/task`: 2 refused, 3 database unreachable).
- **The data the project supplies:** the host profile, the queue's address, the lander it already has (`.land/land-direct`: `WorkRun.landCmd` already prefers it, theorem `landCmd_vendored`), `AGENTS.md`, skills.
- **The seams already there:** `LUNG_TASK_BIN`, `LUNG_TASK_LAUNCH`, `LUNG_TASK_REPO`, `LUNG_TASK_RO`, `LUNG_TASK_PATH`, the profile's `lung_bin` and `repos.lung` (the directory that holds `scripts/task` and `pool/repo-cache`: a vendored `.lung/` can be that directory if it has the same `scripts/` and `pool/` layout, which 2.1 keeps, so **a first working version needs no code change**).
- **Blocking dependencies in the scripts, found by reading:**
  1. `scripts/task` runs `toolchain=$(mise exec -- lean --print-prefix)` for EVERY task and mounts it in the jail (`LUNG_JAIL_RO`, `LUNG_JAIL_PATH`): **a project with no Lean toolchain fails here**. The toolchain is needed only for lung's own tree; for a foreign project it must be absent, not required.
  2. `scripts/task` defaults its launcher to `doppler run -p fleet -c dev_work --` (`LUNG_TASK_LAUNCH` overrides it) and `pool/loop` hardcodes `doppler run -p fleet -c dev_work` and a password variable named for a host: a default that is ours, against the "generic" rule; the secret store is a PORT.
  3. `pool/loop` runs `git -C "$HERE/.." pull --ff-only origin main` every 20 s: a vendored `.lung/` is not a clone and must not pull.
  4. For a foreign project the finish check is `LAND_GATES_CMD` in **`scripts/land.conf`** (`scripts/task`); a project with `.land/land.conf` names none and "its Tier 1 runs at landing". Same path assumption as the jail's.
  5. A worker also reads `repos.lung` to find `pool/repo-cache` and `scripts/task`: the profile of every host must name the vendored directory, which is data.

## 6. The plan: ten small items

Each is one item for the pool (about 150 lines of production code, spec first, a flag that defaults off). The order is the dependency order; 1 to 4 are lung's, 5 and 6 are lung's wiring, 7 and 8 are the pipeline, 9 is upstream, 10 is the project's.

1. **Decision 0057: the vendoring contract.** Accept sections 2 and 5: the chain (signed tag, tree hash, manifest, digest), bytes fetched by digest and not LFS, the version surface of 5.2, the compat rule of 5.4. Docs only (inert).
2. **`LungSpec.ReleaseManifest`** (spec, unwired): the line grammar `<sha256> <bytes> <platform> <path>`, strict decoding (64 hex, size > 0, a safe path, no duplicate (platform, path)), and `complete`: every shipped binary exactly once per listed platform. Theorems with non-vacuity witnesses; a suite against the real `sha256sum -c`.
3. **`LungSpec.SchemaCompat`** (spec, unwired): `accepts (min max have : Nat)`, the expand-contract rule as a theorem (a release N accepting `[N-1, N]` and `N+1` accepting `[N, N+1]` leave no schema accepted by neither across one bump), and the typed refusal naming both numbers.
4. **`lung.meta` in `pool/sql/lung.sql`**: the version row, `lung.schema_version()`, its grant to every role, and a law in `pool/conformance.sh` (Tier 2). Idempotent; never lowers the number.
5. **Wire the check** in `lung-serve`, `lung-dispatch` and `lung-queue` behind a host profile key (absent = off), refusing outside the range with the typed error. Test at the process boundary against the queue port fake.
6. **`LungSpec.ProtectedPlan` reads `.land/land.conf`** as well as `scripts/land.conf` (the list in `scripts/protected-paths.txt` still wins), wired in `lung-protected`: the jail then keeps `.land/*` and `.lung/*` read-only in a project that has only the vendored lander. Run the real `lung-protected` on three repository shapes, one with only `.land/land.conf`.
7. **Make `scripts/task` and `pool/loop` vendorable:** the Lean toolchain only when the target is lung itself; the launcher and the secret command from the host profile (default: none), no `git pull` when the directory is not a clone. Test: `scripts/test_task.sh` against a scratch repository with no `lean` on `PATH`.
8. **The distribution builder:** a script (replacing one: a new file in `scripts/` requires deleting one) that, on the release candidate, builds the seven binaries stripped, writes `MANIFEST.sha256` per platform, assembles the tree of 2.1 and checks it against item 2's spec. Measures and records whether two builds of one commit give the same digests, and the glibc floor on the build host. x86-64 first; aarch64 only when a worker needs it.
9. **The release and the pin, with vbm-land:** an upstream item for vbm-land (a destination directory per `land-pin vendor` lock line, so the tree lands at `.lung/`; `land-release` for a distribution tree) and lung's side: `VERSION` 0.1.0, a CHANGELOG, lung's release key line, the artifact upload by digest. Verified by cutting `v0.1.0` and running `land-pin vendor` and the 2.3 step in a scratch repository, reading the first minute of the output.
10. **The project's side** (in the project's repository, through ITS lander): install `.lung/`, add the lock line, `LAND_PROTECTED=.land/* .lung/*`, the post-rebase hook of 3.2 (re-derive the evidence of a changed lock line), `lung/artifacts.conf`, the first host profile; then a canary item (a one-line change in a scratch area, caps of 1 to 3: `LUNG_MAX_TASKS`, `LUNG_CALLS_PER_HOUR`, a short `timeout`, a watcher) landed by a worker through the project's lander. Done when the item lands and a deliberate hand edit of `.lung/` is refused.

## What I doubt (not checked)

- That a stripped binary runs (Lean's runtime, the `-no-pie` image, `debug_info`): untested.
- That `land-pin verify`/`vendor` behave as `pin.md` says, in the version vendored here (v0.21.0): I read the document, not the tool.
- That the project's lander, `.land/land.d/post-rebase`, receives `LAND_PROTECTED_TOUCHED` and a lock diff in the way I describe: read from `land-direct`'s lines 296 to 310 only.
- The jail gap in 3.2: from `ProtectedMain.lean`'s two `readAt` calls and the header of `JailProtect.lean`, not from running `lung-protected` on a repository with only `.land/land.conf`.
- That a foreign project's worker works today with the profile keys named in 5.5 (the foreign path exists and has a test, `scripts/test_pool_claim_foreign.sh`, which I did not read or run).
- Whether the edge-platform product's build runs inside the jail at all (no network there; a Node install is a `prep` step outside it): unexamined.
