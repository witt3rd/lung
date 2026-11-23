# Study: updating lung's documents and data for the `vbm` family repository move

Date: 2026-11-23.

The seventeen `vbm-*` libraries moved out of separate repositories into `lib/<name>/` directories of the family repository (`vbm`, `witt3rd/vbm`), with signed tags `<name>/vX.Y.Z`. The old per-library repositories are archived (read-only: any push to them is refused). Lung's `.land/pins.lock` was already re-pointed in `99b3d3e` to seven-field lines referencing `https://github.com/witt3rd/vbm` with `--path lib/<name>` (`vendor/` unchanged).

## What was found

1. **`docs/trust-ledger.md`:** Nine pinned-library entries (T26 `vbm-json`, T31 `vbm-llm`, T33 `vbm-journal`, T34 `vbm-context`, T35 `vbm-simd`, T40 `vbm-work`, T41 `vbm-orchestrator`, T44 `vbm-dispatcher`, T50 `vbm-memory`) named old per-library repositories (`witt3rd/vbm-*` or `https://github.com/witt3rd/vbm-*`).
2. **`docs/charters/*.json` and charter schema:** Thirteen `docs/charters/vbm-*.json` files (`vbm-context`, `vbm-decision`, `vbm-dispatcher`, `vbm-forecast`, `vbm-journal`, `vbm-json`, `vbm-land`, `vbm-llm`, `vbm-orchestrator`, `vbm-rng`, `vbm-scoreboard`, `vbm-simd`, `vbm-work`) still had `"repoUrl": "git@github.com:witt3rd/vbm-<name>.git"`. In `spec/LungSpec/Charter.lean`, `Charter` requires non-empty `project` and `repoUrl` strings and has no `path`/`subpath` field (and `impl/Lung/CharterCheck.lean` checks every `docs/charters/*.json` for valid decoding and unique `project` names). `vbm-memory` is in `.land/pins.lock` and `scripts/pin-roots.txt` but has no file in `docs/charters/`.
3. **`docs/scorecard.md`:** No per-library repository URL or `vX.Y.Z` tag form appears (`vendor/vbm-*/vectors/*.jsonl` is unchanged because `vendor/` is unchanged). Line 48 records `0 (8 pins; 2026-11-18)` from that measurement date; `.land/pins.lock` now has 9 pins.
4. **Pool and worker documentation (`docs/pool-hosts.md`, `docs/fleet-operations.md`, `pool/README.md`, `docs/worker-brief.md`):** None explained how to submit a library item after the move (`REPO` = `vbm`, `files:` = `lib/<name>/...`, area = the library's) or that items targeting archived repositories fail at push.
5. **Decisions (`docs/decisions/`):** Ten decisions (`0015`, `0023`, `0035`, `0036`, `0037`, `0038`, `0042`, `0058`, `0060`, `0063`) assumed or named per-library repositories or old release tag/lock forms.
6. **Scripts and pool (`scripts/`, `pool/`):** `scripts/pin-roots.txt` maps lock names to Lean module roots (kept as required). `scripts/scoreboard/*.txt`, `scripts/trust-keys-lung.sh`, `scripts/ClosureGate.lean`, `scripts/build-all.sh`, `scripts/tier1.sh`, `scripts/lean-affects.sh` reference `vbm-*` package names or `vbm-land` generically, with no old library clone URLs or `vbm-NAME vX.Y.Z` tag assumptions.

## What was changed

1. **`docs/trust-ledger.md`:** Updated T26, T31, T33, T34, T35, T40, T41, T44, and T50 to refer to `lib/<name>/` inside `witt3rd/vbm` (and `<name>/vX.Y.Z` tags where tags are mentioned), keeping `vendor/vbm-<name>/` paths unchanged.
2. **`docs/charters/vbm-*.json` (13 files):** Updated `"repoUrl"` in all 13 `vbm-*` library charters to `"git@github.com:witt3rd/vbm.git"`.
3. **`docs/pool-hosts.md`, `docs/fleet-operations.md`, `pool/README.md`, `docs/worker-brief.md`:** Added instructions that library items are submitted against `REPO` `vbm` with `files:` scoped to `lib/<name>/...` and the area set to the library's, and that items targeting archived repositories fail at push.
4. **`docs/decisions/` (`0015`, `0023`, `0035`, `0036`, `0037`, `0038`, `0042`, `0058`, `0060`, `0063`):** Added a short dated note (`2026-11-23`) at the end of each affected decision without altering its original text or meaning.

## What needs the owner

1. **Charter representation for monorepo libraries (`spec/LungSpec/Charter.lean` and `docs/decisions/0053-*`):** Today `Charter` has `project` and `repoUrl` only, with no directory/subpath field. Decide whether to:
   - extend `LungSpec.Charter` with an optional `path` (e.g. `"path": "lib/<name>"`) so stewards and dispatchers know which subdirectory of `vbm` a library charter owns, or
   - consolidate per-library charters into `docs/charters/vbm.json` (and retire the separate `vbm-*.json` files).
2. **`vbm-memory` charter:** `vbm-memory` is pinned in `.land/pins.lock` but has no `docs/charters/vbm-memory.json`; decide whether to add one or fold it into `vbm.json`.
3. **Host profiles (`~/.lung/host.json`):** Any host profile `repo_urls` entries pointing at archived `witt3rd/vbm-*` repositories should be removed or pointed at `witt3rd/vbm` (host profiles live outside the repository).
4. **Pinning command convention:** Future pin bumps use `land-pin vendor NAME <family URL> NAME/vX.Y.Z --path lib/NAME`.
