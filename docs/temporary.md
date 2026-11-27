# Temporary patches (decision 0035)

Each entry: what it is, why it exists, what replaces it, and the step that deletes it. An entry with no
replacement is a defect. Reviewers read this list.

| patch | why | replaced by | deleted when |
|---|---|---|---|
| `scripts/task` as a logic-bearing script | it predates the rule | the dispatcher and the orchestrator | M4 and M5 |
| building the vendored libraries first and alone (`scripts/build-all.sh`) | vbm-json's link objects name vbm-simd's modules a second way, and one `lake build` of many targets intermittently corrupts a module's output | vbm-json builds without that second path (vbm-json issue 1) | the issue is closed and a clean build of every target in one `lake build` passes repeatedly |

Resolved 2026-11-12: the per-host `prep` commands (a workaround for the nested dependency layout) are deleted from every host's `host.json`; the libraries are vendored (decision 0036), a fresh worktree copies the vendored build products and its first build is incremental. The `prep` hook in `pool/claim` went with `pool/claim` itself (deleted, slice 5).
| `Lung.OrchestrateTaskAgent`: the agent step runs `scripts/task` with the claim's command and environment as data | the agent's launch policy (jail paths, verify command, launcher, environment) was shell in `pool/claim` (deleted) and is still shell in `scripts/task`; specifying it is its own work and the orchestrator should be in production first (decision 0041, group 1) | the jail policy as a specification and `Lung.OrchestrateAgent` launching the agent itself | the jail policy is specified and `scripts/task` is deleted |
| `Lung.OrchestrateMain` adopts the worktree the claim made, and leaves its teardown to the claim | the claim holds the lease and the worktree today | the dispatcher's use of `Lung.OrchestrateWorkspace` (group 3) | the dispatcher makes and removes the worktree |
| the OpenRouter skills under `.agents/skills/openrouter-*` (a copy of `OpenRouterTeam/skills` at a110aad; the owner publishes no licence) | they are the vendor's own instructions for the service we pay to use, wanted now; committing a copy to a private repository is use as published, to a public one is redistribution | an install from the source at start-up that commits no copy, or a licensed copy, or deletion (provenance: `.agents/skills/THIRD-PARTY/openrouter-skills/SOURCE.md`) | before lung is published (the flip checklist), or when the owner licenses the repository |
| `toCompatJson`/`ofCompatJson` in `spec/LungSpec/ProviderConfig.lean` | S4a switched `LungSpec.ProviderProfile` to `LeanJson.Compat` while `ProviderConfig` is still on `Lean.Data.Json` | `ProviderConfig` on `LeanJson.Compat` | S4b (`docs/studies/binary-diet/replan.md`) |
