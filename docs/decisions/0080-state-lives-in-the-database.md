# 0080: All state lives in the shared database, never in a file

Status: accepted (2026-11-22).

Amends `0016` (spool and `queue.off` files on the host), `0029` (identity registry beside `~/.lung/mesh.json`), `0033` (`host.json` and host-local evidence/status files), `0036` (`host.json` per host), `0042` (host profile configuration files), `0053` (repo-resident backlog, charters, scoreboard floors, and limits files), `0054` (host-local journals and repo-resident scoreboard snapshots), `0055` (journals in object storage; output belongs in ClickHouse), `0058` (scoreboard baseline and history files in the repository), `0060` (charters in `docs/charters/*.json`), `0064` (scoreboard floor files in the repository), `0071` (`usd_cap` in `host.json` and local call-breaker logs), `0072` (provider profiles in `docs/charters/<project>.json` and host profile files), and `0073` (memory configuration in host-profile files).

## The decision

1. **All state lives in the shared Postgres database.** Whether running locally on a LAN or against a managed instance, the schema, migrations, and code are identical; only the connection differs.
2. **Nothing about the factory is state in a file.** None of the following may live in a file (in the repository or on a host): a backlog, a charter, a decision, a hierarchy, a plan, an initiative, a host profile, an identity, a limit, an allowance, a cursor, a lease, an answer, an outcome, or a run record.
3. **What the repository holds.** The repository holds code, specs, proofs, and authored prose. A document a person reads (a register, a report, a decision page) is a generated view of database rows, not a hand-edited source of truth.
4. **ClickHouse is for output only.** Telemetry, OpenTelemetry-shaped events, journals, logs, and metrics are written to ClickHouse as output; they are never authoritative state.
5. **A host holds only the database pointer.** Each host keeps only the endpoint and credential (supplied by the secret manager) needed to reach the shared Postgres database.
6. **Fail closed when unreachable.** If the shared database is unreachable, the system waits and fails closed; it never falls back to a local file, cache, or spool.

## The boundary

1. **Code-related state lives in the repository (only for a project with a repository).** For a software project hosted on a git forge, what exists to build, verify, and land the code is part of the code: the lander's configuration (`.land/`: areas, settings, pins and lock, skills lock, protected set), vendored libraries, specs, proofs, gate scripts, generated baselines, and repo-local conventions. It is versioned with the code, read from `main`, tamper-resistant, and cloned per host (the worktree tool's copy-on-write strategy keeps working trees cheap). State about running the factory (plans, initiatives, backlog, asks and answers, charters, hierarchy, identities, host facts, provider and model policy, limits, allowances, cursors, leases, outcomes, run records) lives in the database.
2. **Decisions are audit-trail records; design documents live with the code.** A decision (who decided what, when, on what grounds, what it supersedes and binds) is part of the project's audit trail and is stored as a record in the database for every project (not all projects are software). A design document (specification prose, theory, design studies) is authored markdown kept with the code in a software project (or by pointer elsewhere) and indexed by memory for automatic recall by agents and interactive chats. A decision may point to design documents and neither copies the other; existing decision markdown is imported as database records and stays in place as the design document it points to.
3. **No feature flags (decision 0081).** There are no feature flags in the schema: the database holds configuration values, never a switch between two implementations.

## The transition (honest)

Today most state is still in files. The inventory at `docs/studies/steward-state/inventory.md` lists where each piece of state currently lives, and the migration plan is `docs/studies/state-db/` (queued).

- This decision states the rule and the end state.
- **Delete with the import:** each state file is deleted in the very same slice that imports its state into the database (nothing is added without deleting something).
- **No gate is added now.**
- **Exit criterion:** a rule that must be obeyed needs a gate; the transition closes when the last slice of `docs/studies/state-db/` lands and a forbidden-state-in-a-file check is written (with the completion date left to the plan).
