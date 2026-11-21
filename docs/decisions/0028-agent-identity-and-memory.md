# 0028 — One agent; identity is a name for a memory; durable means memory and journal, never a process

Status: decided 2026-11-10 (captain). Refines `0006-one-core.md` and `0007-system-proof-architecture.md` §11. **The mesh spec (`spec/LungSpec/Mesh.lean`) still encodes the older model** (`Lifetime` ephemeral/durable on an instance, named instances made deliberately, `learnsToClass`); it is changed in a later slice (expand and contract), not by this record.

## The model

1. **Every agent is an ephemeral instance** of a profile: a process that starts for work, ends, and can run on **any host** of the fleet. Work comes from an inbox or queue and a host *takes* it (pull, work-stealing); a preference for a host is a nuance, never the base condition.
2. **A worker has no identity**: it is a nameless instance of its class. It spawns, works, dies; its only identity is "a worker". A profile may specialise it (the coder kit today; coder-capable, or truly specialised, tomorrow).
3. **An identity is a name for a memory** (and an inbox address): Cookie, Forge, Augur (relational beings), a project's steward, a portfolio's chief. Identity-bearing agents are the same agent as a worker in structure and operation. The one difference is that an identity is attached to an identity-scoped memory.
4. **Many instances of one identity may run at once.** There is no exclusivity, no lease and no fencing on an identity; instances are interchangeable and kept whole by their memory. "There is one Cookie" is a statement about persona and memory, not about processes.
5. **Orientation is disposition.** What an agent is oriented around (a work item, a person, a project, a portfolio) shows in its `AGENTS.md` / system prompt, its central purpose. It has no structural effect: no code path, no kind.
6. **"Durable" has three meanings and all three are memory and record, never a process:** the *identity* (a stable name across instances), the *knowledge* (what the population and the identity learned), and the *record* (journals, the audit trail, recovery).

## Memory

- **Scopes.** *Class* (general knowledge of being, say, a worker), *domain* (a project, a tool, a system, a person), *identity* (only for identity-bearing agents). An instance reads from, and writes to, the scopes it is attached to: a worker reads class + the domain of its item; a being reads identity + class + domain.
- **Substrate.** The memory system is **Prospecta** (Postgres + pgvector; verbatim notes cut into chunks; hybrid recall with a cross-encoder; every hit cited with its source), plus GitHub for markdown artifacts (a repository's `AGENTS.md` and skills are project knowledge already). For lung it is a **port** (invariant 3): the contract is in the spec, Prospecta is an implementation with a conformance suite. A scope is a bank (`forge-v2` and `augur-v2` already exist).
- **Writes are append-only and need no merge.** Concurrent instances may write at once: each note is a verbatim record that cites its source (the item, the journal). Reconciliation is a **derived** layer: a later process reads many experience notes and writes a consolidated note that cites them. Where judgment is needed it is a model's (cheap and fast), never a heuristic.
- **Reads are pointers.** A recall for the task is handed to the instance as cited, bounded excerpts with the whole one `recall` away (decision 0002), not injected whole.

## What the spec will state (a later slice, unwired first)

A `Scope` type and which scopes an instance is attached to; `retain` is monotone (a retained note is never lost by any interleaving of writers); every hit of a recall cites a note that was retained; a consolidated note cites at least one source note; the identity does not change which code runs (a role stays data); every effect is traceable to its instance, identity and journal.

## Open

- Recall across several banks in one ranked, cited result (class + project + tool; class + identity). Decided in `0073-lung-memory-via-prospecta.md`: one lookup per attached bank, merged by score.
- Consolidation and **supersession**: that a note corrects or replaces another, or that a lesson stopped holding. Not in Prospecta yet.
- Learning from outcomes: linking a lesson to the later runs that used it and how they ended.
- What a worker may write itself against what it may only propose.
- Migration: Cookie, Forge and Augur live in Animus and Hermes with their own memory today; they run in parallel until trusted, then move.
