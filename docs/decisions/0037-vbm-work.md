# 0037: `vbm-work`: what it holds, what it does not, and the order

Status: proposed 2026-11-12; refines the candidate list of 0035 after reading the specifications themselves.
Builds on: 0035 (the family; the dispatcher and the orchestrator), 0020 (typed outcomes), 0031 (reviewers).

## What `vbm-work` is

The vocabulary both machines speak and nothing else: **a task goes in, a typed outcome comes out**, and the words of the review that
sits between. Pure Lean, no I/O, no JSON library, no dependency beyond Lean's core. It is created with its first consumers (the
orchestrator and the dispatcher, 0035), whose specifications are the next steps; it is not created empty (the guideline).

## What goes in (read in `spec/LungSpec/`, not guessed)

1. **The outcome** (`Outcome.lean`, the layers that are vocabulary): the alphabet (`Tag`: four, `Kind`: fourteen, each with one word, `Kind.ofName`,
   `Kind.byModel`, closed: `Tag.mem_all`, `Kind.mem_all`, `Kind.ofName_name`), `Evidence` (a cited call and a quoted span; renamed `Citation`
   because the pool has another thing called evidence), `Outcome` (done, doneWithAssumptions, blocked, needsClarification), its tag and well-formedness
   (`Outcome.ok`: the text that must say something does).
2. **The task** (`Pool.Item`, `Pool.Class`, keys, labels): what is asked, its class, priority, serialisation keys, dependencies and needs. The
   queue's own facts (enqueue tick, retries) are the dispatcher's entry around it, not the task.
3. **The review words** (`ReviewWire`: `Severity`, `Finding`, `Verdict`): the typed findings a reviewer returns; only `fix` blocks.
4. **The kinds of block, one list.** Today two exist (`Outcome.Kind`, fourteen, and `Pool.BlockKind`, ten, plus the ten of `WorkerOutcome`); the
   wire words of `Outcome.Kind` are the journal's and do not change. The harness-side kinds the pool adds (a class exceeded, a conflict, a lost
   lease, a failed dependency, a gate that failed) become kinds of the one list, by expand-and-contract.

## What stays out, and where it goes

- **JSON**: the `finish` call's arguments and the journal's record (`Outcome.toJson`, `decode`, `parse`) are a **binding** (lung's codec port), over
  the vocabulary's own neutral shape (the words and the lists, no JSON type). The vocabulary proves the words are closed and round-trip as words.
- **The agent core**: how a run's end becomes its outcome from the stored assistant message (`report`), `--recover`, the harness-authored
  outcomes, the plain-text-end reminder (`Outcome.lean` from the report on), `OutcomeEnd`, `RunEnd`: machine rules of the agent, they stay in lung and import the vocabulary.
- **The dispatcher** (`vbm-dispatcher`): `Lease` (owner, expiry, fencing generation; proved, today an unwired standing design), the queue entry and its
  state, `Quals`, `Local`, `ready`, placement, heartbeat, host life.
- **`WorkerOutcome` is deleted, not extracted.** It specifies the old bash: the report word and the exit code read by precedence into a result.
  A typed outcome makes that reading unnecessary (0020); it goes when the pool reads the outcome directly. This corrects the candidate list in 0035.

## Order (each step lands its specification first, behind the existing behaviour)

1. **`vbm-work` v0.1.0**: the outcome vocabulary and the task, with proofs and the family's gates (axiom gate, proof replay, ledger, trust ledger), scaffolded
   by the `new-vbm-library` skill. Lung is its first consumer: `LungSpec.Outcome` imports it for the alphabet and the outcome, keeping its
   names (expand-and-contract), and its 84 theorems about the vocabulary move with it.
2. **The review words** join (`Severity`, `Finding`, `Verdict`).
3. **One list of kinds**: `Pool.BlockKind` and `WorkerOutcome`'s kinds are mapped into it; `WorkerOutcome` retires.
4. Then `vbm-orchestrator` (the cycle, specified first) and `vbm-dispatcher` (0035, M3 to M5).

## Why this order

The orchestrator's input and output are exactly the task and the outcome, so the vocabulary must exist, with its proofs, before the cycle that
moves between them can be specified. Nothing here changes a wire word, a journal record or a behaviour: the first step moves definitions and
their proofs under a new name, and lung's own 84 theorems keep passing against them.

## What this does not decide

The repository's license and visibility follow the other family libraries (public, MIT-style as vbm-memory). The exact fields of the neutral
shape are settled when the module is written, and its first test is that lung's journal records still decode.
