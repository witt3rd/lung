# 0026 — Principles: proofs over tests, intent in the spec, no heuristics; and the Judge

**Status: decided (the captain, 2026-11-08).** Four principles, stated as rules, and the design that follows from them: a
**Judge** port — a fast, cheap model answers a typed question, and **code makes the decision**. Documentation only: this file
records the rules and the design; no code changes here. See also 0006 (verification at the core), 0007 §11 (ports), 0022 (what
was stripped), 0024 (typed outcomes).

## Context
The repo has grown a class of code that is neither a proof nor a boundary: heuristics that guess at intent. `BriefLint` decides
from word lists whether a brief can succeed; `ErrSig` normalises error text; a "done-when" sentence is written into every brief
and nothing enforces it; `pool/claim` matches the agent report line by string prefix; redaction guesses secrets by shape (length,
`sk-`, `ghp_`, `AKIA`, ...). Each of these decides, and each is brittle: it is right on the inputs its author had in mind. 0007 §11
already says a boundary never decides. A heuristic is worse than a boundary: it is a boundary that decided.

A model that returns calibrated probabilities changes what is available. Measured 2026-11-08: the model is **typesafe/jev-1.14**,
a System One decisions model, reached through our existing OpenRouter key at `POST https://openrouter.ai/api/alpha/decisions`
(an alpha endpoint; the chat completions endpoint refuses it; `typesafe/jev-router` is a different thing — a chat router — and is
not used). A request is a **state** plus named **typed questions** (`noul`, `choice`, `score`, `box`), and each answer carries
calibrated probabilities; a `noul` returns the probability that a statement is true. Cost measured at about **$0.00002 to
$0.00006 per question**.

The probe that motivated this: asked *"is every section of this document filled in?"* about the document of six placeholder
lines that landed on main, the model answered **0.01**; asked the same about a real survey file, **0.89**. The finding is the
second half of it: **nothing in the repo caught that document** — no gate, no test, no proof, no lint.

## Principles
1. **Tests cover only what is not proven.** We strive to create more proofs, not more tests. A test names the thing it covers
   that no theorem does, and it is deleted when a proof replaces it.
2. **Intent gaps are product-design gaps.** When running the system shows we failed to specify something, the fix is to encode
   the intent in the Lean spec. A test is never where intent lives.
3. **Heuristics are brittle and a smell.** No word lists, no regex classifiers, no string-prefix matching on free text. If you
   need something deterministic, make it code (spec, proved). If you need something judgmental, make it AI: a fast, cheap model
   answering a typed question.
4. **A boundary never decides** (existing rule, 0007 §11). A model is a boundary: it supplies judgments, never a decision.

## Decision
**The model makes the judgments and code makes the decision.** Every use of the Judge is a **truth table in `spec/`**: a total
function over the typed answers, with a row for every combination of them — including the band between the thresholds — and a row
for the call failing. Thresholds start at **0.7 and 0.3, held as permille naturals (700 / 300), never floats**. A failed call is
an **ERROR and never an answer**, and it maps to the existing `finishUnjudged`-style outcome, never to accept. Ask **one concrete
judgment per question**, and keep all question wording in **one module, `spec/LungSpec/Questions.lean`**.

**Port** (0007 §11): a `Judge` port — a contract in `spec/`, at least one implementation over `substrate/http.c` to the OpenRouter
endpoint, and a conformance suite against a **mock decisions server** (no paid call from any test or gate). Theorems are generic
over every compliant `Judge`, so they hold for every judgment the model could return. The alpha endpoint is isolated behind the
port: when it changes, one implementation changes.

**Where a Judge may sit:** runtime layers only — pool admission, the stuck signal, the worker finish check. **Never in Tier 1**:
Tier 1 must be deterministic and main green at every commit.

**What it replaces** (each a heuristic, each a spec change plus a wiring change, spec first):

| Today | Replaced by |
|---|---|
| `BriefLint` word lists | a truth table over a `noul` per admission question |
| `ErrSig` normalising error text | a typed class carried in the tool result, never read back out of the text |
| the "done-when" sentence nothing enforces | a finish-check clause: does the diff satisfy it? |
| string-prefix matching of the agent report line in `pool/claim` | typed outcomes read from the journal (0024; the vocabulary is 0020) |
| the by-shape secret guess in redaction | exact-value redaction stays code; shape guessing goes |

## Consequences
- Judging costs money and can fail; both are in the truth table, so a failing judge fails closed.
- Tier 1 stays deterministic and fast: no model call can be a gate. The judge's own correctness is a mock-server conformance
  suite plus theorems over the table, not a live call.
- Probabilities are inputs, not truth: the thresholds and the band are the captain's to move, and moving one is a spec change.
- A judgment that turns out to be mechanical moves into code as a proved function, and its question is deleted.
- The measured probe is a fact about the model's calibration, not a licence to trust it: the table decides what a score means.

## Slices
Each small, spec first, unwired, then wired behind a flag defaulting **off**.
1. `spec/LungSpec/Judge.lean`: the types, thresholds as permille, the truth-table combinator, and its totality and fail-closed
   theorems.
2. The mock decisions server and the conformance suite.
3. The OpenRouter implementation behind the port, flag off.
4. The first consumer: a worker finish-check clause — does the diff satisfy the done-when sentence?
5. Migrate the other heuristics one by one.
