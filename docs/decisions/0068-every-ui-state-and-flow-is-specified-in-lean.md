# 0068: every state and flow of the console is specified in Lean, and the UI is generated from the specification

Status: accepted (2026-11-19; the owner: "the UI itself MUST also flow from the lean specs: we must model all the different states and flows our UI can be in or have for the user"). Builds on 0065 (the console), 0067 (disjoint by design), the three kinds of decision (code decides, a model judges) and the logic-lives-in-the-spec principle.

## The principle
What state the interface is in, what an event does to it, what is enabled, shown or sent: that is DECISION code, so it is specified and proved in Lean. Svelte renders; a component decides nothing. A new state or event added to the specification is a compile error in the app until it is rendered.

## The model
A MACHINE (`ConsoleSpec.Machine`) is: a closed type of states, a closed type of events, a closed type of effects, a typed context of small data (decidable equality, a JSON form), `initial`, a TOTAL `step : State → Ctx → Event → State × Ctx × List Effect`, and `view : State → Ctx → ViewModel` (typed flags, keys and enabled actions, never strings: the copy lives in message files). Proved per machine: determinism and totality (by construction), every state reachable from `initial`, no dead end (every non-terminal state has an event that leaves it), the machine's invariants, and its SAFETY properties. Time is an input (`Tick now`), randomness never appears; thresholds (stale after, retry backoff, debounce) are context DATA set by the deployment, never numbers of ours.

## The catalogue (the states and flows a user can be in; each a module, none edits another)
- **App.** Session (anonymous, authenticating, authenticated with a role, expired, refused); Route (portfolio, project, item, digest, galleries, not found, and the data-dependent `missing` for a project or item that does not exist); Sync (idle, loading, live, stale, reconnecting, offline, auth refused, decode refused with the typed refusals; a delta applies only in sequence, a gap forces a resync); Palette and shortcuts; Toasts from alerts; Theme.
- **Data views.** The state of every section (not loaded, empty, populated, filtered to empty, error); the queue board (groups open or closed, filter text, selection, keyboard focus); an item's timeline.
- **Elements.** Conversation (following, detached with a jump-to-latest), disclosure (reasoning streaming or finished, open or closed; tool call pending, running, completed, error; task and plan status), terminal (following, cleared), checkpoint, confirmation.
- **Flows (the console only SENDS ITEMS, 0055).** Action: requested, confirmed or rejected, sending, acknowledged, failed or timed out, with the typed request shown; steer an item; pause a project; change a budget (numbers validated by the specification); approve. Safety theorems: an action is sent only after a confirmation that was approved and only by a session whose role permits it; a read-only session can never reach `sending`; Escape always leaves a transient overlay; an offline console never shows data as current.

## Generation, conformance, coverage
- A Lean executable emits, PER MACHINE, a TypeScript file (the unions of states, events and effects, the `view` and `step` tables for the finite machines, the guard and action vocabulary for those with context) and a vectors file (seeded traces and, for a finite machine, every (state, event) pair, each with the expected next state, context, effects and view). One generated file per machine: no index. Freshness is a gate check (regenerate and compare).
- A single small generic TypeScript interpreter runs a machine as a Svelte rune; a differential test replays every vector. The interpreter and the vocabulary are the boundary: they decide nothing a table does not say.
- A component binds `view(state)` and matches the state with an exhaustive `match` over the generated union; its own `$state` for behaviour is debt.
- COVERAGE, decidable and ratcheted: every state of every machine has a gallery fixture and a jsdom test of its view flags and ARIA; the STATE EXPLORER route is generated from the machines (found by glob): it renders every state and draws the transition graph from the table, documentation by construction. Scorecard metrics: machines, states, states without a fixture (lower), components with logic of their own (lower).

## Placement and partition
The general machines are lung-general and live in their own library `spec/ConsoleSpec` (no Loamis import), marked `incubating: candidate lung-console`; Loamis-specific views live in `LoamisSpec.Ui`. The console and lung meet at the JSON wire of `FleetView`: each side specifies its end and both pass the same fixtures (a boundary contract with a conformance suite), not an import. One Lean module and one generated TS file per machine; the app finds machines by glob; a machine declares what it emits and subscribes to, so no central wiring table is edited.

## Order of work
The framework with one exemplar; the generator, the interpreter and the differential harness; the machines in parallel; then each existing component and the shell re-based on its machine (the ad-hoc state in landed components is debt, counted). 

## What this does not claim
That the pixels are right (human review), that the DOM wiring is right beyond the jsdom tests and vectors, or that the interpreter equals the Lean semantics beyond the vectors (exhaustive for finite machines, seeded for the rest).
