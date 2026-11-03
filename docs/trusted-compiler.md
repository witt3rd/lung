# The trusted compiler (what is assumed of Lean's translation to C)

The proofs are about the Lean specification. What runs is C that the Lean compiler emits from it. Nothing proves the two agree.

## What is trusted today
- **The compiler**: Lean 4.35.0's pipeline (elaborated term -> LCNF -> IR with inferred borrowing and reset/reuse -> C), the C compiler, and the Lean runtime (`lean.h`,
  refcounting, allocator). A bug in any of them changes behaviour the proofs do not see. `leanchecker` and nanoda check *proofs* (the kernel's judgement), not code generation.
- **`Lean.trustCompiler`**: the `tier2.sh` nanoda config lists it among `permitted_axioms` (with `unpermitted_axiom_hard_error: false`). That axiom is what `native_decide`
  / `Lean.ofReduceBool` rest on: a proof that "the compiled code evaluates to true". Lung's own constants are held to the three standard axioms by `scripts/AxiomGate.lean`, and
  nothing in `spec/` or `impl/` uses `native_decide` (grep), so Lung does not rely on it; the permission is there for dependencies and is wider than needed.
  Tightening it (drop it from `permitted_axioms`, set `unpermitted_axiom_hard_error` true, see whether the export still checks) is a one-line follow-up, not done here.
- **FBIP / in place**: "the machine updates its state in place" is a property of the *emitted* code and of *run-time sharing*; neither is in the spec.

## What the gates check about the emitted C (tested, not proved)
- `scripts/cgate.py`: over the C reachable from the machine's entry points, allocation sites, indirect calls and refcounts may not rise; there is no `lean_panic`.
- `scripts/fbip.py` (Tier 1): for 33 named state updates (host step, agent, fleet), how many allocation sites are the *fallback of a reset/reuse pair*
  (`v_reuseFailAlloc_N`: the old cell is reused when its owner is unshared, allocated only otherwise) and how many are *fresh* (no cell to take: allocated on every path),
  and how many reset tokens a path drops unused. Per function, `fresh` may only fall and `reuse` may only rise; a named function missing from the C fails;
  self-tests make the gate fail on a new fresh allocation, a lost reuse site, an unlisted function and a stale baseline.
  Today: 131 reuse sites and 238 fresh sites in the named updates (`Chief.verb` 21/85, `Steward.verb` 17/62, `agentStep` 21/22, `turnStep` 6/24; `Agent.issue`, `Chief.memberDone`,
  `Steward.memberDone` allocate fresh only). Run `python3 scripts/fbip.py --top` for every function.
- What it cannot say: that a reuse check *passes at run time* (that needs the caller to hold the only reference; a borrowed or shared state parameter makes it fall back to
  allocation), or that the update's result equals the spec's. A wrapper such as `Chief.memberDone` that delegates to a `_lam_` shows `fresh` of its own body only.

## Options to stop trusting the compiler (none implemented)
1. **Translation validation of the step functions**: per build, check that the emitted C (or IR) of `hostStep`, `agentStep`, the fleet verbs implements their specs, by a
   verified-C route (RefinedC/VST on the C) or by symbolic execution of the IR against the Lean definition. Strongest, costly; start with the smallest function.
2. **Differential testing against the spec**: run the compiled step and the kernel-evaluated spec (`#eval`/`decide` on the interpreter side) on generated states and compare.
   Cheap; tests, not proof.
3. **Count sharing at run time**: a debug build that counts reuse checks that fail on the hot path, to show updates really are in place under the real call pattern.
4. **Shrink the permission**: drop `Lean.trustCompiler` from nanoda's list (above) so no proof can depend on the compiler.
