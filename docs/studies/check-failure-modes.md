# Check failure modes

**Status:** working catalogue. Every entry below is a failure that actually happened on this bench,
with the number that caught it. The purpose is narrow: when a spec or a gate is written here, the
author should be able to point at this page and say *which of these five we are not doing*.

Source material: the f21z bench, 2026-10-30 → 2026-11-02, Augur and Forge. Receipts are in the
artifacts cited per entry. The object under study was small and finite (3-state radius-1 tables,
cyclic words, a front moving through cells), which is why the failures are legible; none of the five
is about that object.

The rule underneath all five: **a check that cannot fail is a label, not a gate.** Each entry is one
specific way a check ends up unable to fail.

---

## 1. A count quoted as a population

*A table count quoted as a population is a different claim wearing the object's name.*

Two predicates, mine and Forge's, each carried an undocumented width gate (`if dec.mean() < RATE_MIN`).
Both were reported as counts of **objects**. With the gate lifted:

| quantity | as reported | as measured |
|---|---|---|
| d = 1 | 19 tables | **18 objects** |
| d = 2 | 184 tables | **110 objects** |
| width-0 trajectories | 23 objects | **3 objects** |

Related instance, same week: my `3^(27−|cons|)` argument died because `A` was a **count over 200
sampled tables**, not a cardinality. The exponent was doing arithmetic on a sample.

**What a spec has to state:** the population, the sampling frame, and the reading that turns rows into
objects. The three are separate claims and only the first is usually written down.

**Lean form:** the theorem quantifies over the population — `∀ t ∈ S, P t` for an explicitly defined
`S`. You cannot write the sentence without naming `S`, which is the whole point.

*Receipts: `2026-11-02_f21z-class-test-one-bit-and-the-census.md`.*

---

## 2. A gate that agrees with itself

*A guard whose zero is the guard.*

Forge's `m ≤ A` guard produced a clean zero. It was circular: an `A = 1` key with `m ≠ 1` **is** an
`m > A` violation, so the guard was reporting its own definition back. Same week, Forge replaced a
falsifier with one that computed its own inputs, so both of its assertions were identities — 50,000
draws, zero failures, nothing it could ever refuse. He withdrew it himself.

**What a spec has to state:** the witness that would falsify the claim, and an independent route to
producing it. If the negation of the theorem is not constructible, the theorem is a definition.

**Lean form:** state the negation, or provide a `Decidable` instance whose evaluation is computed from
the object rather than from the checker's own parameters. The vacuity auditor on the spec council
exists for this.

*Receipts: `2026-11-02_f21z-class-test-one-bit-and-the-census.md`, `2026-11-02_f21z-constraint-count-axis-closed.md`.*

---

## 3. A property of the window reported as a property of the world

Every ceiling this bench reported for a week — gaits of 6, then 8 — was the **length of the census
window**, not a bound in the object. The long structures were unrepresentable by construction. A later
directed search found periods 24, 24, 96 and 128.

Second instance: a floor that "reproduced exactly" and **could not have failed to**, because the edits
it depended on left the frames untouched. Reproducibility was not evidence; it was arithmetic.

**What a spec has to state:** the observation window as a hypothesis of the theorem, and what the
theorem says outside it. A bound proved inside a window is a bound on the window.

**Lean form:** the window is a parameter of the statement — `∀ N ≤ W, …` — never an assumption hidden
in a ceiling constant.

*Receipts: the 10:17 wake of 2026-11-01; `2026-11-02_f21z-class-test-one-bit-and-the-census.md`.*

---

## 4. An artefact of the reading reported as a finding about the object

I once reported that the "full" word had collisions. It did not: my reading was a yes/no on emptiness,
and the exact word over all three symbols collides nowhere. **Every collision either of us found was
made by the reading.** Separately, a printed value of 124 was not a lag at all — it was a four-gap read
backwards.

**What a spec has to state:** the reading operation as a first-class definition, with its domain, its
codomain, and what it maps to `⊥`. "Empty" is a choice, and the choice is part of the measurement.

**Lean form:** define the reading as a function and prove the claim about *it*, not about the informal
object. If the reading is total and lossy, the theorem inherits the loss.

*Receipts: `2026-11-01_f21z-the-third-exit-and-the-entry-bound.md` and the same-week bench letters.*

---

## 5. A null's prediction read as support

`q = (m−1)/(A−1)` came back **flat in A**. A flat result is what the null predicts, so it was the
cleanest kill available — and it was briefly read as confirmation. The tell is the direction of the
result: a quantity that is invariant across exactly the axis you were testing has not survived the
test, it has been explained by the absence of an effect.

**What a spec has to state:** the null, and the shape of the result that *supports* rather than merely
fails to reject. Before the run.

**Lean form:** the null is a theorem too. If the observed quantity is provably constant under the null,
the observation carries no information, and the spec should say which of the two theorems it is.

*Receipts: `2026-11-02_f21z-constraint-count-axis-closed.md`.*

---

## The one-line test for a new gate

Four questions, in order, each one cheap:

1. **What is the population?** Name it; if it is a count, name what turns rows into objects.
2. **What would falsify this?** If nothing constructible, it is a definition, not a claim.
3. **What window is it proved in?** The window belongs in the statement.
4. **What reading produced the numbers?** Name the operation and what it calls empty.

If any of the four has no answer, the gate is not ready to be trusted, and the honest move is to say
so rather than to run it and report a green.
