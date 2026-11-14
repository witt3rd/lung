# Writing a brief that finishes in minutes

A lung worker item runs in a jail with no network under a **900 s wall**. One model call costs about
**8 s** and **98 percent of the wall goes to inference**, so an item has room for roughly **100 calls**.
Successful items took **7 to 75 calls, mostly under 25**. The 900 s wall is the clock to watch.

## What the failures had in common (measured on this fleet)
- **A test that needs the network.** The brief told the agent to run a test the jail cannot reach:
  276 calls, no edit.
- **A broad research brief.** 389 calls, and a file of placeholders that still landed.
- **Proofs about library internals** (`Json.mkObj` key lemmas): 109 calls and a wall kill; the same
  goal stated on plain field lists took 27 calls.
- **Four functions and four theorems in one item.** 250 lines changed and a wall kill.

Each was too large, or unverifiable from inside the jail. Size is the discipline; the checklist is its form.

## The rules
1. **One outcome per item.** One file, one theorem set, one behaviour. If you write "and", it is two items.
2. **Under 100 lines changed** — code, proofs and prose together. A bigger change is a plan, not an item.
3. **Name the file**, and write **Touch no other file**. An unnamed scope wanders, and a wander costs calls.
4. **Say what NOT to run**: no `scripts/tier1.sh`, no `scripts/test_*.sh`, nothing that runs `mise install`,
   nothing that needs the network. The jail cannot run them, and a call spent trying is a call lost.
   The **lander runs the gates outside the jail**, on what you land; the worker cannot run them.
5. **Verify only with one named, cheap command** whose output the agent can read (for example
   `lake env lean <file>`), or with none at all. "Run the tests to see if it works" is a wall kill.
6. **Write the file first, then refine.** Ask for a complete, compiling file before any polishing: a
   half-written file at the wall is worth nothing, and an unwritten one is worse.
7. **Plain data only.** Theorems about lists, naturals and records with plain fields. **Never library
   internals** (`Json.mkObj`, a package's private helpers): the agent has no cheap way to discover them,
   and the wall goes on the search.
8. **Put a stop clause**: "stop after N tool calls and report what is done and what remains", N well
   under 100. The agent does not always honour it; write it anyway. It is the cheapest signal that an
   item is running away, and it gives the next brief something to read.
9. **The `Done when:` sentence is NOT enforced by anything.** Nothing gates a run, a commit or a landing
   on it. Anything you need true must be checked by the **repo gate** or by **you reading the diff**.
10. **Never resubmit a blown item unchanged.** A wall kill, an empty edit or a placeholder file means the
    brief is wrong; reformulate it smaller before it runs again.
11. **Read every diff.** Before you believe the item, read the whole diff yourself. A file of
    placeholders can land.

## Priorities
The pool item field `priority` is a natural number, and bigger is more urgent (`VbmDispatcher.Pool`, the vendored `vbm-dispatcher`
line 23). The effective priority adds one point per quantum of waiting (default 600 s, line 144, `eff`),
so an older item eventually outranks a newer one with a higher number and nothing starves. Ties go to the
older item, then to the smaller id.

## Checklist (one screen)
- [ ] One outcome, in one sentence, with no "and".
- [ ] One file named, and "Touch no other file" written.
- [ ] Under 100 lines changed.
- [ ] A do-not-run list: tier1, test scripts, mise install, network.
- [ ] At most one verification command, named, cheap, offline.
- [ ] Write the file first, refine second.
- [ ] Plain data in every theorem; no library internals.
- [ ] A stop clause with a call count.
- [ ] A `Done when:` line a reader can check by reading the diff (nothing else checks it).
- [ ] Someone will read the diff, and reformulate any item that comes back blown.
