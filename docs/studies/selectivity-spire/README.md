# How much does a coverage map reduce the tests a change needs? A measurement on spire-venue (2026-11-15)

Scripts (Node 26; each reads a throwaway clone and writes nothing in it): `select.mjs` (import graph over the whole codebase, replay of the last 400 merged changes), `dyn.mjs` (V8 coverage of a seeded sample of 150 server test files: `NODE_V8_COVERAGE`, no extra tool), `replay4.mjs` (the real diff hunks of each merged change mapped to the functions they overlap, then to the sampled tests that load or execute them). The paths inside are the author's; adjust `root`.

## What was measured
spire-venue at `0538ce0476`: 7,984 tracked files, 6,526 code files, 3,363 test files (2,490 server, 785 app), 26,065 import edges. 6,517 commits in the last 90 days.

**1. Static, file level, the whole codebase** (`select.mjs`; an upper bound): a source file is imported (transitively) by a median of 8 test files (0.2%), p90 1,022 (30%), p99 1,954 (58%); 1,063 files reach no test. Over the last 400 merged changes (368 code-only, 7 global such as `package.json`, 16 documentation-only, 9 assets-only), the test files a change could affect, out of 3,363: **median 26 (0.8%), mean 443 (13%), p75 1,060 (32%), p90 1,372 (41%), max 2,003 (60%)**. It is two populations: 26% of changes reach more than 1,000 test files, because a few hub files under `server/src/platform/` are imported by about 60% of all tests.

**2. Dynamic coverage of 150 sampled server tests** (`dyn.mjs`): all 150 passed without any service, in 155 s (about 1 s each). A test loads on average 599 source files and executes **15.3% of the functions in them**. For a change to ONE RANDOM function: 46.2% of tests are affected at file level, 1.6% at function level (**29.6 times fewer**), and 68% of the functions are executed by none of the 150.

**3. The replay with the real diff hunks** (`replay4.mjs`; 177 of the last 400 merged changes touched a server or shared source file loaded by the sampled tests; each hunk is mapped to the named functions, methods and top-level statements it overlaps; tests affected = those executing the function, or loading the file for a top-level value edit):

| Rule | mean % of the sampled server tests a change needs | median | changes needing none |
|---|---:|---:|---:|
| the whole suite (today) | 100 | 100 | 0% |
| file level (every test that loads a changed file) | 77.2 | 100 | 0% |
| region level, strict (an import, type or comment edit counts as a top-level edit) | 57.0 | 100 | 21% |
| region level, pragmatic (a comment, an import or export line and a type declaration have no runtime effect on a test) | **36.8** | **3.3** | **36%** |

What the 2,663 hunks are: function(s) 55%, import 18%, top-level value 9%, comment 9%, type 9%.

## What it says
- **The random-function estimate (30 times) is not what real changes see.** Real changes are 2.1 times better than file level on the mean under the pragmatic rule (1.4 times under the strict rule), not 30. They are strongly bimodal: about half of the changes need a few percent of the tests (median 3.3%) and over a third need none, while about a quarter still need all of them, because they edit a top-level value or a function that nearly every test executes (the platform hubs). Coverage cannot remove a test that really executes the changed code.
- **The tail is a property of the tests and of the hubs**, not of the instrument. A function executed by every test is a wide dependency; the remedies are tests that exercise less, and (under the best-effort model of vbm-land 0.19) letting a change that edits a hub run a bounded, most-relevant subset while the release candidate runs the rest.
- **Not measured** (so the real suite may be worse): the 785 app tests, the 660 tests outside `server/tests`, the DB tests (5,000, which need a database; the sample needed none) and end-to-end tests. The sample is 150 of 2,490 server test files (6%); function identity across commits is by name (a rename is a miss, counted as no tests); history is replayed against HEAD's coverage; a change outside the 177 (app-only, documentation, tests) is not in the table.
