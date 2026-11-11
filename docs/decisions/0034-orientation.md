# 0034 — Orientation: understand a repository in a few calls, not 175

Status: the direction decided 2026-11-10 (captain); item order proposed. Builds on 0030 (the router and its classes), 0028 (memory scopes) and 0026 (code decides, a model judges).

## Measured
A pool run of the session driver (a 12-file change, reasoning high) made 338 tool calls. The decision model classified each one: **175 were reading or searching (70% of the model time), 90 verifying (14%), 54 editing (10%), 12 fixing an error (4%)**. The run's actual editing took about 4.6 minutes of a 45-minute inference total. The agent reads one thing, thinks hard (about 1,150 hidden reasoning tokens per call, about 10 s), reads the next. A person skims twelve files in minutes. `grep` is already ripgrep (found on the jail's PATH), so the cost is the NUMBER of calls, not the search speed.

## Decided
1. **The agent is given orientation tools, so it reads many things in one call and skims before it reads.**
   - `read_many(items)`: one call, every file, in order (`items` lists a path or a `(path, from, to)` range of 1-based lines). The page limit of `read` (2000 lines) is DELETED: a long file comes back whole and an oversized result is a pointer (`recall`), like every other result (no caps on what a model reads; decision 0002).
   - `outline(path)`: the declarations of a file with a one-line head and their line range. By the language's REAL parser, never by pattern matching: Lean by the Lean frontend, Python by `ast`, Markdown by its headings, shell by its header comment.
   - `repo_map()`: the sitemap. The tracked files of the tree (deterministic, from git), each with its kind, its size and its title, where the title is the first line of the module docstring (Lean), the first heading (Markdown) or the header comment (shell and Python). Built on demand and CACHED BY BLOB HASH outside the repository, so only changed files are re-read; the harness warms it before the jail starts. A file with no title may get a one-line purpose from a fast model (a judgement, cached by blob hash), later.
2. **The map is project knowledge** at domain scope (0028): a derived note per file, citing the blob it came from, superseded when the file changes. It moves into the memory port (vbm-memory) once supersession lands; the on-demand cache is the first implementation.
3. **Effort is chosen per step, not per task.** The router (0030) picks a class and a reasoning level for each request: a reading step is `low`, an edit or a design step is `high`, a conflict resolution is `low`. How the kind of the next step is known is open (a judge's typed answer from the last result, or the agent declaring it). Whether changing the level mid-session breaks a provider's prompt cache is to be MEASURED per provider, not assumed.
4. **Every item records its tool-call mix** (reading, editing, verifying, fixing), judged by the decision model, in its outcome event: the standing metric that shows whether any of this works. It costs about $0.01 an item.
5. Naming the files a task will read, up front, helps only when they are known, which is rarely; it is not a design element.

## Open
- The outline of non-Lean, non-Python files with no parser (a plain-text or data file): none, until a need is shown.
- Where the map cache lives (a host directory bound read-write into the jail, or built by the harness and bound read-only).
- Whether the model, given `read_many`, uses it; the preamble says so, and the tool-call mix says whether it worked.

## Order
(1) `read_many`, the page limit deleted, one preamble sentence; measure the reading share on the next items. (2) `outline` and `repo_map`. (3) per-step effort. (4) the none, low, high A/B on a fixed brief, with the reviewer counting findings.
