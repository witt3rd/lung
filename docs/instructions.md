# What a lung agent is told about its workspace: AGENTS.md and skills

Implemented in `impl/Lung/Instructions.lean`, `impl/Lung/guest.py` and `impl/Lung/Python.lean`; tested offline in Tier 1
(`scripts/test_instructions.sh`) and by the `lung-check` suites (`impl/Lung/InstructionsCheck.lean`,
`impl/Lung/JailGolden.lean`).

## Profile instructions

Use the existing `settings.instructions` field on the mesh profile to select an operator-trusted instruction file by absolute path. For implementation work, point it at [profiles/coder.md](../profiles/coder.md) in the installed release. Do not attach it to every agent that can use Python. The profile instructions follow workspace orientation; `LUNG_INSTRUCTIONS` is an explicit launch override. New sessions pick up the change, existing journals retain their original system text.

## AGENTS.md: stacked along the path tree
- **Above and at the workspace:** every `AGENTS.md` from the filesystem root down to the workspace, **outermost first**, is
  appended to the agent's system text (so `~/AGENTS.md` sets the machine's rules, a repo's file its own, and the more specific
  text comes last and wins where they differ). The system text is persisted in the journal as the stored text handle 0 (the limits
  header is the journal's first record), so it is the same byte for byte for the whole run and across restarts (and the prompt cache
  stays warm).
- **Below the workspace (nested):** an `AGENTS.md` in a subdirectory applies only to that subtree, so it is **not** preloaded.
  The first time the agent touches a path under it (`read`, `write`, `edit`, `ls`), the python helper prepends it to the result,
  once; `LUNG_AGENTS_SEEN` tells the guest what was already loaded.
- `LUNG_ORIENT_FILES=a:b` adds files the harness names (duplicates dropped); `LUNG_ORIENT=0` turns it all off.
- Applies to the python (solo) mode. The chief and the steward are not oriented: they are built from a fixed preamble
  (`LungSpec.Preamble`) and have no file tool.

## Skills (Agent Skills convention, agentskills.io)
- **Discovery:** for the workspace and **every ancestor directory**, the skills in `<dir>/.agents/skills/` and
  `<dir>/.claude/skills/` (so `~/.agents/skills` is the user's). A skill is a directory with a `SKILL.md` whose frontmatter has
  a `name` and a `description` (folded `>-` and quoted forms are handled; a skill with no description is skipped). **The
  closest one wins a name collision.** `LUNG_SKILLS=0` turns discovery off.
  **A `name` must be one safe path component** (non-empty, no `/`, no NUL, not `.` or `..`): it becomes the mount target `/tmp/skills/<name>`. A skill whose
  name fails is refused (not mounted, not listed) and the system text says so (`SKILLS REFUSED (...): "../etc"`); the jail refuses it a second time.
- **Progressive disclosure:** only the name, description and location go into the system text. The agent reads a skill's
  `SKILL.md` when the task matches (`read('/tmp/skills/<name>/SKILL.md')`) and follows it; paths inside it are relative to its
  own directory, which is mounted too.
- **The jail:** `$HOME` is hidden, and skill directories are usually symlinks into a repo under it, so each skill's **real directory** is mounted **read-only** at `/tmp/skills/<name>`. An agent cannot edit a
  skill.
- Live: from this repo's workspace it sees 1 AGENTS.md file (the repo's; a worktree has none above it) and 1 skill
  (`.agents/skills/lung`).

## Not done
- **Skills for the chief and steward** (they have no file tool and a fixed preamble instead of the workspace's instructions).
  A `read_skill` verb would do it.
- **Trust gating** of project-level skills. Every repo lung works on today is
  ours; revisit before pointing it at a foreign checkout.
- **Skill `scripts/`** run in the jail like any other code, but a skill that needs a tool the jail lacks will fail.
- Skills loaded by the *harness* on a trigger (rather than by the model's choice) and re-reading skills when they change
  mid-run (the listing is fixed in the system text for cache coherence).
