# 0021 The reasoning log: the model's reasoning text, recorded in full beside the journal

Direction: the captain's (record the reasoning traces; the first pool runs lost 64% of their wall clock to thinking nobody could read). Recording, not a gate. On by default; `LUNG_REASONING_LOG=0` turns it off.

## What the provider gives (probed 2026-11-06, OpenRouter `deepseek/deepseek-v4.1-flash-1017`, 5 tiny calls)
The reasoning TEXT is returned by default, no request parameter: `choices[0].message.reasoning` (plain) or `delta.reasoning` per chunk (stream), plus `reasoning_tokens` in `usage`. The pinned vbm-llm reads the count and drops the text, so lung reads the text from the same answer with the same pinned parser (`LungSpec.ReasoningText.ofAnswer`); the reply the machine acts on is read as before. Library slice for the agentlibs lane, when wanted: `Message.reasoning` and `Delta.reasoning` in `OpenAI/Response.lean`/`Chunk.lean`, the fold appending it in `Stream.lean`, a theorem that the folded text is the in-order concatenation of the chunks'. Real captures: `scripts/golden/openrouter-reasoning-*`.

## What is recorded
Per call, the whole reasoning text, never cut, secrets masked only (credential shapes, and the exact values of the environment's KEY/TOKEN/SECRET/PASSWORD/CREDENTIAL variables), in `<journal>.reasoning/<sha256>` (the substrate's `journalAppend`: write and fsync), then one journal record `reasoning` (`stored` hash and bytes; or `absent` when the provider counted reasoning tokens and returned no text). The count itself is the `usage` record's `r`. The text is no context block, event or store handle: the model never reads it, and `scripts/test_reasoning_log.sh` checks the requests are byte for byte equal with the log on and off. A failure to record is said on stderr and never fails the run.

`Store.put` was not used: it writes numbered `put` records into the journal (not hash-addressed files), so the text could never leave without rewriting the chain. The `.reasoning` directory lives and goes with its journal.

## Size, and cold storage
No cap on content. Bounding the store is the cold-storage move: `LungSpec.ReasoningTier` (hot = newest 100 runs a host, cold = compressed off the host, 30 days for runs that read a stranger's text, 180 otherwise; the chain and numbers forever). Not built: the handler that moves bodies. Off-host target: the Synology NFS `/mnt/nasty` (mounted on et, chef, x). Nothing closes a day today; the smallest step is one call after `finish` in `runPrompt`/`recover` that archives the runs outside the hot window.

## Not proved
That the provider's reasoning is the model's whole reasoning (the count says how much there was; the record says when the text is absent); that a secret of no known shape that is not in the environment is masked; that the file written is the text (checked on real files).
