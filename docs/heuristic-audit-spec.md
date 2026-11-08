# Heuristic audit — behaviour decided by text instead of a typed value
rg `startsWith endsWith isPrefixOf isSuffixOf hasSub isInfixOf contains secretWord keyword toLower` over `spec/ impl/`, deciding hits only (`*Check.lean` assertions excluded). `typed` = a typed value could replace it; `judgment` = a genuine reading of free text. No regex/PCRE in either tree: every rule is a prefix, a suffix, a substring or a split.
## Credentials
- `spec/LungSpec/Policy.lean:187` `hasSub` (splitOn) — the substring primitive under every redaction rule — judgment.
- `spec/LungSpec/Policy.lean:190-193` `secretWord` — 11 fixed prefixes (`sk- ghp_ AKIA xox eyJ gho_ ghu_ ghs_ ghr_ github_pat_ tid=`) plus `length≥20` decide what is masked at the one door, journal and store included — judgment (a token has no type).
- `spec/LungSpec/ReasoningText.lean:25-27` `secretName` — the word list `KEY TOKEN SECRET PASSWORD PASSWD CREDENTIAL` in an env var name decides which values are secret — typed (a declared secret list).
- `spec/LungSpec/ReasoningText.lean:36,42,45` `usable`/`knownWord`/`secret` — `8≤length`, a value contained in a word (≥8 chars) and `secretWord` together decide masking — judgment (only `usable` is typed-friendly).
- `impl/Lung/Store.lean:69` — reasoning text is cut apart by `splitOn "\n[... "` / `splitOn "]\n"`, i.e. by the note's prose — typed (an out-of-line record with a handle exists beside it).
## Wire and provider
- `spec/LungSpec/WireError.lean:47-50` `overflowText` — 12 substring tests on the lower-cased message decide the context-overflow class — judgment (the HTTP status cannot carry it).
- `impl/Lung/WireErrorCheck.lean:32-36,12` — the handler's copy of that word list, and `splitOn ":"` for the status — judgment, and a drift risk against the spec copy.
- `spec/LungSpec/WireReply.lean:48-55,223` — an SSE line is `data:`/`event:`/`id:` and `\r`-ended by `startsWith`/`endsWith`, and `isJson` is `startsWith "{"` — typed (a line ADT; parse and match on the result); `impl/Lung/WireReplyCheck.lean:52,62` repeats it.
- `spec/LungSpec/Policy.lean:150-151` `splitSpec` — `copilot:`/`openrouter:` prefixes decide provider vs model id — typed (a provider field; a model id with a colon is safe only by luck).
- `impl/Lung/Instructions.lean:32` — skills are found by scanning `LungSpec.InstructionsPlan.scanRoots` for `SKILL.md` — typed (one constant, one definition; no judgment).
- `spec/LungSpec/Policy.lean:169-175` `sameModel` — drops `~` and `-latest`, then accepts either-way prefix — judgment (alias resolution belongs to the provider).
- `spec/LungSpec/DeviceFlow.lean:34` — `startsWith "https://"` is the whole trust test for a verification URI — typed (a URI value).
- `impl/Lung/CopilotLoginCheck.lean:11-17` + `spec/LungSpec/CopilotLogin.lean:97,137` — profile-name charset, `startsWith "."`, `splitOn "proxy-ep="`, `host.startsWith "proxy."` decide the API host — judgment on the login blob, typed for the name.
- `spec/LungSpec/Stored.lean:72,76` — a stored record's kind is `startsWith "{\"lung\":\"asst\""` / `"{\"calls\""` / `"{\"content\""` / `"{"` — typed (the record already carries a tag; the prefix is a weaker second encoding).
## Failure reading
- `spec/LungSpec/ChiefSettle.lean:85-93` `offStop` and the quota/auth tests — a member's report is classified by `startsWith "[failed: LungSpec.FailureKind.off]"` and friends — typed (the report could carry the `FailureKind` it was built from): the clearest typed replacement here.
- `spec/LungSpec/Reading.lean:7-9,33-39` `verdictLine`/`verdict` (`splitOn "\n"` then `contains "VERDICT:"`) — a member's stdout is scanned for a verdict line — judgment (acknowledged at `spec/LungSpec/ChiefSettle.lean:28`).
- `impl/Lung/DeviceFlowCheck.lean:20,69` — `startsWith "https://"` and `startsWith "device flow failed: "` on an error string — typed.
## Briefs, asks, inboxes
- `spec/LungSpec/Asks.lean:67-70` — Intent and `Done when:` are found by `startsWith "## Intent"` / `startsWith "Done when:"` on trimmed lines — judgment (the brief is model free text).
- `spec/LungSpec/Asks.lean:100-102` — `file:`/`gh:` prefixes and `splitOn "#"` decide an env reference — typed (a reference ADT).
- `spec/LungSpec/BriefLint.lean:18-22,80-86` — `stopWords`, the denied word lists, the literal `"NOT"` and a `scripts/test_` prefix on a word decide a refused brief — typed for the word lists (policy data, not reading), judgment for the prefix in prose.
- `spec/LungSpec/InboxFiles.lean:21,24` `isMsg`/`isItem` and `spec/LungSpec/Instances.lean:69` `isIndexFile` — `endsWith ".msg" && !startsWith "."`, `endsWith ".json"` — typed (the extension is the type); retired double `impl/Lung/InboxFilesCheck.lean:9-11`.
- `impl/Lung/Instances.lean:142` — a stop request is an id `startsWith "halt-"` — typed.
- `spec/LungSpec/Calls.lean:207,276` — a verb needs a `task` argument iff `name.endsWith "_task"` — typed (the schema's `required`, which `spec/LungSpec/CallGuard.lean:13` records as the retirement of exactly this suffix rule).
## Paths and process text
- `spec/LungSpec/Off.lean:116-119` `dirPrefix`/`underDir` — `startsWith dir++"/"` decides which journals a stop may touch — typed (a path type).
- `spec/LungSpec/Wake.lean:589-594` `whoOf` — `(path.splitOn "/").reverse` takes the last two parts to name an agent the index does not list — typed (a path type; a Windows-style or trailing-slash path names it wrongly).
- `spec/LungSpec/RoleSetup.lean:44` `protectPath` — `startsWith "/"` decides absolute vs relative — typed.
- `impl/Lung/Python.lean:214` — `startsWith "/tmp/skills/"` plus `!contains '/'` decides a skill name is safe — typed (a path component; the most load-bearing string check in `impl/`).
- `spec/LungSpec/PyStrike.lean:176` — a `.git` file is followed only if its first line `startsWith "gitdir: "` — typed (git's own format).
- `spec/LungSpec/ChiefEntry.lean:102` — the executable is `/proc/self/exe` only if it `endsWith " (deleted)"` — judgment (the kernel evidence is text).
- `spec/LungSpec/Reply.lean:404` `extendsPrev` — `isPrefixOf` on the previous context decides prompt-cache coherence — typed (it is already a typed block list); `impl/Lung/Skeleton.lean:38-39` and `impl/Lung/Sim.lean:89-91` read RSS from `/proc` lines `startsWith "VmRSS:"` — judgment (procfs is untyped).
Doubts: `spec/LungSpec/Stored.lean:145,151` and `spec/LungSpec/BriefLint.lean:112-125` are theorems about the heuristics above and inherit them rather than decide; `impl/Lung/guest.py:261` (shape test picks kwargs) is a one-constant rule I did not judge; `impl/Lung/*Check.lean` copies are test doubles and the drift watch-list.
