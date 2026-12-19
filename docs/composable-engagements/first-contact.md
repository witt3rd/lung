# L01 field test: can a conversation request a finding, not a patch?

**Baseline:** `660a9a78d9527ce8ee794c4c8e4a06340b7e267b`. This is the first boundary of the [L13 scenario](ROADMAP.md), not a successful fleet run. The owner asks for a read-only investigation of Prospecta P01. A specialist must be able to return evidence to this conversation without changing the source repository. A tool call, queue receipt, model acknowledgment or clean worktree is not evidence that this happened.

**Result: blocked before dispatch.** The native chat and the steward chat have different contracts. Neither tested path demonstrated a report-only assignment. Do not manufacture a documentation change to make a research result count as work.

| Path | Observation | Classification |
|---|---|---|
| Native `lung-agent chat` | The mock received `python` and `recall` (message-handle retrieval), not `send` or `outcome`. A scripted `send` appeared in `chat-events` as a tool call, but the next model request carried `[no result]`. The round ended `answered`. | Session works; native delegation pair not exposed in this configuration. An answered turn is not an assignment receipt. |
| Native continuation | A new process using `chat --continue` resumed the same journal and answered a second message. | Usable control for turn continuity, **not** evidence of concurrent work or recovery of a child. |
| Steward `runChatTurn` | A `research` submission with no files was refused before the injected submission port. Naming `docs/studies/fixture.md` reached it exactly once. | File-based research submission works to the port. A conversational finding has no matching output contract here. |
| Delivery | The pinned orchestrator's `onWork` treats a done result with no commit as `noProgress` on its ordinary work path. | Source inspection only. Retain this protection for code delivery. Do not assume that removing the UI's file check solves delegation. |

A separate run with `LUNG_NO_PYTHON=1` still advertised `python` in the first request. This measured the tool list, not tool execution. Do not infer read-only authority from that setting. The scripted model called only `send`.

## Where the paths diverge

1. [LAN gateway](../../gateway/server.ts), `/v1/commands/send_chat`: `useUnified` selects the steward runtime or starts `lung-agent chat`. These are alternative bindings, not consecutive stages. No deployed gateway configuration was inspected.
2. [Native role assembly](../../impl/Lung/Roles.lean), `buildEnv` → [RolesRead](../../spec/LungSpec/RolesRead.lean), `buildEnvPlan`: setup and recall plus configured database, host, memory and MCP ports, then review/end tools. The [one-inbox decision](../decisions/0029-one-inbox.md) already describes delegation as a tool. [SendTool](../../spec/LungSpec/SendTool.lean) describes `send` and `outcome`; [SendId](../../spec/LungSpec/SendId.lean) describes a replay identity. No production binding of this pair was located at this revision. External tools and custom deployments were not tested.
3. [Steward runtime](../../ui/src/lib/server/chat-runtime.ts), `runChatTurn`: `submit_work` checks concrete file paths before calling the port. The LAN adapter asks research workers to write findings to those files and directs replies to `steward:<project>`. The [edge adapter](../../ui/src/lib/server/edge-gateway.ts) passes the task kind but supplies class `impl` and implementation-oriented completion criteria. Neither adapter was sent a real submission. A project address alone does not establish delivery to the originating conversation.
4. [OrchestrateDrive](../../spec/LungSpec/OrchestrateDrive.lean) and [the pinned machine](../../vendor/vbm-orchestrator/VbmOrchestrator/Step.lean), `step` → `onWork`: distinguish a code candidate from a returned finding **before** entering a commit-required path. `pool/task` supports optional files; absence of a file list is not a read-only grant.

## Reproduce without a queue or model account

On a build host at the baseline, run `mise exec -- lake build lung-agent` first. In a fresh shell at the repository root, run the following blocks. They use only the existing loopback mock and an in-memory submission spy. The first block exercises a real binary, the second a real chat runtime with fake ports. Neither asks a model to reason or invokes a worker. The assertions characterize this revision; change the expected observation when the gap closes, not the contract for accepting results.

```bash
env -i PATH="$PATH" bash <<'SH'
set -euo pipefail
T=$(mktemp -d); export HOME=$T; mkdir "$T/work"
source scripts/mock-serve.sh
trap 'kill "$srv" 2>/dev/null || :; wait "$srv" || :; rm -r -- "$T"' EXIT
MOCK_BODIES="$T/bodies" mock_serve '{"replies":[{"tool_calls":[{"name":"send","arguments":{"project":"prospecta","intent":"Inspect dream callers; no writes","done_when":"Return source locators"}}]},"First round.","Second round."]}'
export LUNG_HOME="$T/home" LUNG_MODEL=mock LUNG_BASE_URL="http://127.0.0.1:$port/v1" LUNG_API_KEY=x
export LUNG_CALLS_PER_HOUR=12 LUNG_JOURNAL="$T/session" LUNG_WORKDIR="$T/work" LUNG_PY_STATE="$T/state"
bin=.lake/build/bin/lung-agent
timeout 30 "$bin" chat 'Delegate a read-only investigation of Prospecta P01.'
jq -e '[.tools[].function.name] | sort == ["python","recall"]' "$T/bodies/1.json"
jq -e '[.messages[]|select(.role=="tool")|.content]==["[no result]"]' "$T/bodies/2.json"
timeout 30 "$bin" chat --continue "$T/session" --message 'What did you learn?'
"$bin" chat-events "$T/session" | jq -se '
  (map(select(.kind=="toolCall").tool)==["send"]) and
  (map(select(.kind=="turnEnd" and .outcome=="answered").turn)==[1,2])'
SH
```

```bash
node --input-type=module <<'JS'
import {runChatTurn} from './ui/src/lib/server/chat-runtime.ts';
import assert from 'node:assert/strict';
for (const files of [[], ['docs/studies/fixture.md']]) {
  const sent = [], results = [];
  const item = {project:'fixture',slug:'check',title:'Read-only assessment',
    intent:'Report findings to caller',files,task_kind:'research'};
  await runChatTurn({kind:'steward',steward:'fixture',project:'fixture'},
    'Investigate only. Do not edit files.', {
      apiKey:'mock',model:'primary',fastModel:'status',apiBase:'http://127.0.0.1:1',onEvent:async()=>{},
      submitWork:async w=>{sent.push(w);return {ok:true,output:'fixture receipt'};},
      fetch:async (_,init)=>{
        const r=JSON.parse(init.body);
        let message={content:'Fixture response.'};
        if (r.model==='primary') {
          const result=r.messages.find(m=>m.role==='tool');
          if (result) results.push(result.content);
          else {
            assert.deepEqual(r.tools.map(t=>t.function.name),['submit_work']);
            message={tool_calls:[{id:'c1',function:{name:'submit_work',arguments:JSON.stringify(item)}}]};
          }
        }
        return Response.json({choices:[{message}]});
      }});
  assert.equal(sent.length,files.length);
  assert.equal(results.length,1);
  assert.match(results[0],files.length ? /^fixture receipt$/ : /^Refused: .*concrete/);
}
JS
```

## Next experiment: one request, one independently observed finding

Before four-way fan-out, trace one typed, report-only assignment in isolation. Reuse the existing inbox, profile, queue, receipt and recovery machinery where compatible. Check the actual role and tool set at launch; descriptive text such as “research” is not enforcement. Bind the request to the caller, source revision, authorized scope and receiving conversation. The worker should return a finding with source locators or an explicit refusal, not an invented commit. Require the parent to see the right result after restart, with no duplicate assignment, no repository write and no publication. Keep the existing no-change refusal for code as a control.

Stop if authority, result routing or recovery cannot be established. Only after that control passes, exercise four specialists, independent steering, overlapping turns and interruption. No claims yet about elastic placement, real agent judgment, read-only sandbox enforcement, user-perceived latency or cost per accepted finding.
