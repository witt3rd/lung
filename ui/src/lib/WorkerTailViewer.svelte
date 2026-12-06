<script lang="ts">
  import {
    formatPicoUsd,
    GatewayClient,
    type ChatTraceEvent,
    type WorkerTailFrame,
    type WorkerTailSpend,
  } from "./gateway";
  import Conversation from "./agent-elements/Conversation.svelte";
  import Message from "./agent-elements/Message.svelte";
  import Reasoning from "./agent-elements/Reasoning.svelte";
  import ToolCall from "./agent-elements/ToolCall.svelte";

  type TailStep =
    | { kind: "reasoning"; seq: number; text: string | null; tokens: number | null }
    | {
        kind: "tool";
        seq: number;
        id: string;
        tool: string;
        input: string;
        status: "pending" | "ok" | "error";
        output: string | null;
        size: number | null;
        pointer: string | null;
      }
    | { kind: "assistant"; seq: number; text: string }
    | { kind: "user"; seq: number; text: string }
    | { kind: "refusal"; seq: number; text: string };

  let {
    client,
    itemId,
    host = null,
    onClose,
  }: {
    client: GatewayClient;
    itemId: string | null;
    host?: string | null;
    onClose?: () => void;
  } = $props();

  let events = $state.raw<ChatTraceEvent[]>([]);
  let lastSeq = $state(0);
  let activeHost = $state<string | null>(null);
  let streamStatus = $state<"connecting" | "streaming" | "waiting" | "idle" | "error">("connecting");
  let streamDetail = $state<string | null>(null);
  let spend = $state<WorkerTailSpend>({
    prompt_tokens: 0,
    cached_tokens: 0,
    output_tokens: 0,
    spent_pico: null,
    spent_usd: null,
  });
  let source: EventSource | null = null;

  function closeStream() {
    if (source) {
      source.close();
      source = null;
    }
  }

  function appendEvent(ev: ChatTraceEvent) {
    if (events.some((e) => e.seq === ev.seq)) return;
    const next = [...events, ev].sort((a, b) => a.seq - b.seq);
    events = next;
    if (ev.seq > lastSeq) lastSeq = ev.seq;
  }

  $effect(() => {
    const id = itemId;
    const h = host;
    closeStream();
    events = [];
    lastSeq = 0;
    activeHost = h;
    streamDetail = null;
    spend = {
      prompt_tokens: 0,
      cached_tokens: 0,
      output_tokens: 0,
      spent_pico: null,
      spent_usd: null,
    };
    if (!id) return;

    streamStatus = "connecting";
    const es = new EventSource(client.streamWorkerTailUrl(id, 0, h ?? undefined));

    es.addEventListener("worker-event", (msg) => {
      try {
        const frame = JSON.parse((msg as MessageEvent<string>).data) as WorkerTailFrame;
        if (frame.host) activeHost = frame.host;
        if (frame.spend) spend = frame.spend;
        if (frame.event) appendEvent(frame.event);
        streamStatus = "streaming";
        streamDetail = null;
      } catch {
        // ignore malformed frame
      }
    });

    // Edge-gateway ClickHouse stream emits `live`, `event`, `spend`, `finished`
    es.addEventListener("live", (msg) => {
      try {
        const frame = JSON.parse((msg as MessageEvent<string>).data) as { host?: string };
        if (frame.host) activeHost = frame.host;
      } catch {
        // ignore
      }
      streamStatus = "streaming";
      streamDetail = null;
    });

    es.addEventListener("event", (msg) => {
      try {
        const ev = JSON.parse((msg as MessageEvent<string>).data) as ChatTraceEvent;
        if (ev && typeof ev.seq === "number" && typeof ev.kind === "string") {
          appendEvent(ev);
          streamStatus = "streaming";
          streamDetail = null;
        }
      } catch {
        // ignore malformed frame
      }
    });

    es.addEventListener("spend", (msg) => {
      try {
        const s = JSON.parse((msg as MessageEvent<string>).data) as Partial<WorkerTailSpend>;
        spend = {
          prompt_tokens: typeof s.prompt_tokens === "number" ? s.prompt_tokens : spend.prompt_tokens,
          cached_tokens: typeof s.cached_tokens === "number" ? s.cached_tokens : spend.cached_tokens,
          output_tokens: typeof s.output_tokens === "number" ? s.output_tokens : spend.output_tokens,
          spent_pico: s.spent_pico !== undefined ? s.spent_pico : spend.spent_pico,
          spent_usd: s.spent_usd !== undefined ? s.spent_usd : spend.spent_usd,
        };
      } catch {
        // ignore
      }
    });

    es.addEventListener("finished", (msg) => {
      try {
        const frame = JSON.parse((msg as MessageEvent<string>).data) as { outcome?: string; sha?: string | null };
        streamStatus = "idle";
        streamDetail = frame.outcome ? `Worker ${frame.outcome}${frame.sha ? ` (${frame.sha.slice(0, 8)})` : ""}` : "Worker finished";
      } catch {
        streamStatus = "idle";
      }
    });

    es.addEventListener("waiting", (msg) => {
      try {
        const frame = JSON.parse((msg as MessageEvent<string>).data) as WorkerTailFrame;
        if (frame.host) activeHost = frame.host;
        streamStatus = "waiting";
        streamDetail = frame.detail ?? "Waiting for worker journal…";
      } catch {
        streamStatus = "waiting";
      }
    });

    es.addEventListener("idle", (msg) => {
      try {
        const frame = JSON.parse((msg as MessageEvent<string>).data) as WorkerTailFrame;
        if (frame.host) activeHost = frame.host;
        if (frame.spend) spend = frame.spend;
        streamStatus = "idle";
        streamDetail = frame.status ? `Worker ${frame.status}` : "Stream idle";
      } catch {
        streamStatus = "idle";
      }
    });

    es.addEventListener("worker-error", (msg) => {
      try {
        const frame = JSON.parse((msg as MessageEvent<string>).data) as WorkerTailFrame;
        streamStatus = "error";
        streamDetail = frame.detail ?? "Worker tail error";
      } catch {
        streamStatus = "error";
      }
    });

    es.onerror = () => {
      if (es.readyState === EventSource.CLOSED) {
        streamStatus = "error";
        streamDetail = "Tail stream disconnected";
        source = null;
      }
    };

    source = es;
    return () => {
      closeStream();
    };
  });

  const steps = $derived.by((): TailStep[] => {
    const out: TailStep[] = [];
    const hiddenFinish = new Set<string>();
    const ordered = [...events].sort((a, b) => a.seq - b.seq);
    for (const ev of ordered) {
      if (ev.kind === "user") {
        out.push({ kind: "user", seq: ev.seq, text: ev.text ?? "" });
      } else if (ev.kind === "thinking") {
        out.push({ kind: "reasoning", seq: ev.seq, text: ev.text ?? null, tokens: ev.tokens ?? null });
      } else if (ev.kind === "toolCall") {
        if (ev.tool === "finish") {
          if (ev.id) hiddenFinish.add(ev.id);
          continue;
        }
        out.push({
          kind: "tool",
          seq: ev.seq,
          id: ev.id ?? `tool-${ev.seq}`,
          tool: ev.tool ?? "tool",
          input: ev.input ?? "",
          status: "pending",
          output: null,
          size: null,
          pointer: null,
        });
      } else if (ev.kind === "toolResult") {
        if (ev.id && hiddenFinish.has(ev.id)) continue;
        const match = out.find((s): s is Extract<TailStep, { kind: "tool" }> => s.kind === "tool" && s.id === ev.id);
        if (match) {
          match.status = ev.ok ? "ok" : "error";
          match.output = ev.output ?? "";
          match.size = ev.size ?? null;
          match.pointer = ev.pointer ?? null;
        }
      } else if (ev.kind === "assistant" && ev.text) {
        out.push({ kind: "assistant", seq: ev.seq, text: ev.text });
      } else if (ev.kind === "refusal") {
        out.push({ kind: "refusal", seq: ev.seq, text: ev.reason ?? "Run refused" });
      }
    }
    return out;
  });

  const statusBadgeClass = $derived(
    streamStatus === "streaming"
      ? "running"
      : streamStatus === "idle"
        ? "progress"
        : streamStatus === "error"
          ? "failure"
          : "warn",
  );
</script>

{#if itemId}
  <section class="tail-panel" aria-label="Live worker tail">
    <div class="panel-head">
      <div>
        <div class="tail-badges">
          <span class="badge {statusBadgeClass}">{streamStatus}</span>
          {#if activeHost}
            <span class="badge mono">{activeHost}</span>
          {/if}
          <span class="badge cost mono">{spend.spent_usd ?? formatPicoUsd(spend.spent_pico)}</span>
          <span class="badge mono">{spend.prompt_tokens.toLocaleString()}p / {spend.output_tokens.toLocaleString()}o tok</span>
        </div>
        <h4>Live Worker Tail · <span class="mono">{itemId}</span></h4>
      </div>
      {#if onClose}
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
      {/if}
    </div>

    {#if streamDetail}
      <p class="muted tail-detail">{streamDetail}</p>
    {/if}

    <Conversation
      itemCount={steps.length}
      scrollKey={lastSeq}
      emptyTitle="Waiting for worker events"
      emptyDescription="Streaming live journal frames as the worker executes."
    >
      {#each steps as step (step.seq)}
        {#if step.kind === "user"}
          <Message role="user" content={step.text} />
        {:else if step.kind === "reasoning"}
          <Reasoning text={step.text} tokens={step.tokens} />
        {:else if step.kind === "tool"}
          <ToolCall
            tool={step.tool}
            input={step.input}
            status={step.status}
            output={step.output}
            size={step.size}
            pointer={step.pointer}
          />
        {:else if step.kind === "assistant"}
          <Message role="assistant" author={activeHost ?? "worker"} content={step.text} />
        {:else if step.kind === "refusal"}
          <div class="banner-error" role="alert">{step.text}</div>
        {/if}
      {/each}
    </Conversation>
  </section>
{/if}

<style>
  .tail-panel {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    padding: 14px;
    display: grid;
    grid-template-columns: minmax(0, 1fr);
    gap: 10px;
    min-width: 0;
    max-width: 100%;
    overflow: hidden;
  }
  .tail-panel h4 {
    margin: 6px 0 0;
    font-size: 13px;
    font-weight: 600;
    color: var(--lung-text);
  }
  .tail-badges {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .tail-detail {
    margin: 0;
    font-size: 12px;
    overflow-wrap: anywhere;
    word-break: break-word;
    max-width: 100%;
  }
</style>
