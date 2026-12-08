<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type BlackboardEntryRow,
    type ChatSessionRow,
    type ChatTraceEvent,
    type ChatUsage,
    type PresenceSessionRow,
  } from "./gateway";
  import Conversation from "./agent-elements/Conversation.svelte";
  import Message from "./agent-elements/Message.svelte";
  import Reasoning from "./agent-elements/Reasoning.svelte";
  import ToolCall from "./agent-elements/ToolCall.svelte";
  import ContextMeter from "./agent-elements/ContextMeter.svelte";
  import VoiceCallDrawer from "./VoiceCallDrawer.svelte";

  type TurnStep =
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
    | { kind: "assistant"; seq: number; text: string };

  interface TurnGroup {
    turn: number;
    userText: string | null;
    steps: TurnStep[];
    refusal: string | null;
    outcome: string | null;
  }

  let {
    client,
    sessions,
    scopes,
    activeScope,
    seedContext = null,
    onSessionsRefresh,
  }: {
    client: GatewayClient;
    sessions: ChatSessionRow[] | null;
    scopes: Array<{ slug: string; label: string }>;
    activeScope: string;
    seedContext?: { id: number; project?: string | null; prompt: string; label?: string } | null;
    onSessionsRefresh: () => Promise<void>;
  } = $props();

  function makeSessionId(): string {
    return `chat-${Date.now().toString(36)}-${Math.random().toString(36).slice(2, 6)}`;
  }

  function normalizeScope(raw: string | null | undefined, fallback: string): string {
    const trimmed = (raw ?? "").trim();
    if (!trimmed) return fallback || "fleet";
    return trimmed.startsWith("steward:") ? trimmed.slice("steward:".length) : trimmed;
  }

  let activeSessionId = $state(makeSessionId());
  let selectedScope = $state(normalizeScope(activeScope, scopes[0]?.slug ?? "fleet"));
  const targetSteward = $derived(`steward:${selectedScope}`);
  const effectiveScopes = $derived.by(() => {
    const out = [...scopes];
    if (selectedScope && !out.some((s) => s.slug === selectedScope)) {
      out.unshift({ slug: selectedScope, label: selectedScope });
    }
    if (out.length === 0) {
      out.push({ slug: "fleet", label: "fleet" });
    }
    return out;
  });
  let events = $state.raw<ChatTraceEvent[]>([]);
  let lastSeq = $state(0);
  let turnInFlight = $state(false);
  let sending = $state(false);
  let voiceLive = $state(false);
  let draft = $state("");
  let chatError = $state<string | null>(null);
  let streamSource: EventSource | null = null;
  let pollTimer: ReturnType<typeof setInterval> | null = null;
  let pollingChat = false;
  let pendingUserText = $state<string | null>(null);
  let lastSeedId = $state<number | null>(null);
  let activeContextLabel = $state<string | null>(null);
  let presenceSessions = $state.raw<PresenceSessionRow[]>([]);
  let blackboardEntries = $state.raw<BlackboardEntryRow[]>([]);
  let presenceError = $state<string | null>(null);
  let presenceTimer: ReturnType<typeof setInterval> | null = null;
  let refreshingPresence = false;

  const usageSummary = $derived.by((): ChatUsage => {
    let promptTokens = 0;
    let cachedTokens = 0;
    let outputTokens = 0;
    let spentSum = 0n;
    let hasPriced = false;
    for (const ev of events) {
      if (ev.kind === "usage") {
        promptTokens += ev.promptTokens ?? 0;
        cachedTokens += ev.cachedTokens ?? 0;
        outputTokens += ev.outputTokens ?? 0;
        if (ev.spentPico && /^\d+$/.test(ev.spentPico)) {
          spentSum += BigInt(ev.spentPico);
          hasPriced = true;
        }
      }
    }
    return {
      prompt_tokens: promptTokens,
      cached_tokens: cachedTokens,
      output_tokens: outputTokens,
      spent_pico: hasPriced ? spentSum.toString() : null,
      cache_share_millionths: promptTokens > 0 ? Math.floor((cachedTokens * 1_000_000) / promptTokens) : null,
    };
  });

  const turns = $derived.by((): TurnGroup[] => {
    const byTurn = new Map<number, TurnGroup>();
    const hiddenToolIds = new Set<string>();
    const ordered = [...events].sort((a, b) => a.seq - b.seq);
    for (const ev of ordered) {
      let g = byTurn.get(ev.turn);
      if (!g) {
        g = {
          turn: ev.turn,
          userText: null,
          steps: [],
          refusal: null,
          outcome: null,
        };
        byTurn.set(ev.turn, g);
      }
      if (ev.kind === "user") {
        g.userText = ev.text ?? "";
      } else if (ev.kind === "notice") {
        // Harness finish reminders are internal session plumbing; keep them out of the chat transcript.
      } else if (ev.kind === "thinking") {
        g.steps.push({ kind: "reasoning", seq: ev.seq, text: ev.text ?? null, tokens: ev.tokens ?? null });
      } else if (ev.kind === "toolCall") {
        if (ev.tool === "finish") {
          if (ev.id) hiddenToolIds.add(ev.id);
          continue;
        }
        g.steps.push({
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
        if (ev.id && hiddenToolIds.has(ev.id)) continue;
        const match = g.steps.find((s): s is Extract<TurnStep, { kind: "tool" }> => s.kind === "tool" && s.id === ev.id);
        if (match) {
          match.status = ev.ok ? "ok" : "error";
          match.output = ev.output ?? "";
          match.size = ev.size ?? null;
          match.pointer = ev.pointer ?? null;
        }
      } else if (ev.kind === "assistant") {
        if (ev.text) g.steps.push({ kind: "assistant", seq: ev.seq, text: ev.text });
      } else if (ev.kind === "refusal") {
        g.refusal = ev.reason ?? "Run refused";
      } else if (ev.kind === "turnEnd") {
        g.outcome = ev.outcome ?? "answered";
      }
    }
    for (const g of byTurn.values()) {
      g.steps.sort((a, b) => a.seq - b.seq);
    }
    return [...byTurn.values()].sort((a, b) => a.turn - b.turn);
  });

  const liveStatusLine = $derived.by((): string => {
    // Prefer the latest server-emitted `status` or short `thinking` line directly (unified stream, dumb renderer)
    for (let i = events.length - 1; i >= 0; i--) {
      const ev = events[i];
      if (ev.kind === "assistant" || ev.kind === "turnEnd") break;
      if ((ev.kind === "status" || ev.kind === "thinking") && typeof ev.text === "string" && ev.text.trim() && ev.text.trim().length <= 120) {
        return ev.text.trim();
      }
    }
    return "Working on your question…";
  });

  function stopPresencePoll() {
    if (presenceTimer !== null) {
      clearInterval(presenceTimer);
      presenceTimer = null;
    }
  }

  async function refreshPresenceOnce(scope = selectedScope, sessionId = activeSessionId) {
    if (refreshingPresence) return;
    refreshingPresence = true;
    try {
      const res = await client.presence({
        project: scope || undefined,
        session_id: sessionId || undefined,
      });
      if (scope !== selectedScope) return;
      presenceSessions = res.data.sessions;
      blackboardEntries = res.data.blackboard;
      presenceError = null;
    } catch (err) {
      presenceError = err instanceof GatewayError ? `${err.code}: ${err.message}` : null;
    } finally {
      refreshingPresence = false;
    }
  }

  function presenceStatusClass(status: PresenceSessionRow["status"]): string {
    if (status === "active") return "ready";
    if (status === "paused") return "warn";
    if (status === "ended") return "blocked";
    return "queued";
  }

  function blackboardKindClass(kind: BlackboardEntryRow["kind"]): string {
    if (kind === "alert") return "failure";
    if (kind === "focus" || kind === "handoff") return "insight";
    if (kind === "status") return "progress";
    return "";
  }

  function closeStream() {
    if (streamSource) {
      streamSource.close();
      streamSource = null;
    }
  }

  function stopPoll() {
    if (pollTimer !== null) {
      clearInterval(pollTimer);
      pollTimer = null;
    }
  }

  function appendEvents(incoming: ChatTraceEvent[]) {
    if (incoming.length === 0) return;
    const seen = new Set(events.map((e) => e.seq));
    const merged = [...events];
    let maxSeq = lastSeq;
    for (const ev of incoming) {
      if (!seen.has(ev.seq)) {
        seen.add(ev.seq);
        merged.push(ev);
        if (ev.kind === "user") {
          if (pendingUserText !== null) pendingUserText = null;
          turnInFlight = true;
        } else if (ev.kind === "turnEnd" || ev.kind === "refusal") {
          turnInFlight = false;
        }
      }
      if (ev.seq > maxSeq) maxSeq = ev.seq;
    }
    merged.sort((a, b) => a.seq - b.seq);
    events = merged;
    lastSeq = maxSeq;
  }

  async function pollChatOnce(sessionId: string) {
    if (pollingChat || sessionId !== activeSessionId) return;
    pollingChat = true;
    try {
      const res = await client.chat(sessionId, lastSeq);
      if (sessionId !== activeSessionId) return;
      if (res.data.events.length > 0) {
        appendEvents(res.data.events);
      }
      if (res.data.last_seq > lastSeq) {
        lastSeq = res.data.last_seq;
      }
      const stillInFlight = res.data.status === "in_flight";
      if (!stillInFlight) {
        turnInFlight = false;
        pendingUserText = null;
        stopPoll();
        void onSessionsRefresh();
      }
    } catch {
      // ignore transient 404 before journal is created or brief poll failure
    } finally {
      pollingChat = false;
    }
  }

  function openStream(sessionId: string, afterSeq: number) {
    closeStream();
    const es = new EventSource(client.streamChatUrl(sessionId, afterSeq));
    es.addEventListener("chat-event", (msg) => {
      try {
        const parsed = JSON.parse((msg as MessageEvent<string>).data) as { event?: ChatTraceEvent };
        if (parsed.event) {
          appendEvents([parsed.event]);
          if (parsed.event.kind === "turnEnd" || parsed.event.kind === "refusal") {
            turnInFlight = false;
            void onSessionsRefresh();
          }
        }
      } catch {
        // ignore malformed frame
      }
    });
    es.addEventListener("idle", () => {
      turnInFlight = false;
    });
    es.onerror = () => {
      if (es.readyState === EventSource.CLOSED) {
        streamSource = null;
      }
    };
    streamSource = es;
  }

  async function selectSession(row: ChatSessionRow) {
    closeStream();
    stopPoll();
    pendingUserText = null;
    chatError = null;
    activeSessionId = row.session_id;
    selectedScope = normalizeScope(row.project ?? row.steward, activeScope);
    events = [];
    lastSeq = 0;
    turnInFlight = row.in_flight;
    try {
      const res = await client.chat(row.session_id, 0);
      events = res.data.events;
      lastSeq = res.data.last_seq;
      turnInFlight = res.data.status === "in_flight";
      openStream(row.session_id, res.data.last_seq);
    } catch (err) {
      chatError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    }
  }

  function startNewSession() {
    closeStream();
    stopPoll();
    pendingUserText = null;
    chatError = null;
    activeSessionId = makeSessionId();
    selectedScope = normalizeScope(activeScope, scopes[0]?.slug ?? "fleet");
    events = [];
    lastSeq = 0;
    turnInFlight = false;
    activeContextLabel = null;
  }

  $effect(() => {
    if (events.length === 0 && !turnInFlight && !seedContext) {
      selectedScope = normalizeScope(activeScope, scopes[0]?.slug ?? "fleet");
    }
  });

  $effect(() => {
    if (seedContext && seedContext.id !== lastSeedId) {
      lastSeedId = seedContext.id;
      startNewSession();
      selectedScope = normalizeScope(seedContext.project, activeScope);
      draft = seedContext.prompt;
      activeContextLabel = seedContext.label ?? null;
    }
  });

  async function sendMessage(ev: SubmitEvent) {
    ev.preventDefault();
    const text = draft.trim();
    if (!text || sending || turnInFlight) return;
    sending = true;
    chatError = null;
    pendingUserText = text;
    draft = "";
    turnInFlight = true;
    try {
      const res = await client.sendChatStream(
        {
          session_id: activeSessionId,
          steward: targetSteward,
          project: selectedScope,
          text,
        },
        (ev) => {
          appendEvents([ev]);
          if (ev.kind === "turnEnd" || ev.kind === "refusal") {
            turnInFlight = false;
          }
        },
      );
      if (res && (res.mode === "new" || !streamSource)) {
        setTimeout(() => openStream(activeSessionId, lastSeq), 120);
      }
      if (!res) {
        turnInFlight = false;
      }
      void pollChatOnce(activeSessionId);
      await onSessionsRefresh();
    } catch (err) {
      pendingUserText = null;
      turnInFlight = false;
      draft = text;
      chatError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      sending = false;
    }
  }

  $effect(() => {
    if (!turnInFlight && !voiceLive) {
      stopPoll();
      return;
    }
    const sessionId = activeSessionId;
    stopPoll();
    pollTimer = setInterval(() => {
      void pollChatOnce(sessionId);
    }, 1500);
    return () => stopPoll();
  });

  $effect(() => {
    const scope = selectedScope;
    const sessionId = activeSessionId;
    void refreshPresenceOnce(scope, sessionId);
    stopPresencePoll();
    presenceTimer = setInterval(() => {
      void refreshPresenceOnce(scope, sessionId);
    }, 5000);
    return () => stopPresencePoll();
  });

  $effect(() => {
    return () => {
      closeStream();
      stopPoll();
      stopPresencePoll();
    };
  });
</script>

<div class="chat-layout">
  <aside class="panel chat-sessions" aria-label="Chat sessions">
    <div class="row-between">
      <h2>Sessions</h2>
      <button type="button" class="btn-sm" onclick={startNewSession}>New</button>
    </div>

    {#if !sessions}
      <p class="muted">Loading sessions…</p>
    {:else if sessions.length === 0}
      <p class="muted">No saved sessions yet.</p>
    {:else}
      <ul class="session-list">
        {#each sessions as s (s.session_id)}
          <li>
            <button
              type="button"
              class="session-btn"
              class:active={s.session_id === activeSessionId}
              onclick={() => selectSession(s)}
            >
              <div class="row-between">
                <span class="session-title">{s.title || s.steward || `steward:${s.project ?? activeScope}`}</span>
                {#if s.in_flight}
                  <span class="badge running">running</span>
                {:else}
                  <span class="badge">{s.message_count}</span>
                {/if}
              </div>
              <div class="muted session-meta">
                <span class="mono">{s.project ?? normalizeScope(s.steward, activeScope)}</span>
                <span>· {s.title ? (s.steward ?? s.session_id) : s.session_id}</span>
              </div>
            </button>
          </li>
        {/each}
      </ul>
    {/if}
  </aside>

  <section class="panel chat-main" aria-label="Steward chat">
    <div class="panel-head">
      <div>
        <h2>{sessions?.find((s) => s.session_id === activeSessionId)?.title || "Steward Chat"}</h2>
        <p class="muted mono">{activeSessionId}</p>
        {#if activeContextLabel}
          <span class="badge running">Context: {activeContextLabel}</span>
        {/if}
      </div>
      <div class="filters">
        <VoiceCallDrawer
          {client}
          profile="steward"
          project={selectedScope}
          sessionId={activeSessionId}
          onSessionStarted={(sid) => {
            if (sid && sid !== activeSessionId) activeSessionId = sid;
            openStream(activeSessionId, lastSeq);
            void onSessionsRefresh();
          }}
          onCallStateChange={(st) => {
            voiceLive = st === "live" || st === "connecting";
            if (st === "live") {
              openStream(activeSessionId, lastSeq);
            } else if (st === "ended") {
              void pollChatOnce(activeSessionId);
              void onSessionsRefresh();
            }
          }}
        />
        <label class="filter-field">
          <span>Scope</span>
          <select bind:value={selectedScope} disabled={events.length > 0 || turnInFlight}>
            {#each effectiveScopes as s (s.slug)}
              <option value={s.slug}>{s.label}</option>
            {/each}
          </select>
        </label>
      </div>
    </div>

    <ContextMeter
      promptTokens={usageSummary.prompt_tokens}
      cachedTokens={usageSummary.cached_tokens}
      outputTokens={usageSummary.output_tokens}
      spentPico={usageSummary.spent_pico}
      cacheShareMillionths={usageSummary.cache_share_millionths}
    />

    {#if chatError}
      <div class="banner-error" role="alert">{chatError}</div>
    {/if}

    {#if presenceSessions.length > 0 || blackboardEntries.length > 0 || presenceError}
      <section class="companion-presence" aria-label="Live companion presence and blackboard">
        <div class="row-between">
          <div class="presence-badges">
            <span class="badge insight">Presence</span>
            {#each presenceSessions as ps (ps.presence_id)}
              <span
                class="badge {presenceStatusClass(ps.status)}"
                title={ps.summary || `${ps.actor_key} (${ps.mode} · ${ps.channel})`}
              >
                {ps.actor_key} · {ps.mode} · {ps.status}{ps.summary ? ` — ${ps.summary}` : ""}
              </span>
            {/each}
          </div>
          {#if blackboardEntries.length > 0}
            <span class="badge mono">{blackboardEntries.length} blackboard</span>
          {/if}
        </div>
        {#if presenceError}
          <p class="muted presence-note">{presenceError}</p>
        {/if}
        {#if blackboardEntries.length > 0}
          <ul class="blackboard-list">
            {#each blackboardEntries as entry (entry.entry_id)}
              <li class="blackboard-item">
                <span class="badge {blackboardKindClass(entry.kind)}">{entry.kind}</span>
                <span class="mono blackboard-key">{entry.scope_key}/{entry.entry_key}</span>
                <span class="blackboard-summary">{entry.summary || JSON.stringify(entry.value)}</span>
                <span class="muted mono">v{entry.version} · {entry.author}</span>
              </li>
            {/each}
          </ul>
        {/if}
      </section>
    {/if}

    <Conversation
      itemCount={turns.length + (pendingUserText ? 1 : 0)}
      scrollKey={`${lastSeq}:${pendingUserText ?? ""}`}
      emptyTitle="Start a steward conversation"
      emptyDescription="Choose a scope, then ask questions or direct work with its steward."
    >
      {#each turns as t (t.turn)}
        {#if t.userText !== null}
          <Message role="user" content={t.userText} />
        {/if}

        {#each t.steps as step (step.seq)}
          {#if step.kind === "assistant"}
            <Message
              role="assistant"
              author={targetSteward}
              content={step.text}
            />
          {/if}
        {/each}

        {#if t.refusal}
          <div class="banner-error" role="alert">{t.refusal}</div>
        {/if}
      {/each}
      {#if pendingUserText}
        <Message role="user" content={pendingUserText} />
      {/if}
      {#if turnInFlight || sending}
        <div class="steward-status-line" role="status" aria-live="polite">
          <span class="steward-spinner" aria-hidden="true">
            <span class="steward-spinner-ping"></span>
            <span class="steward-spinner-ring"></span>
          </span>
          <span class="steward-status-text">{liveStatusLine}</span>
        </div>
      {/if}
    </Conversation>

    <form class="chat-composer" onsubmit={sendMessage}>
      <textarea
        rows="2"
        bind:value={draft}
        placeholder={turnInFlight ? "Turn in flight…" : "Ask the steward…"}
        disabled={sending || turnInFlight}
      ></textarea>
      <div class="row-between">
        <span class="muted">
          {#if turnInFlight}
            Steward working…
          {:else}
            Steward session · seq {lastSeq}
          {/if}
        </span>
        <button type="submit" disabled={sending || turnInFlight || !draft.trim()}>
          {sending ? "Sending…" : "Send"}
        </button>
      </div>
    </form>
  </section>
</div>

<style>
  .chat-layout {
    display: grid;
    grid-template-columns: 260px 1fr;
    gap: 16px;
    align-items: start;
    min-width: 0;
  }
  .session-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .session-btn {
    width: 100%;
    text-align: left;
    background: var(--lung-surface-muted);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 8px 10px;
    display: grid;
    gap: 4px;
    font-weight: 500;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .session-btn.active {
    border-color: var(--lung-accent);
  }
  .session-meta {
    font-size: 11px;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .chat-composer {
    display: grid;
    gap: 8px;
  }
  .chat-composer textarea {
    width: 100%;
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 8px 10px;
    font-family: inherit;
    font-size: 13px;
    resize: vertical;
  }
  @media (max-width: 920px) {
    .chat-layout {
      grid-template-columns: 1fr;
    }
    .session-list {
      max-height: 220px;
      overflow-y: auto;
    }
  }
  .steward-status-line {
    display: flex;
    align-items: center;
    gap: 10px;
    padding: 6px 4px;
    font-size: 13px;
    color: var(--lung-text-muted);
  }
  .steward-spinner {
    position: relative;
    display: inline-flex;
    align-items: center;
    justify-content: center;
    width: 16px;
    height: 16px;
    flex-shrink: 0;
  }
  .steward-spinner-ping {
    position: absolute;
    inset: 0;
    border-radius: 999px;
    background: var(--lung-semantic-progress);
    opacity: 0.35;
    animation: steward-ping 1.2s cubic-bezier(0, 0, 0.2, 1) infinite;
  }
  .steward-spinner-ring {
    position: relative;
    width: 10px;
    height: 10px;
    border-radius: 999px;
    border: 2px solid var(--lung-semantic-progress);
    border-top-color: transparent;
    animation: steward-spin 0.8s linear infinite;
  }
  .companion-presence {
    display: grid;
    gap: 8px;
    padding: 8px 10px;
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    min-width: 0;
  }
  .presence-badges {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 6px;
    min-width: 0;
  }
  .presence-note {
    margin: 0;
    font-size: 12px;
  }
  .blackboard-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 4px;
    min-width: 0;
  }
  .blackboard-item {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 6px;
    font-size: 12px;
    min-width: 0;
  }
  .blackboard-key {
    color: var(--lung-text-muted);
  }
  .blackboard-summary {
    flex: 1 1 180px;
    min-width: 0;
    overflow-wrap: break-word;
  }
  .steward-status-text {
    min-width: 0;
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  @keyframes steward-spin {
    to { transform: rotate(360deg); }
  }
  @keyframes steward-ping {
    75%, 100% { transform: scale(1.8); opacity: 0; }
  }
</style>
