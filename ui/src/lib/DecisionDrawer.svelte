<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type AnswerAskResult,
    type AskDetailData,
    type AskDetailOption,
  } from "./gateway";
  import Confirmation from "./agent-elements/Confirmation.svelte";
  import Markdown from "./Markdown.svelte";

  let {
    client,
    askId,
    summary = null,
    onClose,
    onAnswered,
    onAskSteward,
  }: {
    client: GatewayClient;
    askId: string | null;
    summary?: { id: string; title: string; reason_code: string; priority_rank?: number } | null;
    onClose: () => void;
    onAnswered?: (res: AnswerAskResult) => Promise<void> | void;
    onAskSteward?: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let detail = $state.raw<AskDetailData | null>(null);
  let loading = $state(false);
  let loadError = $state<string | null>(null);
  let note = $state("");
  let submitting = $state(false);
  let submitError = $state<string | null>(null);
  let answeredResult = $state<AnswerAskResult | null>(null);
  let pendingConfirmOption = $state<AskDetailOption | null>(null);

  const options = $derived.by((): AskDetailOption[] => {
    if (detail && detail.options.length > 0) return detail.options;
    return [
      { id: "approve", label: "Approve", recommended: true },
      { id: "decline", label: "Decline" },
    ];
  });

  const consequenceEntries = $derived.by((): Array<[string, string]> => {
    if (!detail) return [];
    return Object.entries(detail.worst_consequence).map(([k, v]) => [
      k,
      typeof v === "string" ? v : JSON.stringify(v),
    ]);
  });

  const evidenceEntries = $derived.by((): Array<[string, string]> => {
    if (!detail) return [];
    return Object.entries(detail.evidence_refs).map(([k, v]) => [
      k,
      typeof v === "string" ? v : JSON.stringify(v),
    ]);
  });

  $effect(() => {
    const id = askId;
    detail = null;
    loadError = null;
    submitError = null;
    answeredResult = null;
    pendingConfirmOption = null;
    note = "";
    if (!id) return;

    let cancelled = false;
    loading = true;
    client
      .askDetail(id)
      .then((res) => {
        if (!cancelled) detail = res.data;
      })
      .catch((err) => {
        if (!cancelled) {
          loadError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
        }
      })
      .finally(() => {
        if (!cancelled) loading = false;
      });
    return () => {
      cancelled = true;
    };
  });

  async function submitChoice(opt: AskDetailOption) {
    if (!askId || submitting) return;
    if (detail?.floored && !pendingConfirmOption) {
      pendingConfirmOption = opt;
      return;
    }
    submitting = true;
    submitError = null;
    try {
      const res = await client.answerAsk({
        ask_id: askId,
        choice: opt.id,
        note: note.trim() || undefined,
      });
      answeredResult = res;
      pendingConfirmOption = null;
      if (detail) {
        detail = { ...detail, status: "answered", stage: "authorized", version: res.version };
      }
      if (onAnswered) await onAnswered(res);
    } catch (err) {
      submitError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      submitting = false;
    }
  }

  function handleAskSteward() {
    if (!onAskSteward || !askId) return;
    const q = detail?.question ?? summary?.title ?? askId;
    const proj =
      detail && typeof detail.evidence_refs.project === "string"
        ? detail.evidence_refs.project
        : null;
    onAskSteward({
      project: proj,
      label: `Decision ${askId}`,
      prompt: `Help me evaluate open decision ${askId} (${detail?.reason_code ?? summary?.reason_code ?? "ask"}): "${q}"`,
    });
  }
</script>

{#if askId}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Decision details">
    <div class="drawer">
      <div class="panel-head">
        <div>
          <div class="badge-row">
            <span class="badge warn">{detail?.reason_code ?? summary?.reason_code ?? "open ask"}</span>
            {#if detail?.floored}
              <span class="badge blocked">floored</span>
            {/if}
            <span class="badge">p{detail?.priority_rank ?? summary?.priority_rank ?? 0}</span>
            {#if detail}
              <span class="badge" class:ready={detail.status === "answered"}>{detail.status} · {detail.stage}</span>
            {/if}
          </div>
          <h3>{detail?.question ?? summary?.title ?? "Decision"}</h3>
          <div class="muted mono">{askId}</div>
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
      </div>

      {#if loading}
        <p class="muted">Loading decision context…</p>
      {:else if loadError}
        <div class="banner-error" role="alert">Could not load full ask details: {loadError}</div>
      {/if}

      {#if detail}
        <section class="drawer-section">
          <div class="section-label">Why this is yours</div>
          <Markdown text={detail.why_yours || "Requires accountable operator judgment."} class="section-body" />
        </section>

        {#if consequenceEntries.length > 0}
          <section class="drawer-section">
            <div class="section-label">What could go wrong</div>
            <dl class="detail-kv">
              {#each consequenceEntries as [k, v] (k)}
                <dt>{k}</dt>
                <dd><Markdown text={v} /></dd>
              {/each}
            </dl>
          </section>
        {/if}

        {#if evidenceEntries.length > 0}
          <section class="drawer-section">
            <div class="section-label">Context &amp; evidence</div>
            <dl class="detail-kv">
              {#each evidenceEntries as [k, v] (k)}
                <dt>{k}</dt>
                <dd class="mono">{v}</dd>
              {/each}
            </dl>
          </section>
        {/if}
      {/if}

      {#if submitError}
        <div class="banner-error" role="alert">{submitError}</div>
      {/if}

      {#if answeredResult}
        <section class="answered-box">
          <div class="badge ready">Authorized</div>
          <p>
            Recorded choice <code class="mono">{answeredResult.choice}</code>
            (status: <code>{answeredResult.status}</code>, stage: <code>{answeredResult.stage}</code>).
          </p>
        </section>
      {:else if !detail || detail.status === "open"}
        <section class="drawer-section">
          <div class="section-label">Your decision</div>

          <label class="note-field">
            <span class="muted">Optional note (recorded verbatim)</span>
            <input
              type="text"
              placeholder="Add rationale or constraint…"
              bind:value={note}
              disabled={submitting}
            />
          </label>

          {#if pendingConfirmOption}
            <Confirmation
              title="Confirm floored decision"
              summary={`This decision is floored (${detail?.reason_code ?? "policy floor"}). Submit "${pendingConfirmOption.label}"?`}
              status="pending"
              busy={submitting}
              onApprove={() => pendingConfirmOption && submitChoice(pendingConfirmOption)}
              onReject={() => (pendingConfirmOption = null)}
            />
          {:else}
            <div class="option-list">
              {#each options as opt (opt.id)}
                <button
                  type="button"
                  class={opt.recommended ? "option-btn primary" : "btn-ghost option-btn"}
                  disabled={submitting}
                  onclick={() => submitChoice(opt)}
                >
                  <span>{opt.label}</span>
                  {#if opt.recommended}
                    <span class="badge ready">recommended</span>
                  {/if}
                </button>
              {/each}
            </div>
          {/if}

          <p class="muted silence-note">
            {#if detail?.silence_default === "decline_and_park"}
              If you do not answer: the work is declined and parked.
            {:else}
              If you do not answer: nothing happens and the work waits.
            {/if}
          </p>
        </section>
      {/if}

      {#if onAskSteward}
        <div class="drawer-actions">
          <button type="button" class="btn-ghost btn-sm" onclick={handleAskSteward}>
            Ask Steward about this
          </button>
        </div>
      {/if}
    </div>
  </div>
{/if}

<style>
  .drawer-backdrop {
    position: fixed;
    inset: 0;
    background: var(--lung-backdrop);
    display: flex;
    justify-content: flex-end;
    z-index: 40;
  }
  .drawer {
    width: min(500px, 100%);
    height: 100%;
    overflow-y: auto;
    background: var(--lung-surface);
    border-left: 1px solid var(--lung-border);
    padding: 22px;
    display: grid;
    align-content: start;
    gap: 18px;
  }
  .drawer h3 {
    margin: 6px 0 4px;
    font-size: 16px;
    color: var(--lung-text);
  }
  .badge-row {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
    align-items: center;
  }
  .drawer-section {
    display: grid;
    gap: 8px;
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
  }
  .section-label {
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--lung-text-muted);
  }
  .section-body {
    margin: 0;
    font-size: 13px;
    line-height: 1.5;
  }
  .detail-kv {
    display: grid;
    grid-template-columns: 120px 1fr;
    gap: 8px 12px;
    margin: 0;
    font-size: 13px;
    min-width: 0;
  }
  .detail-kv dt {
    color: var(--lung-text-muted);
  }
  .detail-kv dd {
    margin: 0;
    min-width: 0;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .note-field {
    display: grid;
    gap: 6px;
    font-size: 12px;
  }
  .option-list {
    display: grid;
    gap: 8px;
  }
  .option-btn {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    width: 100%;
    text-align: left;
    padding: 9px 12px;
  }
  .silence-note {
    margin: 0;
    font-size: 12px;
  }
  .answered-box {
    background: var(--lung-status-ok-bg);
    border: 1px solid var(--lung-status-ok);
    border-radius: 6px;
    padding: 12px;
    display: grid;
    gap: 6px;
  }
  .answered-box p {
    margin: 0;
    font-size: 13px;
  }
  .drawer-actions {
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
    display: flex;
    justify-content: flex-end;
  }
</style>
