<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    type AnswerAskResult,
    type AskDetailData,
    type AskDetailOption,
    type AttachmentRow,
  } from "./gateway";
  import Confirmation from "./agent-elements/Confirmation.svelte";
  import Markdown from "./Markdown.svelte";

  let {
    client,
    askId,
    summary = null,
    embedded = false,
    onClose,
    onAnswered,
    onAskSteward,
  }: {
    client: GatewayClient;
    askId: string | null;
    summary?: { id: string; title: string; reason_code: string; priority_rank?: number } | null;
    /** Render inline as a full-page card (e.g. /asks/[id]) instead of a modal overlay drawer. */
    embedded?: boolean;
    onClose?: () => void;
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
  let attachments = $state.raw<AttachmentRow[]>([]);
  let uploading = $state(false);
  let deletingId = $state<string | null>(null);
  let uploadError = $state<string | null>(null);
  let secretOpen = $state(false);
  let secretName = $state("");
  let secretValue = $state("");
  let depositing = $state(false);
  let secretError = $state<string | null>(null);
  let depositedRef = $state<string | null>(null);

  async function handleDepositSecret() {
    if (!secretName.trim() || !secretValue) return;
    depositing = true;
    secretError = null;
    try {
      const res = await client.depositSecret({
        secret_name: secretName.trim(),
        secret_value: secretValue,
        ask_id: askId ?? undefined,
      });
      depositedRef = res.secret_ref;
      secretValue = "";
      secretOpen = false;
      const refNote = `Stored write-only secret ref: ${res.secret_ref}`;
      note = note.trim() ? `${note.trim()} | ${refNote}` : refNote;
    } catch (err) {
      secretError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      depositing = false;
    }
  }

  function formatBytes(n: number): string {
    if (n < 1024) return `${n} B`;
    if (n < 1024 * 1024) return `${(n / 1024).toFixed(1)} KB`;
    return `${(n / (1024 * 1024)).toFixed(1)} MB`;
  }

  async function handleFileSelect(event: Event) {
    const input = event.currentTarget as HTMLInputElement;
    const files = input.files;
    if (!askId || !files || files.length === 0) return;
    uploading = true;
    uploadError = null;
    try {
      for (const f of Array.from(files)) {
        const added = await client.uploadAttachment(f, askId);
        attachments = [added, ...attachments];
      }
      input.value = "";
    } catch (err) {
      uploadError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      uploading = false;
    }
  }

  async function handleDeleteAttachment(att: AttachmentRow) {
    deletingId = att.attachment_id;
    uploadError = null;
    try {
      await client.deleteAttachment(att.attachment_id);
      attachments = attachments.filter((a) => a.attachment_id !== att.attachment_id);
    } catch (err) {
      uploadError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      deletingId = null;
    }
  }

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
    attachments = [];
    uploadError = null;
    client.listAttachments(id).then((list) => {
      if (!cancelled) attachments = list;
    }).catch(() => {});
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
    const lines: string[] = [
      `Help me evaluate decision ${askId} (${detail?.reason_code ?? summary?.reason_code ?? "ask"}, status: ${detail?.status ?? "open"}):`,
      `Question: ${q}`,
    ];
    if (detail?.why_yours) lines.push(`Why yours: ${detail.why_yours}`);
    if (detail?.worst_consequence && Object.keys(detail.worst_consequence).length > 0) {
      lines.push(`Worst consequence: ${JSON.stringify(detail.worst_consequence)}`);
    }
    if (detail?.options && detail.options.length > 0) {
      lines.push(`Options: ${detail.options.map((o) => `${o.id} (${o.label})`).join("; ")}`);
    }
    if (detail?.evidence_refs && Object.keys(detail.evidence_refs).length > 0) {
      lines.push(`Evidence refs: ${JSON.stringify(detail.evidence_refs)}`);
    }
    onAskSteward({
      project: proj,
      label: `Decision · ${q.slice(0, 42)}`,
      prompt: lines.join("\n"),
    });
  }
</script>

{#if askId}
  <div
    class={embedded ? "decision-embedded-wrap" : "drawer-backdrop"}
    role={embedded ? undefined : "dialog"}
    aria-modal={embedded ? undefined : "true"}
    aria-label="Decision details"
  >
    <div class={embedded ? "panel decision-embedded" : "drawer"}>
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
        {#if !embedded && onClose}
          <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
        {/if}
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
            <span class="muted">Note or custom answer (recorded verbatim — attach to a preset option below, or submit on its own)</span>
            <textarea
              rows="4"
              placeholder="Add rationale, constraints, interim guidance, or your own answer…"
              bind:value={note}
              disabled={submitting}
            ></textarea>
          </label>

          <div class="attach-box">
            <div class="row-between">
              <span class="muted">Attachments ({attachments.length}) · private R2 storage (accessible to operators, stewards &amp; workers)</span>
              <label class="btn-ghost btn-sm attach-trigger">
                {uploading ? "Uploading…" : "+ Attach file"}
                <input
                  type="file"
                  multiple
                  onchange={handleFileSelect}
                  disabled={uploading || submitting}
                  style="display:none"
                />
              </label>
            </div>
            {#if uploadError}
              <div class="banner-error" role="alert">{uploadError}</div>
            {/if}
            {#if attachments.length > 0}
              <ul class="attach-list">
                {#each attachments as att (att.attachment_id)}
                  <li class="attach-row">
                    <a
                      href={client.attachmentDownloadUrl(att.attachment_id)}
                      target="_blank"
                      rel="noopener noreferrer"
                      class="mono"
                    >{att.filename}</a>
                    <span class="attach-meta">
                      <span class="muted mono">{formatBytes(att.byte_size)}</span>
                      <button
                        type="button"
                        class="btn-ghost btn-sm attach-remove"
                        onclick={() => handleDeleteAttachment(att)}
                        disabled={deletingId === att.attachment_id || submitting}
                        aria-label={`Remove ${att.filename}`}
                      >{deletingId === att.attachment_id ? "Removing…" : "Remove"}</button>
                    </span>
                  </li>
                {/each}
              </ul>
            {/if}
          </div>

          <div class="attach-box">
            <div class="row-between">
              <span class="muted">
                {#if depositedRef}
                  Secret stored write-only: <code class="mono">{depositedRef}</code>
                {:else}
                  Need to supply a credential/key? Never paste secrets in the note.
                {/if}
              </span>
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => { secretError = null; secretOpen = !secretOpen; }}
                disabled={depositing || submitting}
              >{secretOpen ? "Cancel" : "Deposit secret"}</button>
            </div>
            {#if secretError}
              <div class="banner-error" role="alert">{secretError}</div>
            {/if}
            {#if secretOpen}
              <div class="secret-form">
                <input
                  type="text"
                  placeholder="Secret name (e.g. wasde_readonly_db_url)"
                  bind:value={secretName}
                  disabled={depositing}
                />
                <input
                  type="password"
                  placeholder="Secret value (write-only; never echoed or logged)"
                  bind:value={secretValue}
                  disabled={depositing}
                />
                <button
                  type="button"
                  class="btn-sm"
                  onclick={handleDepositSecret}
                  disabled={depositing || !secretName.trim() || !secretValue}
                >{depositing ? "Storing…" : "Store securely (write-only)"}</button>
              </div>
            {/if}
          </div>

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
              <button
                type="button"
                class="btn-ghost option-btn custom-answer-btn"
                disabled={submitting || !note.trim()}
                onclick={() => submitChoice({ id: "custom", label: "Submit written answer" })}
              >
                <span>Submit written answer (other / custom guidance)</span>
                <span class="badge">{note.trim() ? "ready" : "enter note above"}</span>
              </button>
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
  .note-field textarea {
    width: 100%;
    min-height: 88px;
    resize: vertical;
    font: inherit;
    font-size: 13px;
    line-height: 1.45;
    padding: 8px 10px;
    border: 1px solid var(--lung-border-strong);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-bg);
    color: var(--lung-text);
  }
  .custom-answer-btn {
    border-style: dashed;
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
  .attach-box {
    display: grid;
    gap: 6px;
    padding: 8px 10px;
    border: 1px dashed var(--lung-border-strong);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-bg);
    font-size: 12px;
  }
  .attach-trigger {
    cursor: pointer;
    flex-shrink: 0;
  }
  .attach-list {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 4px;
  }
  .attach-row {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
  }
  .attach-row a {
    color: var(--lung-text);
    text-decoration: underline;
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
  }
  .attach-meta {
    display: inline-flex;
    align-items: center;
    gap: 8px;
    flex-shrink: 0;
  }
  .attach-remove {
    padding: 2px 7px;
    font-size: 11px;
    color: var(--lung-status-err);
  }
  .secret-form {
    display: grid;
    gap: 6px;
    margin-top: 4px;
  }
  .decision-embedded-wrap {
    width: 100%;
  }
  .decision-embedded {
    width: 100%;
    display: grid;
    gap: 14px;
  }
</style>
