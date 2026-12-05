<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    isConfirmationRequired,
    type ConfirmationChallenge,
    type SubmitItemPayload,
    type SubmitItemResult,
  } from "./gateway";
  import Confirmation from "./agent-elements/Confirmation.svelte";

  let {
    client,
    open,
    projects = [],
    defaultProject = "",
    onClose,
    onSubmitted,
  }: {
    client: GatewayClient;
    open: boolean;
    projects?: { slug: string; label?: string }[];
    defaultProject?: string;
    onClose: () => void;
    onSubmitted?: (res: SubmitItemResult) => Promise<void> | void;
  } = $props();

  const SAFE_IDENT_RE = /^[A-Za-z0-9._:-]+$/;

  let project = $state("");
  let intent = $state("");
  let doneWhen = $state("");
  let files = $state("");
  let keys = $state("");
  let dependsOn = $state("");
  let profile = $state("");
  let to = $state("");
  let priority = $state("");
  let thread = $state("");
  let showAdvanced = $state(false);

  let saving = $state(false);
  let formError = $state<string | null>(null);
  let pendingConfirmation = $state<{
    challenge: ConfirmationChallenge;
    payload: SubmitItemPayload;
  } | null>(null);

  $effect(() => {
    if (open) {
      formError = null;
      pendingConfirmation = null;
      if (!project) {
        project = defaultProject || projects[0]?.slug || "";
      }
    }
  });

  function resetForm() {
    project = defaultProject || projects[0]?.slug || "";
    intent = "";
    doneWhen = "";
    files = "";
    keys = "";
    dependsOn = "";
    profile = "";
    to = "";
    priority = "";
    thread = "";
    showAdvanced = false;
    formError = null;
    pendingConfirmation = null;
  }

  function handleClose() {
    if (saving) return;
    formError = null;
    onClose();
  }

  function splitCsv(raw: string): string[] {
    return raw
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean);
  }

  async function handleSubmit(e: SubmitEvent) {
    e.preventDefault();
    const proj = project.trim();
    if (!proj || !SAFE_IDENT_RE.test(proj)) {
      formError = "Project slug is required (use [A-Za-z0-9._:-]+).";
      return;
    }
    const intentVal = intent.trim();
    if (!intentVal) {
      formError = "Intent is required.";
      return;
    }
    const doneWhenVal = doneWhen.trim();
    if (!doneWhenVal) {
      formError = "Done-when verification criteria are required.";
      return;
    }
    const profileVal = profile.trim();
    const toVal = to.trim();
    if (profileVal && toVal) {
      formError = "Profile and Target Steward (to) cannot both be set.";
      return;
    }
    if (toVal && !SAFE_IDENT_RE.test(toVal)) {
      formError = "Target Steward (to) must use [A-Za-z0-9._:-]+.";
      return;
    }

    let priorityNum: number | undefined;
    const prioRaw = priority.trim();
    if (prioRaw) {
      const parsed = Number(prioRaw);
      if (!Number.isInteger(parsed) || parsed < 0) {
        formError = "Priority must be a non-negative integer.";
        return;
      }
      priorityNum = parsed;
    }

    const payload: SubmitItemPayload = {
      project: proj,
      intent: intentVal,
      done_when: doneWhenVal,
      queue: "pool",
    };

    const filesList = splitCsv(files);
    if (filesList.length > 0) payload.files = filesList;
    const keysList = splitCsv(keys);
    if (keysList.length > 0) payload.keys = keysList;
    const depsList = splitCsv(dependsOn);
    if (depsList.length > 0) payload.depends_on = depsList;
    if (profileVal) payload.profile = profileVal;
    if (toVal) payload.to = toVal;
    if (priorityNum !== undefined) payload.priority = priorityNum;
    const threadVal = thread.trim();
    if (threadVal) payload.thread = threadVal;

    saving = true;
    formError = null;
    pendingConfirmation = null;
    try {
      const res = await client.submitItem(payload);
      resetForm();
      if (onSubmitted) await onSubmitted(res);
    } catch (err) {
      if (isConfirmationRequired(err)) {
        pendingConfirmation = { challenge: err.confirmation, payload };
      } else {
        formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
      }
    } finally {
      saving = false;
    }
  }

  function decodeSubmitResult(raw: unknown, fallback: SubmitItemPayload): SubmitItemResult {
    const obj = typeof raw === "object" && raw !== null && !Array.isArray(raw) ? (raw as Record<string, unknown>) : {};
    return {
      ok: obj.ok === undefined ? true : Boolean(obj.ok),
      accepted: obj.accepted === undefined ? true : Boolean(obj.accepted),
      status: typeof obj.status === "string" ? obj.status : "queued",
      id: typeof obj.id === "string" ? obj.id : "",
      queue: typeof obj.queue === "string" ? obj.queue : (fallback.queue ?? "pool"),
      project: typeof obj.project === "string" ? obj.project : fallback.project,
      message_id: typeof obj.message_id === "number" ? obj.message_id : null,
      idempotency_key: typeof obj.idempotency_key === "string" ? obj.idempotency_key : null,
    };
  }

  async function handleApproveConfirmation() {
    if (!pendingConfirmation || saving) return;
    const current = pendingConfirmation;
    saving = true;
    formError = null;
    try {
      const approved = await client.approveConfirmation({
        confirmation_id: current.challenge.confirmation_id,
        approved: true,
        nonce: current.challenge.nonce,
      });
      const res = decodeSubmitResult(approved.result ?? approved, current.payload);
      resetForm();
      if (onSubmitted) await onSubmitted(res);
    } catch (err) {
      formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      saving = false;
    }
  }

  async function handleRejectConfirmation() {
    if (!pendingConfirmation || saving) return;
    const current = pendingConfirmation;
    saving = true;
    formError = null;
    try {
      await client.approveConfirmation({
        confirmation_id: current.challenge.confirmation_id,
        approved: false,
        nonce: current.challenge.nonce,
      });
    } catch {
      // Dismiss locally even if the challenge already expired.
    } finally {
      pendingConfirmation = null;
      saving = false;
    }
  }
</script>

{#if open}
  <div class="modal-backdrop" role="dialog" aria-modal="true" aria-label="Submit Work">
    <form class="modal-card" onsubmit={handleSubmit}>
      <div class="panel-head">
        <div>
          <h3>Submit Work</h3>
          <p class="muted">Enqueue a new work item to the pool queue via <code>/v1/commands/submit</code>.</p>
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={handleClose} disabled={saving} aria-label="Close">Close</button>
      </div>

      {#if formError}
        <div class="banner-error" role="alert">{formError}</div>
      {/if}

      {#if pendingConfirmation}
        <Confirmation
          title="Confirm work submission"
          summary={pendingConfirmation.challenge.summary}
          project={pendingConfirmation.payload.project}
          intent={pendingConfirmation.payload.intent}
          doneWhen={pendingConfirmation.payload.done_when}
          status="pending"
          busy={saving}
          onApprove={handleApproveConfirmation}
          onReject={handleRejectConfirmation}
        />
      {/if}

      <div class="section-block">
        <div class="section-label">1. Target &amp; Intent</div>
        <label class="field">
          <span>Project</span>
          {#if projects.length > 0}
            <select class="mono" bind:value={project} disabled={saving} required>
              {#each projects as p (p.slug)}
                <option value={p.slug}>{p.label ? `${p.label} (${p.slug})` : p.slug}</option>
              {/each}
            </select>
          {:else}
            <input type="text" class="mono" bind:value={project} placeholder="e.g. lung" disabled={saving} required />
          {/if}
        </label>

        <label class="field">
          <span>Intent</span>
          <textarea
            rows="3"
            bind:value={intent}
            placeholder="First line becomes the work-item title; add full task instructions below…"
            disabled={saving}
            required
          ></textarea>
        </label>

        <label class="field">
          <span>Done When</span>
          <input
            type="text"
            bind:value={doneWhen}
            placeholder="e.g. implemented cleanly, zero warnings, Tier 1 green"
            disabled={saving}
            required
          />
        </label>
      </div>

      <div class="section-block">
        <div class="row-between">
          <div class="section-label">2. Scope &amp; Routing</div>
          <button
            type="button"
            class="btn-ghost btn-sm"
            onclick={() => (showAdvanced = !showAdvanced)}
            disabled={saving}
          >
            {showAdvanced ? "Hide Routing" : "Routing & Priority"}
          </button>
        </div>

        <label class="field">
          <span>Files (comma-separated, optional)</span>
          <input
            type="text"
            class="mono"
            bind:value={files}
            placeholder="e.g. ui/src/lib/SubmitWorkModal.svelte, ui/src/lib/index.ts"
            disabled={saving}
          />
        </label>

        <div class="field-row">
          <label class="field">
            <span>Profile (optional)</span>
            <input
              type="text"
              class="mono"
              bind:value={profile}
              placeholder="e.g. everyday"
              disabled={saving || Boolean(to.trim())}
            />
          </label>
          <label class="field">
            <span>Target Steward / Identity (optional)</span>
            <input
              type="text"
              class="mono"
              bind:value={to}
              placeholder="e.g. steward-slug"
              disabled={saving || Boolean(profile.trim())}
            />
          </label>
        </div>

        {#if showAdvanced}
          <div class="field-row">
            <label class="field">
              <span>Keys (comma-separated, optional)</span>
              <input type="text" class="mono" bind:value={keys} placeholder="e.g. ui, i14" disabled={saving} />
            </label>
            <label class="field">
              <span>Depends On (comma-separated, optional)</span>
              <input type="text" class="mono" bind:value={dependsOn} placeholder="e.g. item-id-1" disabled={saving} />
            </label>
          </div>
          <div class="field-row">
            <label class="field">
              <span>Priority (non-negative integer, optional)</span>
              <input type="number" min="0" step="1" class="mono" bind:value={priority} placeholder="0" disabled={saving} />
            </label>
            <label class="field">
              <span>Thread (optional)</span>
              <input type="text" class="mono" bind:value={thread} placeholder="e.g. thread-ref" disabled={saving} />
            </label>
          </div>
        {/if}
      </div>

      <div class="modal-actions">
        <button type="button" class="btn-ghost" onclick={handleClose} disabled={saving}>Cancel</button>
        <button type="submit" disabled={saving || Boolean(pendingConfirmation)}>
          {saving ? "Submitting…" : "Submit Work"}
        </button>
      </div>
    </form>
  </div>
{/if}

<style>
  .modal-backdrop {
    position: fixed;
    inset: 0;
    background: var(--lung-backdrop);
    display: grid;
    place-items: center;
    padding: 20px;
    z-index: 60;
    overflow-y: auto;
  }
  .modal-card {
    width: min(640px, 100%);
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    padding: 20px 22px;
    display: grid;
    gap: 16px;
    max-height: 92vh;
    overflow-y: auto;
  }
  .section-block {
    display: grid;
    gap: 10px;
    padding-top: 8px;
    border-top: 1px solid var(--lung-border);
  }
  .section-label {
    font-size: 11px;
    font-weight: 650;
    text-transform: uppercase;
    letter-spacing: 0.05em;
    color: var(--lung-text-muted);
  }
  .field {
    display: grid;
    gap: 5px;
    font-size: 12px;
    font-weight: 600;
    color: var(--lung-text-muted);
    min-width: 0;
  }
  .field-row {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 12px;
  }
  textarea {
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 7px 10px;
    font-family: inherit;
    font-size: 13px;
    resize: vertical;
  }
  .modal-actions {
    display: flex;
    justify-content: flex-end;
    gap: 8px;
    padding-top: 4px;
  }
  @media (max-width: 640px) {
    .field-row {
      grid-template-columns: 1fr;
    }
  }
</style>
