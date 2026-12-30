<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    isConfirmationRequired,
    type ConfirmationChallenge,
    type FlightTimelineTone,
    type FlightViewData,
    type ItemDetailData,
    type OversightWorkUnit,
    type ResubmitPayload,
  } from "./gateway";
  import Confirmation from "./agent-elements/Confirmation.svelte";
  import Markdown from "./Markdown.svelte";
  import WorkerTailViewer from "./WorkerTailViewer.svelte";
  import { fullTaskTitle, taskPromptBody } from "./taskTitle";

  let {
    client,
    itemId = null,
    workUnit = null,
    cancellingId = null,
    onClose,
    onCancel,
    onMutated,
    onSelectIncident,
    onSelectProject,
    onSelectInitiative,
    onAskSteward,
  }: {
    client: GatewayClient;
    itemId?: string | null;
    workUnit?: OversightWorkUnit | null;
    cancellingId?: string | null;
    onClose: () => void;
    onCancel?: (id: string) => Promise<void>;
    onMutated?: () => Promise<void> | void;
    onSelectIncident?: (incidentId: string) => void;
    onSelectProject?: (projectSlug: string) => void;
    onSelectInitiative?: (initiativeSlug: string) => void;
    onAskSteward?: (ctx: { project?: string | null; prompt: string; label?: string }) => void;
  } = $props();

  let itemDetail = $state.raw<ItemDetailData | null>(null);
  let loading = $state(false);
  let loadError = $state<string | null>(null);
  let confirmCancel = $state(false);
  let tailOpen = $state(false);
  let mutating = $state(false);
  let actionError = $state<string | null>(null);
  let actionNotice = $state<string | null>(null);
  let steerOpen = $state(false);
  let steerText = $state("");
  let flightData = $state.raw<FlightViewData | null>(null);
  let flightLoading = $state(false);
  let flightError = $state<string | null>(null);
  let resubmitOpen = $state(false);
  let resubmitIntent = $state("");
  let resubmitDoneWhen = $state("");
  let resubmitFiles = $state("");
  let resubmitProfile = $state("");

  type PendingCommandConfirmation = {
    kind: "cancel" | "resubmit" | "retry" | "steer";
    itemId: string;
    challenge: ConfirmationChallenge;
    intent?: string | null;
    doneWhen?: string | null;
  };
  let pendingConfirmation = $state<PendingCommandConfirmation | null>(null);

  const RESUBMIT_STATUSES = new Set([
    "blocked",
    "needsClarification",
    "landed",
    "cancelled",
    "failed",
    "exhausted",
  ]);

  const activeItemId = $derived(itemId ?? workUnit?.item_id ?? null);
  const isOpen = $derived(Boolean(activeItemId));

  $effect(() => {
    const id = activeItemId;
    itemDetail = null;
    loadError = null;
    confirmCancel = false;
    tailOpen = false;
    mutating = false;
    actionError = null;
    actionNotice = null;
    steerOpen = false;
    steerText = "";
    flightData = null;
    flightLoading = false;
    flightError = null;
    resubmitOpen = false;
    resubmitIntent = "";
    resubmitDoneWhen = "";
    resubmitFiles = "";
    resubmitProfile = "";
    pendingConfirmation = null;
    if (!id) return;

    let cancelled = false;
    loading = true;
    flightLoading = true;
    client
      .itemDetail(id)
      .then((res) => {
        if (!cancelled) itemDetail = res.data;
      })
      .catch((err) => {
        if (!cancelled) {
          loadError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
        }
      })
      .finally(() => {
        if (!cancelled) loading = false;
      });
    client
      .flight(id)
      .then((res) => {
        if (!cancelled) flightData = res.data;
      })
      .catch((err) => {
        if (!cancelled) {
          flightError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
        }
      })
      .finally(() => {
        if (!cancelled) flightLoading = false;
      });
    return () => {
      cancelled = true;
    };
  });

  const canCancelItem = $derived(
    Boolean(
      onCancel &&
        itemDetail &&
        (itemDetail.item.status === "ready" ||
          itemDetail.item.status === "queued" ||
          itemDetail.item.status === "claimed" ||
          itemDetail.item.status === "running"),
    ),
  );

  const canRetryItem = $derived(
    Boolean(itemDetail && itemDetail.item.status === "blocked"),
  );

  const canSteerItem = $derived(
    Boolean(
      itemDetail &&
        (itemDetail.item.status === "claimed" || itemDetail.item.status === "running"),
    ),
  );

  const canResubmitItem = $derived(
    Boolean(itemDetail && RESUBMIT_STATUSES.has(itemDetail.item.status)),
  );

  function statusBadgeClass(status: string): string {
    if (status === "landed") return "ready";
    if (status === "claimed" || status === "running" || status === "planning") return "running";
    if (status === "blocked") return "blocked";
    return "warn";
  }

  function toneBadgeClass(tone: FlightTimelineTone): string {
    if (tone === "neutral") return "";
    return tone;
  }

  function formatFlightTime(at: number | null): string {
    if (at === null) return "—";
    return new Date(at * 1000).toLocaleTimeString();
  }

  async function refreshDetail(id: string) {
    const [detailRes, flightRes] = await Promise.all([
      client.itemDetail(id),
      client.flight(id).catch(() => null),
    ]);
    itemDetail = detailRes.data;
    if (flightRes) flightData = flightRes.data;
    await onMutated?.();
  }

  function confirmationTitle(kind: PendingCommandConfirmation["kind"]): string {
    if (kind === "cancel") return "Confirm cancel";
    if (kind === "resubmit") return "Confirm resubmit";
    if (kind === "retry") return "Confirm retry";
    return "Confirm steer";
  }

  async function handleConfirmCancel() {
    if (!onCancel || !itemDetail || mutating) return;
    const id = itemDetail.item.id;
    mutating = true;
    actionError = null;
    actionNotice = null;
    try {
      await client.cancelItem(id);
      confirmCancel = false;
      await onMutated?.();
      onClose();
    } catch (err) {
      if (isConfirmationRequired(err)) {
        pendingConfirmation = {
          kind: "cancel",
          itemId: id,
          challenge: err.confirmation,
          intent: itemDetail.item.title,
        };
      } else {
        actionError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
      }
    } finally {
      mutating = false;
    }
  }

  async function handleRetry() {
    if (!itemDetail || mutating) return;
    const id = itemDetail.item.id;
    mutating = true;
    actionError = null;
    actionNotice = null;
    try {
      const res = await client.retryItem(id);
      actionNotice = `Retry queued (${res.retry_id}).`;
      await refreshDetail(id);
    } catch (err) {
      if (isConfirmationRequired(err)) {
        pendingConfirmation = {
          kind: "retry",
          itemId: id,
          challenge: err.confirmation,
          intent: itemDetail.item.title,
        };
      } else {
        actionError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
      }
    } finally {
      mutating = false;
    }
  }

  async function handleSteerSubmit() {
    if (!itemDetail || mutating) return;
    const text = steerText.trim();
    if (!text) return;
    const id = itemDetail.item.id;
    mutating = true;
    actionError = null;
    actionNotice = null;
    try {
      const res = await client.steerItem(id, text);
      steerText = "";
      steerOpen = false;
      actionNotice = `Steer sent (${res.steer_id}).`;
      await refreshDetail(id);
    } catch (err) {
      if (isConfirmationRequired(err)) {
        pendingConfirmation = {
          kind: "steer",
          itemId: id,
          challenge: err.confirmation,
          intent: text,
        };
      } else {
        actionError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
      }
    } finally {
      mutating = false;
    }
  }

  function openResubmitForm() {
    if (!itemDetail) return;
    resubmitIntent = (itemDetail.item.prompt ?? itemDetail.item.intent ?? itemDetail.item.title ?? "").trim();
    resubmitFiles = itemDetail.item.files.join(", ");
    resubmitDoneWhen = "";
    resubmitProfile = "";
    resubmitOpen = true;
    actionError = null;
  }

  async function handleResubmitSubmit() {
    if (!itemDetail || mutating) return;
    const id = itemDetail.item.id;
    const payload: ResubmitPayload = {};
    const intentVal = resubmitIntent.trim();
    if (intentVal) payload.intent = intentVal;
    const doneWhenVal = resubmitDoneWhen.trim();
    if (doneWhenVal) payload.done_when = doneWhenVal;
    const filesVal = resubmitFiles
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean);
    if (filesVal.length > 0) payload.files = filesVal;
    const profileVal = resubmitProfile.trim();
    if (profileVal) payload.profile = profileVal;

    mutating = true;
    actionError = null;
    actionNotice = null;
    try {
      const res = await client.resubmitItem(id, payload);
      resubmitOpen = false;
      actionNotice = `Resubmitted as ${res.resubmit_id} (supersedes ${res.supersedes}).`;
      await refreshDetail(id);
    } catch (err) {
      if (isConfirmationRequired(err)) {
        pendingConfirmation = {
          kind: "resubmit",
          itemId: id,
          challenge: err.confirmation,
          intent: payload.intent ?? itemDetail.item.title,
          doneWhen: payload.done_when ?? null,
        };
      } else {
        actionError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
      }
    } finally {
      mutating = false;
    }
  }

  async function handleApproveConfirmation() {
    if (!pendingConfirmation || mutating) return;
    const current = pendingConfirmation;
    mutating = true;
    actionError = null;
    actionNotice = null;
    try {
      await client.approveConfirmation({
        confirmation_id: current.challenge.confirmation_id,
        approved: true,
        nonce: current.challenge.nonce,
      });
      pendingConfirmation = null;
      if (current.kind === "cancel") {
        confirmCancel = false;
        await onMutated?.();
        onClose();
        return;
      }
      if (current.kind === "resubmit") {
        resubmitOpen = false;
        actionNotice = "Resubmit confirmed and queued.";
      } else if (current.kind === "retry") {
        actionNotice = "Retry confirmed and queued.";
      } else {
        steerText = "";
        steerOpen = false;
        actionNotice = "Steer confirmed and sent.";
      }
      await refreshDetail(current.itemId);
    } catch (err) {
      actionError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      mutating = false;
    }
  }

  async function handleRejectConfirmation() {
    if (!pendingConfirmation || mutating) return;
    const current = pendingConfirmation;
    mutating = true;
    actionError = null;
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
      mutating = false;
    }
  }

  function handleAskSteward() {
    if (!onAskSteward || !itemDetail) return;
    const it = itemDetail.item;
    onAskSteward({
      project: it.project ?? null,
      label: `Work Unit ${it.id}`,
      prompt: `Inspect work unit ${it.id} (${it.slug}, status: ${it.status}): "${it.title}".`,
    });
  }
</script>

{#if isOpen}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Work unit details">
    <div class="drawer">
      <div class="panel-head">
        <div>
          {#if itemDetail}
            <div class="badge-row">
              <span class="badge {statusBadgeClass(itemDetail.item.status)}">
                {workUnit?.state_label ?? itemDetail.item.status}
              </span>
              <span class="badge">p{itemDetail.item.priority}</span>
              {#if itemDetail.item.initiative_slug}
                <span class="badge mono">{itemDetail.item.initiative_slug}</span>
              {/if}
            </div>
            <h3>{fullTaskTitle(itemDetail.item.title) || itemDetail.item.slug}</h3>
            <div class="muted mono">{itemDetail.item.id}</div>
          {:else if workUnit}
            <div class="badge-row">
              <span class="badge {statusBadgeClass(workUnit.state)}">{workUnit.state_label}</span>
              <span class="badge">p{workUnit.priority}</span>
            </div>
            <h3>{fullTaskTitle(workUnit.title) || workUnit.slug}</h3>
            <div class="muted mono">{workUnit.item_id}</div>
          {:else}
            <h3>Work Unit {activeItemId}</h3>
          {/if}
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={onClose} aria-label="Close">Close</button>
      </div>

      {#if loading}
        <p class="muted">Loading work unit…</p>
      {:else if loadError}
        <div class="banner-error" role="alert">{loadError}</div>
      {/if}

      {#if actionError}
        <div class="banner-error" role="alert">{actionError}</div>
      {/if}
      {#if actionNotice}
        <div class="banner-ok" role="status">{actionNotice}</div>
      {/if}

      {#if itemDetail}
        <section class="drawer-section">
          <div class="section-label">{workUnit?.state_label ?? "Work Unit"}</div>
          <dl class="detail-kv">
            {#if itemDetail.item.project}
              <dt>Project</dt>
              <dd class="mono">
                {#if onSelectProject}
                  <button
                    type="button"
                    class="drawer-link mono"
                    onclick={() => itemDetail?.item.project && onSelectProject(itemDetail.item.project)}
                  >
                    {itemDetail.item.project} →
                  </button>
                {:else}
                  {itemDetail.item.project}
                {/if}
              </dd>
            {/if}
            {#if itemDetail.item.initiative_title || itemDetail.item.initiative_slug}
              <dt>Initiative</dt>
              <dd>
                {#if onSelectInitiative && itemDetail.item.initiative_slug}
                  <button
                    type="button"
                    class="drawer-link"
                    onclick={() => itemDetail?.item.initiative_slug && onSelectInitiative(itemDetail.item.initiative_slug)}
                  >
                    {itemDetail.item.initiative_title ?? itemDetail.item.initiative_slug} →
                  </button>
                {:else}
                  {itemDetail.item.initiative_title ?? itemDetail.item.initiative_slug}
                {/if}
              </dd>
            {/if}
            {#if itemDetail.item.host || itemDetail.item.holder}
              <dt>Running on</dt>
              <dd class="mono">
                {itemDetail.item.host ?? itemDetail.item.holder}
                {#if itemDetail.item.lease_age_seconds != null}
                  <span class="muted"> ({formatDuration(itemDetail.item.lease_age_seconds)} elapsed)</span>
                {/if}
              </dd>
            {/if}
            {#if itemDetail.outcome}
              <dt>Result</dt>
              <dd>{itemDetail.outcome.outcome ?? "—"}{itemDetail.outcome.kind ? ` · ${itemDetail.outcome.kind}` : ""}</dd>
              <dt>Host</dt>
              <dd class="mono">{itemDetail.outcome.host}</dd>
              <dt>Duration</dt>
              <dd>{formatDuration(itemDetail.outcome.wall_seconds)}</dd>
              <dt>Spend</dt>
              <dd class="mono">
                {#if itemDetail.outcome.spent_pico !== null}
                  {formatPicoUsd(itemDetail.outcome.spent_pico)}
                {:else if itemDetail.outcome.spent_exact === false}
                  <span class="muted">Unknown</span>
                {:else}
                  {formatPicoUsd(null)}
                {/if}
              </dd>
              {#if itemDetail.outcome.observed_agent_pico !== null}
                <dt>Observed agent spend</dt>
                <dd class="mono">{formatPicoUsd(itemDetail.outcome.observed_agent_pico)} <span class="muted">(partial)</span></dd>
              {/if}
              {#if itemDetail.outcome.landed_sha}
                <dt>Commit</dt>
                <dd class="mono">{itemDetail.outcome.landed_sha}</dd>
              {/if}
            {/if}
            {#if itemDetail.item.files.length > 0}
              <dt>Files</dt>
              <dd class="mono">{itemDetail.item.files.join(", ")}</dd>
            {/if}
          </dl>
        </section>

        {#if itemDetail.follow_up}
          <section class="drawer-section" aria-label="Follow-up wake">
            <div class="row-between">
              <div class="section-label">Follow-up wake</div>
              <div class="badge-row">
                {#if itemDetail.follow_up.outcome}
                  <span class="badge {itemDetail.follow_up.outcome === 'blocked' ? 'blocked' : itemDetail.follow_up.outcome === 'done' ? 'ready' : 'warn'}">
                    {itemDetail.follow_up.outcome}
                  </span>
                {/if}
                {#if itemDetail.follow_up.generation}
                  <span class="badge mono">gen {itemDetail.follow_up.generation}</span>
                {/if}
              </div>
            </div>
            <dl class="detail-kv">
              <dt>Outcome</dt>
              <dd>{itemDetail.follow_up.outcome ?? "—"}</dd>
              {#if itemDetail.follow_up.what}
                <dt>Explanation</dt>
                <dd>{itemDetail.follow_up.what}</dd>
              {/if}
              {#if itemDetail.follow_up.host}
                <dt>Host</dt>
                <dd class="mono">{itemDetail.follow_up.host}</dd>
              {/if}
              {#if itemDetail.follow_up.at != null}
                <dt>At</dt>
                <dd class="mono">{formatFlightTime(itemDetail.follow_up.at)}</dd>
              {/if}
            </dl>
          </section>
        {/if}

        {#if itemDetail.incident && onSelectIncident}
          <section class="drawer-section">
            <div class="section-label">Linked Incident Case</div>
            <button
              type="button"
              class="btn-ghost btn-sm"
              onclick={() => itemDetail?.incident && onSelectIncident?.(itemDetail.incident.incident_id)}
            >
              Open Incident {itemDetail.incident.pattern_key} →
            </button>
          </section>
        {/if}

        {@const headingText = fullTaskTitle(itemDetail.item.title) || itemDetail.item.slug}
        {@const rawBrief = taskPromptBody(itemDetail.item.prompt ?? itemDetail.item.intent, itemDetail.item.title)}
        {@const promptBody = rawBrief && rawBrief.trim() !== headingText.trim() ? rawBrief : ""}
        {#if promptBody}
          <section class="drawer-section">
            <details class="brief-details" open>
              <summary class="brief-summary">Task brief &amp; intent</summary>
              <div class="brief-body">
                <Markdown text={promptBody} />
              </div>
            </details>
          </section>
        {/if}
        {#if itemDetail.lineage && itemDetail.lineage.length > 0}
          <section class="drawer-section">
            <details class="brief-details">
              <summary class="brief-summary">Lineage ({itemDetail.lineage.length})</summary>
              <div class="brief-body">
                <ul class="detail-list">
                  {#each itemDetail.lineage as lin (lin.lineage_id)}
                    <li class="muted mono">{lin.remediation_note || lin.resolved_by_commit || lin.lineage_id}</li>
                  {/each}
                </ul>
              </div>
            </details>
          </section>
        {/if}
      {/if}

      {#if activeItemId}
        <section class="drawer-section" aria-label="Run flight timeline">
          <div class="row-between">
            <div class="section-label">Flight Timeline</div>
            {#if flightData}
              <div class="badge-row">
                <span class="badge mono">{flightData.events.length} events</span>
                {#if flightData.wall_seconds != null}
                  <span class="badge mono">{formatDuration(flightData.wall_seconds)}</span>
                {/if}
                {#if flightData.spent_pico}
                  <span class="badge cost mono">{formatPicoUsd(flightData.spent_pico)}</span>
                {/if}
              </div>
            {/if}
          </div>

          {#if flightLoading && !flightData}
            <p class="muted">Loading flight timeline…</p>
          {:else if flightError && !flightData}
            <p class="muted">Flight timeline unavailable ({flightError}).</p>
          {:else if flightData}
            {#if flightData.phases.length > 0}
              <div class="badge-row">
                {#each flightData.phases as ph (ph.phase)}
                  <span class="badge mono">{ph.phase} · {ph.event_count}</span>
                {/each}
              </div>
            {/if}

            {#if flightData.gaps.length > 0}
              <div class="flight-gaps" role="status">
                {#each flightData.gaps as gap, i (`${gap.kind}-${gap.seq ?? i}`)}
                  <span class="badge warn mono">
                    Gap: {gap.label ?? gap.kind}{gap.seq != null ? ` (#${gap.seq})` : ""}
                  </span>
                {/each}
              </div>
            {/if}

            {#if flightData.events.length === 0}
              <p class="muted">No flight events recorded yet.</p>
            {:else}
              <ol class="flight-timeline">
                {#each flightData.events as ev (ev.seq)}
                  <li class="flight-event">
                    <div class="row-between">
                      <div class="badge-row">
                        <span class="badge {toneBadgeClass(ev.tone)}">{ev.phase}</span>
                        <span class="flight-event-title">{ev.title}</span>
                      </div>
                      <span class="muted mono flight-event-time">{formatFlightTime(ev.at)}</span>
                    </div>
                    {#if ev.detail}
                      <div class="muted flight-event-detail">{ev.detail}</div>
                    {/if}
                    {#if ev.host || ev.wall_seconds != null || ev.spent_pico || ev.pointer}
                      <div class="flight-event-meta mono muted">
                        {#if ev.host}<span>host {ev.host}</span>{/if}
                        {#if ev.wall_seconds != null}<span>{formatDuration(ev.wall_seconds)}</span>{/if}
                        {#if ev.spent_pico}<span>{formatPicoUsd(ev.spent_pico)}</span>{/if}
                        {#if ev.pointer}<span>{ev.pointer}</span>{/if}
                      </div>
                    {/if}
                  </li>
                {/each}
              </ol>
            {/if}

            {#if flightData.log_pointers.length > 0}
              <div class="flight-logs">
                <div class="section-label">Evidence &amp; Logs</div>
                <ul class="detail-list">
                  {#each flightData.log_pointers as lp (`${lp.kind}-${lp.label}`)}
                    <li class="mono muted">
                      {lp.label}:
                      {#if lp.url}
                        <a href={lp.url} target="_blank" rel="noreferrer" class="drawer-link">{lp.pointer ?? lp.url}</a>
                      {:else}
                        {lp.pointer ?? lp.kind}
                      {/if}
                    </li>
                  {/each}
                </ul>
              </div>
            {/if}
          {/if}
        </section>
      {/if}

      {#if tailOpen && itemDetail}
        <section class="drawer-section">
          <WorkerTailViewer
            {client}
            itemId={itemDetail.item.id}
            host={itemDetail.item.host ?? itemDetail.outcome?.host ?? null}
            onClose={() => (tailOpen = false)}
          />
        </section>
      {/if}

      {#if steerOpen && canSteerItem && itemDetail}
        <section class="drawer-section">
          <form
            class="steer-form"
            onsubmit={(e) => {
              e.preventDefault();
              void handleSteerSubmit();
            }}
          >
            <label for="work-unit-steer-text" class="section-label">Steer running worker</label>
            <textarea
              id="work-unit-steer-text"
              rows="3"
              placeholder="Instruction for the running worker…"
              bind:value={steerText}
              disabled={mutating}
              required
            ></textarea>
            <div class="steer-form-actions">
              <button type="submit" class="btn-sm" disabled={mutating || !steerText.trim()}>
                {mutating ? "Sending…" : "Send steer"}
              </button>
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => {
                  steerOpen = false;
                  steerText = "";
                }}
                disabled={mutating}
              >
                Cancel
              </button>
            </div>
          </form>
        </section>
      {/if}

      {#if resubmitOpen && canResubmitItem && itemDetail}
        <section class="drawer-section" aria-label="Resubmit work unit">
          <form
            class="resubmit-form"
            onsubmit={(e) => {
              e.preventDefault();
              void handleResubmitSubmit();
            }}
          >
            <div class="section-label">Resubmit Work Unit (supersedes {itemDetail.item.id})</div>
            <label class="resubmit-field">
              <span class="muted">Intent (optional override)</span>
              <textarea
                rows="3"
                placeholder="Updated task intent…"
                bind:value={resubmitIntent}
                disabled={mutating}
              ></textarea>
            </label>
            <label class="resubmit-field">
              <span class="muted">Done when (optional)</span>
              <input
                type="text"
                placeholder="Verification criteria…"
                bind:value={resubmitDoneWhen}
                disabled={mutating}
              />
            </label>
            <label class="resubmit-field">
              <span class="muted">Files (comma-separated, optional)</span>
              <input
                type="text"
                placeholder="ui/src/lib/WorkUnitDrawer.svelte"
                bind:value={resubmitFiles}
                disabled={mutating}
              />
            </label>
            <label class="resubmit-field">
              <span class="muted">Profile (optional)</span>
              <input
                type="text"
                placeholder="everyday"
                bind:value={resubmitProfile}
                disabled={mutating}
              />
            </label>
            <div class="steer-form-actions">
              <button type="submit" class="btn-sm" disabled={mutating}>
                {mutating ? "Resubmitting…" : "Submit Resubmit"}
              </button>
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => (resubmitOpen = false)}
                disabled={mutating}
              >
                Cancel
              </button>
            </div>
          </form>
        </section>
      {/if}

      {#if pendingConfirmation}
        <section class="drawer-section" aria-label="Confirm consequential command">
          <Confirmation
            title={confirmationTitle(pendingConfirmation.kind)}
            summary={pendingConfirmation.challenge.summary}
            project={itemDetail?.item.project ?? null}
            intent={pendingConfirmation.intent ?? null}
            doneWhen={pendingConfirmation.doneWhen ?? null}
            status="pending"
            busy={mutating}
            onApprove={handleApproveConfirmation}
            onReject={handleRejectConfirmation}
          />
        </section>
      {/if}

      <div class="drawer-actions">
        {#if itemDetail}
          <button type="button" class="btn-ghost btn-sm" onclick={() => (tailOpen = !tailOpen)}>
            {tailOpen ? "Hide Live Tail" : "Live Worker Tail"}
          </button>
        {/if}
        {#if canRetryItem && itemDetail}
          <button
            type="button"
            class="btn-sm"
            onclick={handleRetry}
            disabled={mutating}
          >
            {mutating ? "Retrying…" : "Retry"}
          </button>
        {/if}
        {#if canResubmitItem && itemDetail}
          <button
            type="button"
            class="btn-ghost btn-sm"
            onclick={() => {
              if (resubmitOpen) {
                resubmitOpen = false;
              } else {
                openResubmitForm();
              }
            }}
            disabled={mutating}
          >
            {resubmitOpen ? "Hide Resubmit" : "Resubmit"}
          </button>
        {/if}
        {#if canSteerItem && itemDetail}
          <button
            type="button"
            class="btn-ghost btn-sm"
            onclick={() => {
              steerOpen = !steerOpen;
              actionError = null;
            }}
            disabled={mutating}
          >
            {steerOpen ? "Hide Steer" : "Steer"}
          </button>
        {/if}
        {#if canCancelItem && itemDetail}
          {#if confirmCancel}
            <span class="confirm-row">
              <span class="muted">Cancel this task?</span>
              <button
                type="button"
                class="btn-danger btn-sm"
                onclick={handleConfirmCancel}
                disabled={mutating || cancellingId === itemDetail.item.id || Boolean(pendingConfirmation)}
              >
                {mutating || cancellingId === itemDetail.item.id ? "Cancelling…" : "Confirm"}
              </button>
              <button
                type="button"
                class="btn-ghost btn-sm"
                onclick={() => (confirmCancel = false)}
                disabled={mutating || cancellingId === itemDetail.item.id}
              >
                Keep
              </button>
            </span>
          {:else}
            <button type="button" class="btn-danger btn-sm" onclick={() => (confirmCancel = true)}>
              Cancel task
            </button>
          {/if}
        {/if}

        {#if onAskSteward && itemDetail}
          <button type="button" class="btn-sm" onclick={handleAskSteward}>
            Ask Steward about this
          </button>
        {/if}
      </div>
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
    gap: 10px;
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
  .brief-details {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 8px 12px;
  }
  .brief-summary {
    cursor: pointer;
    font-size: 12px;
    font-weight: 600;
    color: var(--lung-text-muted);
    user-select: none;
  }
  .brief-details[open] .brief-summary {
    color: var(--lung-text);
    margin-bottom: 10px;
  }
  .brief-body {
    font-size: 13px;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .drawer-actions {
    padding-top: 12px;
    border-top: 1px solid var(--lung-border);
    display: flex;
    justify-content: flex-end;
    flex-wrap: wrap;
    gap: 8px;
  }
  .drawer-link {
    background: transparent;
    border: none;
    padding: 0;
    color: var(--lung-text);
    text-decoration: underline;
    text-underline-offset: 3px;
    font: inherit;
    font-weight: 500;
    cursor: pointer;
    text-align: left;
  }
  .drawer-link:hover {
    color: var(--lung-status-running);
  }
  .steer-form {
    display: grid;
    gap: 8px;
  }
  .steer-form textarea {
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 6px 10px;
    font-family: inherit;
    font-size: 13px;
    resize: vertical;
    min-width: 0;
    max-width: 100%;
  }
  .steer-form-actions {
    display: flex;
    justify-content: flex-end;
    gap: 8px;
    flex-wrap: wrap;
  }
  .flight-timeline {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    gap: 8px;
  }
  .flight-event {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 8px 10px;
    display: grid;
    gap: 4px;
    min-width: 0;
  }
  .flight-event-title {
    font-size: 13px;
    font-weight: 500;
    color: var(--lung-text);
  }
  .flight-event-time {
    font-size: 11px;
    flex-shrink: 0;
  }
  .flight-event-detail {
    font-size: 12px;
    overflow-wrap: break-word;
    word-break: normal;
  }
  .flight-event-meta {
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    font-size: 11px;
  }
  .flight-gaps {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
  }
  .flight-logs {
    display: grid;
    gap: 6px;
  }
  .resubmit-form {
    display: grid;
    gap: 10px;
  }
  .resubmit-field {
    display: grid;
    gap: 4px;
    font-size: 12px;
  }
  .resubmit-form textarea,
  .resubmit-form input {
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 6px 10px;
    font-family: inherit;
    font-size: 13px;
    min-width: 0;
    max-width: 100%;
  }
  .resubmit-form textarea {
    resize: vertical;
  }
  .banner-ok {
    background: var(--lung-status-ready-bg);
    border: 1px solid var(--lung-status-ready);
    color: var(--lung-status-ready-text);
    padding: 10px 14px;
    border-radius: var(--lung-radius);
    font-size: 13px;
  }
</style>
