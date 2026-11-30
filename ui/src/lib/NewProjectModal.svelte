<script lang="ts">
  import {
    GatewayClient,
    GatewayError,
    parseUsdToPico,
    type ProjectInitPayload,
    type ProjectInitResult,
  } from "./gateway";

  let {
    client,
    open,
    onClose,
    onCreated,
  }: {
    client: GatewayClient;
    open: boolean;
    onClose: () => void;
    onCreated: (res: ProjectInitResult) => Promise<void>;
  } = $props();

  const SAFE_REF_RE = /^[A-Za-z0-9._-]+$/;

  let slug = $state("");
  let name = $state("");
  let repoUrl = $state("");
  let problemStatement = $state("");

  let goalSlug = $state("");
  let goalTitle = $state("");
  let goalMetric = $state("");
  let goalHorizon = $state("");

  let initSlug = $state("");
  let initTitle = $state("");

  let includeProvider = $state(true);
  let providerRef = $state("api-primary");
  let providerKind = $state("openrouter");
  let credentialSource = $state<"scope" | "login" | "broker">("scope");
  let credentialRef = $state("");
  let allowanceId = $state("");
  let modelFast = $state("");
  let modelEveryday = $state("");
  let modelFrontier = $state("");
  let fuseUsd = $state("25");
  let wallSeconds = $state("3600");

  let saving = $state(false);
  let formError = $state<string | null>(null);

  function resetForm() {
    slug = "";
    name = "";
    repoUrl = "";
    problemStatement = "";
    goalSlug = "";
    goalTitle = "";
    goalMetric = "";
    goalHorizon = "";
    initSlug = "";
    initTitle = "";
    includeProvider = true;
    providerRef = "api-primary";
    providerKind = "openrouter";
    credentialSource = "scope";
    credentialRef = "";
    allowanceId = "";
    modelFast = "";
    modelEveryday = "";
    modelFrontier = "";
    fuseUsd = "25";
    wallSeconds = "3600";
    formError = null;
  }

  function handleClose() {
    if (saving) return;
    formError = null;
    onClose();
  }

  async function handleSubmit(e: SubmitEvent) {
    e.preventDefault();
    const s = slug.trim();
    if (!s || !SAFE_REF_RE.test(s)) {
      formError = "Project slug is required (use [A-Za-z0-9._-]+).";
      return;
    }
    const rUrl = repoUrl.trim();
    if (rUrl && /\s/.test(rUrl)) {
      formError = "Repo URL must not contain whitespace.";
      return;
    }
    const prob = problemStatement.trim();
    if (!prob) {
      formError = "Problem statement is required (ProjectAdmission invariant).";
      return;
    }
    const gSlug = goalSlug.trim();
    const gTitle = goalTitle.trim();
    const gMetric = goalMetric.trim();
    if (!gSlug || !gTitle || !gMetric) {
      formError = "Initial goal slug, title, and completion metric are all required.";
      return;
    }
    const iSlug = initSlug.trim();
    const iTitle = initTitle.trim();
    if (!iSlug || !iTitle) {
      formError = "Initial initiative slug and title are required.";
      return;
    }

    const payload: ProjectInitPayload = {
      slug: s,
      name: name.trim() || s,
      ...(rUrl ? { repo_url: rUrl } : {}),
      problem_statement: prob,
      goals: [
        {
          slug: gSlug,
          title: gTitle,
          metric: gMetric,
          priority: 0,
          ...(goalHorizon.trim() ? { horizon: goalHorizon.trim() } : {}),
        },
      ],
      initiatives: [
        {
          slug: iSlug,
          goal_slug: gSlug,
          title: iTitle,
          priority: 0,
        },
      ],
      causal_links: [
        {
          from_id: iSlug,
          to_id: gSlug,
          kind: "unlocks",
        },
      ],
    };

    if (includeProvider) {
      const pRef = providerRef.trim();
      const pKind = providerKind.trim();
      const cRef = (credentialRef.trim() || `${s}-cred`).trim();
      const aId = (allowanceId.trim() || `${s}-usd`).trim();
      if (!SAFE_REF_RE.test(pRef)) {
        formError = "Provider ref must use [A-Za-z0-9._-]+.";
        return;
      }
      if (!pKind) {
        formError = "Provider kind is required.";
        return;
      }
      if (!SAFE_REF_RE.test(cRef)) {
        formError = "Credential ref must use [A-Za-z0-9._-]+.";
        return;
      }
      const mFast = modelFast.trim();
      const mEvery = modelEveryday.trim();
      const mFront = modelFrontier.trim();
      if (!mFast || !mEvery || !mFront) {
        formError = "Models for fast, everyday, and frontier classes are required.";
        return;
      }
      const fusePico = parseUsdToPico(fuseUsd);
      if (!fusePico) {
        formError = "Hard fuse budget must be a positive USD amount.";
        return;
      }
      const wall = Number(wallSeconds);
      if (!Number.isInteger(wall) || wall <= 0) {
        formError = "Wall-time ceiling must be a positive integer (seconds).";
        return;
      }
      payload.provider_profile = {
        providers: [
          {
            ref: pRef,
            kind: pKind,
            credential: { source: credentialSource, ref: cRef },
            allowance: {
              id: aId,
              unit: "credits",
              grant: { unlimited: true },
              period: "none",
              source: "counted",
              overage: "refused",
              check: ["claim"],
            },
          },
        ],
        models: {
          fast: [{ providerRef: pRef, model: mFast }],
          everyday: [{ providerRef: pRef, model: mEvery }],
          frontier: [{ providerRef: pRef, model: mFront }],
          routeDefault: "everyday",
        },
        defaults: { reasoning: null, cache: null },
        limits: { fusePico: Number(fusePico), wallSeconds: wall },
      };
    }

    saving = true;
    formError = null;
    try {
      const res = await client.initProject(payload);
      resetForm();
      await onCreated(res);
    } catch (err) {
      formError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      saving = false;
    }
  }
</script>

{#if open}
  <div class="modal-backdrop" role="dialog" aria-modal="true" aria-label="New Project">
    <form class="modal-card" onsubmit={handleSubmit}>
      <div class="panel-head">
        <div>
          <h3>New Project</h3>
          <p class="muted">Admitted via <code>ProjectAdmission</code> (Problem → Goal → Initiative → Causal link) and persisted to Postgres.</p>
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={handleClose} disabled={saving} aria-label="Close">Close</button>
      </div>

      {#if formError}
        <div class="banner-error" role="alert">{formError}</div>
      {/if}

      <div class="section-block">
        <div class="section-label">1. Project &amp; Repository</div>
        <div class="field-row">
          <label class="field">
            <span>Slug</span>
            <input type="text" class="mono" bind:value={slug} placeholder="e.g. my-app" disabled={saving} required />
          </label>
          <label class="field">
            <span>Display Name</span>
            <input type="text" bind:value={name} placeholder="e.g. My Application" disabled={saving} />
          </label>
        </div>
        <label class="field">
          <span>Repo URL</span>
          <input type="text" class="mono" bind:value={repoUrl} placeholder="e.g. git@forge.example:org/my-app.git" disabled={saving} />
        </label>
        <label class="field">
          <span>Problem Statement</span>
          <textarea rows="2" bind:value={problemStatement} placeholder="What operational or product problem does this project solve?" disabled={saving} required></textarea>
        </label>
      </div>

      <div class="section-block">
        <div class="section-label">2. Initial Goal &amp; Initiative</div>
        <div class="field-row">
          <label class="field">
            <span>Goal Slug</span>
            <input type="text" class="mono" bind:value={goalSlug} placeholder="e.g. reliable-delivery" disabled={saving} required />
          </label>
          <label class="field">
            <span>Goal Title</span>
            <input type="text" bind:value={goalTitle} placeholder="e.g. Zero dropped messages" disabled={saving} required />
          </label>
        </div>
        <div class="field-row">
          <label class="field">
            <span>Goal Metric</span>
            <input type="text" bind:value={goalMetric} placeholder="e.g. drop_rate == 0" disabled={saving} required />
          </label>
          <label class="field">
            <span>Horizon (optional)</span>
            <input type="text" bind:value={goalHorizon} placeholder="e.g. Q1 2026" disabled={saving} />
          </label>
        </div>
        <div class="field-row">
          <label class="field">
            <span>Initial Initiative Slug</span>
            <input type="text" class="mono" bind:value={initSlug} placeholder="e.g. init-core" disabled={saving} required />
          </label>
          <label class="field">
            <span>Initial Initiative Title</span>
            <input type="text" bind:value={initTitle} placeholder="e.g. Bootstrap core pipeline" disabled={saving} required />
          </label>
        </div>
      </div>

      <div class="section-block">
        <div class="row-between">
          <div class="section-label">3. Default Provider Profile</div>
          <label class="toggle">
            <input type="checkbox" bind:checked={includeProvider} disabled={saving} />
            Configure default provider &amp; model routes
          </label>
        </div>
        {#if includeProvider}
          <div class="field-row">
            <label class="field">
              <span>Provider Ref</span>
              <input type="text" class="mono" bind:value={providerRef} disabled={saving} required />
            </label>
            <label class="field">
              <span>Provider Kind</span>
              <input type="text" class="mono" bind:value={providerKind} placeholder="openrouter" disabled={saving} required />
            </label>
          </div>
          <div class="field-row">
            <label class="field">
              <span>Credential Source</span>
              <select bind:value={credentialSource} disabled={saving}>
                <option value="scope">scope</option>
                <option value="login">login</option>
                <option value="broker">broker</option>
              </select>
            </label>
            <label class="field">
              <span>Credential Ref (never raw secret)</span>
              <input type="text" class="mono" bind:value={credentialRef} placeholder={slug.trim() ? `${slug.trim()}-cred` : "proj-cred"} disabled={saving} />
            </label>
          </div>
          <div class="field-row">
            <label class="field">
              <span>Allowance ID</span>
              <input type="text" class="mono" bind:value={allowanceId} placeholder={slug.trim() ? `${slug.trim()}-usd` : "proj-usd"} disabled={saving} />
            </label>
            <label class="field">
              <span>Hard Fuse (USD) / Wall (s)</span>
              <div class="inline-pair">
                <input type="text" class="mono" bind:value={fuseUsd} placeholder="25" disabled={saving} required />
                <input type="number" min="1" step="1" class="mono" bind:value={wallSeconds} placeholder="3600" disabled={saving} required />
              </div>
            </label>
          </div>
          <div class="field-row-3">
            <label class="field">
              <span>Fast Model</span>
              <input type="text" class="mono" bind:value={modelFast} placeholder="model-fast" disabled={saving} required />
            </label>
            <label class="field">
              <span>Everyday Model (default)</span>
              <input type="text" class="mono" bind:value={modelEveryday} placeholder="model-everyday" disabled={saving} required />
            </label>
            <label class="field">
              <span>Frontier Model</span>
              <input type="text" class="mono" bind:value={modelFrontier} placeholder="model-frontier" disabled={saving} required />
            </label>
          </div>
        {/if}
      </div>

      <div class="modal-actions">
        <button type="button" class="btn-ghost" onclick={handleClose} disabled={saving}>Cancel</button>
        <button type="submit" disabled={saving}>
          {saving ? "Admitting…" : "Admit & Create Project"}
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
    width: min(680px, 100%);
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
  .field-row-3 {
    display: grid;
    grid-template-columns: repeat(3, 1fr);
    gap: 10px;
  }
  .inline-pair {
    display: grid;
    grid-template-columns: 1fr 1fr;
    gap: 8px;
  }
  .toggle {
    display: inline-flex;
    align-items: center;
    gap: 6px;
    font-size: 12px;
    color: var(--lung-text-muted);
    cursor: pointer;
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
    .field-row,
    .field-row-3 {
      grid-template-columns: 1fr;
    }
  }
</style>
