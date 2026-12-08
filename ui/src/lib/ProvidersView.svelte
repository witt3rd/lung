<script lang="ts">
  import {
    formatDuration,
    formatPicoUsd,
    GatewayClient,
    GatewayError,
    parseUsdToPico,
    picoToUsdInput,
    type ProjectProviders,
    type ProviderEntry,
    type RouteHop,
  } from "./gateway";
  import ModelCombobox, { type ComboboxOption } from "./ModelCombobox.svelte";

  let {
    client,
    projects,
    onUpdated,
  }: {
    client: GatewayClient;
    projects: ProjectProviders[] | null;
    onUpdated?: (next: ProjectProviders[]) => void;
  } = $props();

  const SUGGESTED_CLASSES = ["fast", "everyday", "frontier", "decision", "embedding", "tts", "stt"];
  const SAFE_REF_RE = /^[A-Za-z0-9._-]+$/;

  interface EditableHop {
    providerRef: string;
    model: string;
    cache: string;
    voice?: string;
  }

  interface CatalogModel {
    id: string;
    name: string;
    inputModalities: string[];
    outputModalities: string[];
    promptPerM: string;
    completionPerM: string;
    contextK: string;
  }

  const DEDICATED_TTS_MODELS: CatalogModel[] = [
    { id: "qwen/qwen3-tts-1.7b", name: "Qwen3 TTS 1.7B", inputModalities: ["text"], outputModalities: ["audio"], promptPerM: "", completionPerM: "", contextK: "" },
    { id: "openai/gpt-4o-mini-tts", name: "OpenAI GPT-4o Mini TTS", inputModalities: ["text"], outputModalities: ["audio"], promptPerM: "", completionPerM: "", contextK: "" },
    { id: "openai/tts-1", name: "OpenAI TTS-1", inputModalities: ["text"], outputModalities: ["audio"], promptPerM: "", completionPerM: "", contextK: "" },
    { id: "openai/tts-1-hd", name: "OpenAI TTS-1 HD", inputModalities: ["text"], outputModalities: ["audio"], promptPerM: "", completionPerM: "", contextK: "" },
    { id: "x-ai/grok-tts-2.0", name: "xAI Grok TTS 2.0", inputModalities: ["text"], outputModalities: ["audio"], promptPerM: "", completionPerM: "", contextK: "" },
  ];

  const DEDICATED_STT_MODELS: CatalogModel[] = [
    { id: "x-ai/grok-stt-2.0", name: "xAI Grok STT 2.0", inputModalities: ["audio"], outputModalities: ["text"], promptPerM: "", completionPerM: "", contextK: "" },
    { id: "openai/whisper-1", name: "OpenAI Whisper 1", inputModalities: ["audio"], outputModalities: ["text"], promptPerM: "", completionPerM: "", contextK: "" },
    { id: "deepgram/nova-3", name: "Deepgram Nova 3", inputModalities: ["audio"], outputModalities: ["text"], promptPerM: "", completionPerM: "", contextK: "" },
  ];

  function voicesForTtsModel(modelId: string): string[] {
    const m = modelId.trim().toLowerCase();
    if (m.includes("qwen3-tts")) {
      return ["default", "serena", "vivian", "ryan", "aiden", "uncle_fu", "dylan", "eric", "ono_anna", "sohee"];
    }
    if (m.includes("grok-tts")) {
      return ["eve", "ara", "rex", "sal", "leo"];
    }
    if (m.includes("openai/tts") || m.includes("gpt-4o-mini-tts") || m.includes("gpt-audio")) {
      return ["alloy", "ash", "ballad", "coral", "echo", "fable", "nova", "onyx", "sage", "shimmer"];
    }
    return ["default", "alloy", "nova", "echo", "shimmer"];
  }

  let catalogLoaded = $state(false);
  let catalogLoading = $state(false);
  let chatModels = $state.raw<CatalogModel[]>([]);
  let embedModels = $state.raw<CatalogModel[]>([]);
  let decisionModels = $state.raw<CatalogModel[]>([]);

  function parseCatalogList(raw: unknown): CatalogModel[] {
    if (!Array.isArray(raw)) return [];
    const out: CatalogModel[] = [];
    for (const item of raw) {
      if (!item || typeof item !== "object") continue;
      const r = item as Record<string, unknown>;
      const id = typeof r.id === "string" ? r.id.trim() : "";
      if (!id) continue;
      const name = typeof r.name === "string" ? r.name : id;
      const arch = (r.architecture ?? {}) as Record<string, unknown>;
      const inMod = Array.isArray(arch.input_modalities) ? (arch.input_modalities as string[]) : ["text"];
      const outMod = Array.isArray(arch.output_modalities) ? (arch.output_modalities as string[]) : ["text"];
      const pricing = (r.pricing ?? {}) as Record<string, unknown>;
      const pIn = Number(pricing.prompt ?? NaN);
      const pOut = Number(pricing.completion ?? NaN);
      const ctx = Number(r.context_length ?? NaN);
      out.push({
        id,
        name,
        inputModalities: inMod,
        outputModalities: outMod,
        promptPerM: Number.isFinite(pIn) && pIn > 0 ? `$${(pIn * 1_000_000).toFixed(2)}` : "",
        completionPerM: Number.isFinite(pOut) && pOut > 0 ? `$${(pOut * 1_000_000).toFixed(2)}` : "",
        contextK: Number.isFinite(ctx) && ctx > 0 ? `${Math.round(ctx / 1000)}k` : "",
      });
    }
    return out;
  }

  const CATALOG_CACHE_KEY = "lung:openrouter-catalog:v2";
  const CATALOG_TTL_MS = 60 * 60 * 1000; // 1 hour

  async function ensureOpenRouterCatalog(force = false) {
    if (catalogLoading) return;
    if (!force && catalogLoaded) return;

    if (!force && typeof localStorage !== "undefined") {
      try {
        const raw = localStorage.getItem(CATALOG_CACHE_KEY);
        if (raw) {
          const cached = JSON.parse(raw) as {
            fetchedAt?: number;
            chatModels?: CatalogModel[];
            embedModels?: CatalogModel[];
            decisionModels?: CatalogModel[];
          };
          if (
            typeof cached.fetchedAt === "number" &&
            Date.now() - cached.fetchedAt < CATALOG_TTL_MS &&
            Array.isArray(cached.chatModels) &&
            cached.chatModels.length > 0
          ) {
            chatModels = cached.chatModels;
            embedModels = Array.isArray(cached.embedModels) ? cached.embedModels : [];
            decisionModels = Array.isArray(cached.decisionModels) ? cached.decisionModels : [];
            catalogLoaded = true;
            return;
          }
        }
      } catch {
        // ignore corrupted cache entry
      }
    }

    catalogLoading = true;
    try {
      const [mRes, eRes, dRes] = await Promise.all([
        fetch("https://openrouter.ai/api/v1/models").catch(() => null),
        fetch("https://openrouter.ai/api/v1/embeddings/models").catch(() => null),
        fetch("https://openrouter.ai/api/v1/models?output_modalities=decisions").catch(() => null),
      ]);
      if (mRes?.ok) {
        const j = (await mRes.json().catch(() => null)) as { data?: unknown } | null;
        chatModels = parseCatalogList(j?.data);
      }
      if (eRes?.ok) {
        const j = (await eRes.json().catch(() => null)) as { data?: unknown } | null;
        embedModels = parseCatalogList(j?.data);
      }
      if (dRes?.ok) {
        const j = (await dRes.json().catch(() => null)) as { data?: unknown } | null;
        decisionModels = parseCatalogList(j?.data);
      }
      catalogLoaded = true;
      if (typeof localStorage !== "undefined" && chatModels.length > 0) {
        try {
          localStorage.setItem(
            CATALOG_CACHE_KEY,
            JSON.stringify({ fetchedAt: Date.now(), chatModels, embedModels, decisionModels }),
          );
        } catch {
          // ignore storage quota errors
        }
      }
    } finally {
      catalogLoading = false;
    }
  }

  function modelsForClass(cls: string): CatalogModel[] {
    const low = cls.trim().toLowerCase();
    if (low === "decision" || low === "judge") return decisionModels;
    if (low === "embedding" || low === "embed") return embedModels;
    if (low === "tts" || low === "voice_tts") {
      const audioOut = chatModels.filter((m) => m.outputModalities.includes("audio"));
      const seen = new Set(DEDICATED_TTS_MODELS.map((m) => m.id));
      return [...DEDICATED_TTS_MODELS, ...audioOut.filter((m) => !seen.has(m.id))];
    }
    if (low === "stt" || low === "voice_stt") {
      const audioIn = chatModels.filter((m) => m.inputModalities.includes("audio"));
      const seen = new Set(DEDICATED_STT_MODELS.map((m) => m.id));
      return [...DEDICATED_STT_MODELS, ...audioIn.filter((m) => !seen.has(m.id))];
    }
    return chatModels;
  }

  function modelOptionLabel(m: CatalogModel): string {
    const parts = [m.name];
    if (m.promptPerM || m.completionPerM) {
      parts.push(`${m.promptPerM || "$0"}/${m.completionPerM || "$0"} per 1M`);
    }
    if (m.contextK) parts.push(`${m.contextK} ctx`);
    return parts.join(" · ");
  }

  function isTtsClass(cls: string): boolean {
    const low = cls.trim().toLowerCase();
    return low === "tts" || low === "voice_tts";
  }

  interface EditableClassRoute {
    cls: string;
    hops: EditableHop[];
  }

  let editingProject = $state<ProjectProviders | null>(null);
  let draftProviders = $state<ProviderEntry[]>([]);
  let draftRoutes = $state<EditableClassRoute[]>([]);
  let draftDefaultClass = $state("everyday");
  let draftSoftUsd = $state("");
  let draftFuseUsd = $state("1");
  let draftWallSeconds = $state("3600");
  let newClassName = $state("");
  let advancedOpen = $state(false);
  let advancedJson = $state("");
  let advancedDirty = $state(false);
  let validationError = $state<string | null>(null);
  let saveNotice = $state<string | null>(null);
  let saving = $state(false);

  function routeRows(proj: ProjectProviders): Array<{ cls: string; primary: string; fallback: string; isDefault: boolean }> {
    const def = typeof proj.models.routeDefault === "string" ? proj.models.routeDefault : "";
    const out: Array<{ cls: string; primary: string; fallback: string; isDefault: boolean }> = [];
    for (const [cls, val] of Object.entries(proj.models)) {
      if (!Array.isArray(val) || val.length === 0) continue;
      const hops = val as RouteHop[];
      const primary = `${hops[0].providerRef}/${hops[0].model}`;
      const fallback = hops.length > 1 ? hops.slice(1).map((h) => `${h.providerRef}/${h.model}`).join(" → ") : "—";
      out.push({ cls, primary, fallback, isDefault: cls === def });
    }
    return out;
  }

  function primaryAndFallbackProviders(proj: ProjectProviders): { primary: string; fallbacks: string } {
    const sorted = [...proj.providers].sort((a, b) => a.priority - b.priority);
    if (sorted.length === 0) return { primary: "—", fallbacks: "—" };
    const primary = `${sorted[0].ref} (${sorted[0].kind})`;
    const fallbacks = sorted.length > 1 ? sorted.slice(1).map((p) => `${p.ref} (${p.kind})`).join(", ") : "—";
    return { primary, fallbacks };
  }

  function buildImportDoc(): { ok: true; doc: Record<string, unknown> } | { ok: false; error: string } {
    if (!editingProject) return { ok: false, error: "No project selected." };
    if (draftProviders.length === 0) return { ok: false, error: "At least one provider is required." };
    const providerRefs = new Set<string>();
    for (const pr of draftProviders) {
      if (!SAFE_REF_RE.test(pr.ref)) return { ok: false, error: `Invalid provider ref "${pr.ref}" (use [A-Za-z0-9._-]+).` };
      if (providerRefs.has(pr.ref)) return { ok: false, error: `Duplicate provider ref "${pr.ref}".` };
      providerRefs.add(pr.ref);
      if (!SAFE_REF_RE.test(pr.credential.ref)) return { ok: false, error: `Invalid credential ref "${pr.credential.ref}".` };
      if (!pr.allowance_id.trim()) return { ok: false, error: `Allowance ID for "${pr.ref}" cannot be empty.` };
    }
    if (draftRoutes.length === 0) return { ok: false, error: "At least one model class route is required." };

    const models: Record<string, unknown> = {};
    const classNames = new Set<string>();
    for (const cr of draftRoutes) {
      const cls = cr.cls.trim();
      if (!SAFE_REF_RE.test(cls)) return { ok: false, error: `Invalid model class "${cr.cls}" (use [A-Za-z0-9._-]+).` };
      if (classNames.has(cls)) return { ok: false, error: `Duplicate model class "${cls}".` };
      if (cr.hops.length === 0) return { ok: false, error: `Class "${cls}" needs at least one primary hop.` };
      classNames.add(cls);
      models[cls] = cr.hops.map((h, idx) => {
        if (!providerRefs.has(h.providerRef)) {
          throw new Error(`Class "${cls}" hop ${idx + 1}: unknown provider ref "${h.providerRef}".`);
        }
        if (!h.model.trim()) {
          throw new Error(`Class "${cls}" hop ${idx + 1}: model name cannot be empty.`);
        }
        return {
          providerRef: h.providerRef,
          model: h.model.trim(),
          ...(h.cache.trim() ? { cache: h.cache.trim() } : {}),
          ...(isTtsClass(cls) && h.voice?.trim() ? { voice: h.voice.trim() } : {}),
        };
      });
    }
    if (!classNames.has(draftDefaultClass)) {
      return { ok: false, error: `Default class "${draftDefaultClass}" must be one of the configured model classes.` };
    }
    models.routeDefault = draftDefaultClass;

    const fusePico = parseUsdToPico(draftFuseUsd);
    if (!fusePico) return { ok: false, error: "Hard fuse budget must be a positive USD amount (e.g. 1.00 or 25)." };
    const softPico = draftSoftUsd.trim() ? parseUsdToPico(draftSoftUsd) : null;
    if (draftSoftUsd.trim() && !softPico) return { ok: false, error: "Soft budget must be a positive USD amount." };
    if (softPico && BigInt(softPico) > BigInt(fusePico)) {
      return { ok: false, error: "Soft budget cannot exceed hard fuse budget." };
    }
    const wall = Number(draftWallSeconds);
    if (!Number.isInteger(wall) || wall <= 0) return { ok: false, error: "Wall-time ceiling must be a positive integer (seconds)." };

    const limits: Record<string, unknown> = { fusePico: Number(fusePico), wallSeconds: wall };
    if (softPico) limits.softBudgetPico = Number(softPico);

    return {
      ok: true,
      doc: {
        version: 1,
        projects: {
          [editingProject.project]: {
            providers: draftProviders.map((pr) => ({
              ref: pr.ref,
              kind: pr.kind,
              credential: { source: pr.credential.source, ref: pr.credential.ref },
              allowance: {
                id: pr.allowance_id,
                unit: "credits",
                grant: { unlimited: true },
                period: "none",
                source: "counted",
                overage: "refused",
                check: ["claim"],
              },
            })),
            models,
            defaults: { reasoning: null, cache: null },
            limits,
          },
        },
      },
    };
  }

  function syncAdvancedPreview() {
    if (advancedDirty) return;
    const built = buildImportDoc();
    if (built.ok) advancedJson = JSON.stringify(built.doc, null, 2);
  }

  function openEditor(proj: ProjectProviders) {
    editingProject = proj;
    void ensureOpenRouterCatalog();
    validationError = null;
    saveNotice = null;
    advancedOpen = false;
    advancedDirty = false;
    draftProviders = [...proj.providers]
      .sort((a, b) => a.priority - b.priority)
      .map((p) => ({ ...p, credential: { ...p.credential } }));

    const routes: EditableClassRoute[] = [];
    for (const [cls, val] of Object.entries(proj.models)) {
      if (!Array.isArray(val)) continue;
      routes.push({
        cls,
        hops: (val as RouteHop[]).map((h) => ({
          providerRef: h.providerRef,
          model: h.model,
          cache: h.cache ?? "",
          voice: typeof (h as unknown as { voice?: unknown }).voice === "string" ? (h as unknown as { voice: string }).voice : "",
        })),
      });
    }
    draftRoutes = routes;
    const def = typeof proj.models.routeDefault === "string" ? proj.models.routeDefault : "";
    draftDefaultClass = routes.some((r) => r.cls === def) ? def : (routes[0]?.cls ?? "everyday");
    draftSoftUsd = picoToUsdInput(proj.limits?.soft_budget_pico);
    draftFuseUsd = picoToUsdInput(proj.limits?.fuse_pico) || "1";
    draftWallSeconds = String(proj.limits?.wall_seconds ?? 3600);
    newClassName = "";
    syncAdvancedPreview();
  }

  function addHop(clsIdx: number) {
    const fallbackProvider = draftProviders[0]?.ref ?? "";
    draftRoutes[clsIdx].hops = [...draftRoutes[clsIdx].hops, { providerRef: fallbackProvider, model: "", cache: "" }];
    syncAdvancedPreview();
  }

  function removeHop(clsIdx: number, hopIdx: number) {
    if (draftRoutes[clsIdx].hops.length <= 1) return;
    draftRoutes[clsIdx].hops = draftRoutes[clsIdx].hops.filter((_, i) => i !== hopIdx);
    syncAdvancedPreview();
  }

  function moveHop(clsIdx: number, hopIdx: number, dir: -1 | 1) {
    const hops = [...draftRoutes[clsIdx].hops];
    const target = hopIdx + dir;
    if (target < 0 || target >= hops.length) return;
    [hops[hopIdx], hops[target]] = [hops[target], hops[hopIdx]];
    draftRoutes[clsIdx].hops = hops;
    syncAdvancedPreview();
  }

  function addClassRoute() {
    const cls = newClassName.trim();
    if (!cls) return;
    if (!SAFE_REF_RE.test(cls)) {
      validationError = `Invalid model class "${cls}" (use [A-Za-z0-9._-]+).`;
      return;
    }
    if (draftRoutes.some((r) => r.cls === cls)) {
      validationError = `Model class "${cls}" already exists.`;
      return;
    }
    validationError = null;
    const defaultProvider = draftProviders[0]?.ref ?? "";
    draftRoutes = [...draftRoutes, { cls, hops: [{ providerRef: defaultProvider, model: "", cache: "" }] }];
    if (!draftDefaultClass) draftDefaultClass = cls;
    newClassName = "";
    syncAdvancedPreview();
  }

  function removeClassRoute(clsIdx: number) {
    if (draftRoutes.length <= 1) return;
    const removed = draftRoutes[clsIdx].cls;
    draftRoutes = draftRoutes.filter((_, i) => i !== clsIdx);
    if (draftDefaultClass === removed) draftDefaultClass = draftRoutes[0]?.cls ?? "";
    syncAdvancedPreview();
  }

  async function saveConfig() {
    if (!editingProject) return;
    validationError = null;
    let payload: unknown;
    if (advancedOpen && advancedDirty) {
      try {
        payload = JSON.parse(advancedJson);
      } catch (err) {
        validationError = `Invalid JSON: ${err instanceof Error ? err.message : String(err)}`;
        return;
      }
    } else {
      try {
        const built = buildImportDoc();
        if (!built.ok) {
          validationError = built.error;
          return;
        }
        payload = built.doc;
      } catch (err) {
        validationError = err instanceof Error ? err.message : String(err);
        return;
      }
    }

    saving = true;
    try {
      const updated = await client.importProviders(payload);
      onUpdated?.(updated.data.projects);
      saveNotice = `Saved provider routing for ${editingProject.project}.`;
      editingProject = null;
    } catch (err) {
      validationError = err instanceof GatewayError ? `${err.code}: ${err.message}` : String(err);
    } finally {
      saving = false;
    }
  }
</script>

<section class="panel">
  <div class="panel-head">
    <div>
      <h2>Providers, Models &amp; Budgets</h2>
      <p class="muted">Per-project provider order, credential refs (never raw secrets), model class routes, and spend ceilings.</p>
    </div>
  </div>

  {#if saveNotice}
    <div class="banner-ok" role="status">{saveNotice}</div>
  {/if}

  {#if !projects}
    <p class="muted">Loading provider configuration…</p>
  {:else if projects.length === 0}
    <p class="muted">No provider configurations found.</p>
  {:else}
    <div class="project-grid">
      {#each [...projects].sort((a, b) => (a.project === "_default" ? -1 : b.project === "_default" ? 1 : a.project.localeCompare(b.project))) as proj (proj.project_id)}
        {@const pf = primaryAndFallbackProviders(proj)}
        {@const isAppDefault = proj.project === "_default" || proj.project_id === "00000000-0000-0000-0000-000000000000"}
        <article class="project-card">
          <div class="panel-head">
            <div>
              <h3>
                {#if isAppDefault}
                  App Defaults <span class="badge insight">inherited by all projects</span>
                {:else}
                  {proj.project}
                {/if}
              </h3>
              <div class="muted">Primary provider: <span class="mono">{pf.primary}</span> · Fallback: <span class="mono">{pf.fallbacks}</span></div>
            </div>
            <button type="button" class="btn-ghost btn-sm" onclick={() => openEditor(proj)}>Edit routes &amp; budgets</button>
          </div>

          <div class="meta-strip">
            <div class="meta-box">
              <span class="meta-label">Providers &amp; Credential Refs</span>
              <div class="cred-list">
                {#each [...proj.providers].sort((a, b) => a.priority - b.priority) as pr (pr.ref)}
                  <span class="badge mono">{pr.ref} · {pr.credential.source}:{pr.credential.ref} · {pr.allowance_id}</span>
                {/each}
              </div>
            </div>
            <div class="meta-box">
              <span class="meta-label">Budget &amp; Runaway Limits</span>
              <div class="mono">
                Soft: {formatPicoUsd(proj.limits?.soft_budget_pico ?? null)} · Hard fuse: {formatPicoUsd(proj.limits?.fuse_pico ?? null)} · Wall: {formatDuration(proj.limits?.wall_seconds ?? null)}
              </div>
            </div>
          </div>

          <div class="table-wrap">
            <table>
              <thead>
                <tr><th>Class</th><th>Primary</th><th>Fallback Chain</th></tr>
              </thead>
              <tbody>
                {#each routeRows(proj) as row (row.cls)}
                  <tr>
                    <td class="mono">
                      {row.cls}
                      {#if row.isDefault}<span class="badge">default</span>{/if}
                    </td>
                    <td class="mono">{row.primary}</td>
                    <td class="mono muted">{row.fallback}</td>
                  </tr>
                {/each}
              </tbody>
            </table>
          </div>
        </article>
      {/each}
    </div>
  {/if}
</section>

{#if editingProject}
  <div class="drawer-backdrop" role="dialog" aria-modal="true" aria-label="Edit provider routes and budgets">
    <div class="drawer">
      <div class="panel-head">
        <div>
          <h2>Edit {editingProject.project}</h2>
          <p class="muted">Validated via <code>POST /v1/commands/providers-import</code> before saving.</p>
        </div>
        <button type="button" class="btn-ghost btn-sm close-btn" onclick={() => (editingProject = null)} disabled={saving} aria-label="Close">Close</button>
      </div>

      {#if validationError}
        <div class="banner-error" role="alert">{validationError}</div>
      {/if}

      <div class="editor-section">
        <h3>Providers (Credential Refs Only)</h3>
        <div class="provider-list">
          {#each draftProviders as pr, i (pr.ref + i)}
            <div class="provider-row">
              <span class="badge mono">#{i + 1}</span>
              <input class="mono" bind:value={pr.ref} placeholder="provider ref" oninput={syncAdvancedPreview} />
              <input class="mono" bind:value={pr.kind} placeholder="kind" oninput={syncAdvancedPreview} />
              <select bind:value={pr.credential.source} onchange={syncAdvancedPreview}>
                <option value="scope">scope</option>
                <option value="login">login</option>
                <option value="broker">broker</option>
              </select>
              <input class="mono" bind:value={pr.credential.ref} placeholder="credential ref" oninput={syncAdvancedPreview} />
              <input class="mono" bind:value={pr.allowance_id} placeholder="allowance id" oninput={syncAdvancedPreview} />
            </div>
          {/each}
        </div>
      </div>

      <div class="editor-section">
        <div class="panel-head">
          <div>
            <h3>Model Class Routes</h3>
            {#if catalogLoading}
              <span class="muted">Loading OpenRouter model catalog…</span>
            {:else if catalogLoaded}
              <span class="muted mono">
                OpenRouter: {chatModels.length} chat · {decisionModels.length} decision · {embedModels.length} embed (1h cache)
                <button type="button" class="btn-ghost btn-sm" onclick={() => ensureOpenRouterCatalog(true)}>↻</button>
              </span>
            {/if}
          </div>
          <label class="filter-field">
            <span>Default class</span>
            <select bind:value={draftDefaultClass} onchange={syncAdvancedPreview}>
              {#each draftRoutes as cr (cr.cls)}
                <option value={cr.cls}>{cr.cls}</option>
              {/each}
            </select>
          </label>
        </div>

        <div class="routes-editor">
          {#each draftRoutes as cr, clsIdx (cr.cls)}
            <div class="class-block">
              <div class="panel-head">
                <strong class="mono">{cr.cls}</strong>
                <div class="hop-actions">
                  <button type="button" class="btn-ghost btn-sm" onclick={() => addHop(clsIdx)}>+ Fallback hop</button>
                  <button type="button" class="btn-ghost btn-sm" onclick={() => removeClassRoute(clsIdx)} disabled={draftRoutes.length <= 1}>Remove class</button>
                </div>
              </div>
              {#each cr.hops as hop, hopIdx (hopIdx)}
                {@const classOptions: ComboboxOption[] = modelsForClass(cr.cls).map((cm) => ({
                  id: cm.id,
                  name: cm.name,
                  meta: [cm.promptPerM && cm.completionPerM ? `${cm.promptPerM}/${cm.completionPerM}` : "", cm.contextK].filter(Boolean).join(" · "),
                }))}
                <div class="hop-row">
                  <span class="badge">{hopIdx === 0 ? "Primary" : `Fallback ${hopIdx}`}</span>
                  <select bind:value={hop.providerRef} onchange={syncAdvancedPreview}>
                    {#each draftProviders as pr (pr.ref)}
                      <option value={pr.ref}>{pr.ref}</option>
                    {/each}
                  </select>
                  <ModelCombobox
                    bind:value={hop.model}
                    options={classOptions}
                    classFilterLabel={`${cr.cls} models`}
                    placeholder={`Search ${cr.cls} models…`}
                    onChange={syncAdvancedPreview}
                  />
                  {#if isTtsClass(cr.cls)}
                    {@const voices = voicesForTtsModel(hop.model)}
                    <select bind:value={hop.voice} onchange={syncAdvancedPreview} aria-label="TTS voice">
                      <option value="">voice (default)</option>
                      {#each voices as v (v)}
                        <option value={v}>{v}</option>
                      {/each}
                    </select>
                  {:else}
                    <input class="mono" bind:value={hop.cache} placeholder="cache (optional)" oninput={syncAdvancedPreview} />
                  {/if}
                  <div class="hop-actions">
                    <button type="button" class="btn-ghost btn-sm" onclick={() => moveHop(clsIdx, hopIdx, -1)} disabled={hopIdx === 0}>↑</button>
                    <button type="button" class="btn-ghost btn-sm" onclick={() => moveHop(clsIdx, hopIdx, 1)} disabled={hopIdx === cr.hops.length - 1}>↓</button>
                    <button type="button" class="btn-ghost btn-sm" onclick={() => removeHop(clsIdx, hopIdx)} disabled={cr.hops.length <= 1}>×</button>
                  </div>
                </div>
              {/each}
            </div>
          {/each}
        </div>

        <div class="add-class-row">
          <input class="mono" list="suggested-model-classes" bind:value={newClassName} placeholder="Add class (e.g. decision, embedding, tts, stt)" />
          <datalist id="suggested-model-classes">
            {#each SUGGESTED_CLASSES as cls (cls)}
              <option value={cls}></option>
            {/each}
          </datalist>
          <button type="button" class="btn-ghost btn-sm" onclick={addClassRoute}>Add class</button>
        </div>
      </div>

      <div class="editor-section">
        <h3>Budgets &amp; Ceilings (USD)</h3>
        <div class="budget-grid">
          <label class="budget-field">
            <span>Soft budget (USD, optional)</span>
            <input class="mono" bind:value={draftSoftUsd} placeholder="e.g. 0.50" oninput={syncAdvancedPreview} />
          </label>
          <label class="budget-field">
            <span>Hard fuse (USD)</span>
            <input class="mono" bind:value={draftFuseUsd} placeholder="e.g. 1.00" oninput={syncAdvancedPreview} />
          </label>
          <label class="budget-field">
            <span>Wall-time ceiling (seconds)</span>
            <input class="mono" bind:value={draftWallSeconds} placeholder="3600" oninput={syncAdvancedPreview} />
          </label>
        </div>
      </div>

      <div class="editor-section">
        <div class="panel-head">
          <button type="button" class="btn-ghost btn-sm" onclick={() => { advancedOpen = !advancedOpen; if (advancedOpen) syncAdvancedPreview(); }}>
            {advancedOpen ? "Hide Advanced JSON" : "Advanced JSON"}
          </button>
          {#if advancedDirty}
            <span class="muted">Custom JSON edits active</span>
          {/if}
        </div>
        {#if advancedOpen}
          <textarea
            class="mono json-editor"
            bind:value={advancedJson}
            rows="12"
            spellcheck="false"
            oninput={() => (advancedDirty = true)}
          ></textarea>
        {/if}
      </div>

      <div class="drawer-actions">
        <button type="button" class="btn-ghost" onclick={() => (editingProject = null)} disabled={saving}>Cancel</button>
        <button type="button" onclick={saveConfig} disabled={saving}>{saving ? "Saving…" : "Save changes"}</button>
      </div>
    </div>
  </div>
{/if}

<style>
  .project-grid { display: grid; gap: 16px; min-width: 0; }
  .project-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 16px;
    display: grid;
    gap: 12px;
    min-width: 0;
    overflow-wrap: break-word;
  }
  .project-card h3, .editor-section h3 { margin: 0 0 4px; font-size: 14px; color: var(--lung-text); }
  .meta-strip { display: grid; grid-template-columns: repeat(auto-fit, minmax(240px, 1fr)); gap: 12px; }
  .meta-box {
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px 12px;
    display: grid;
    gap: 6px;
  }
  .meta-label { font-size: 11px; text-transform: uppercase; letter-spacing: 0.04em; color: var(--lung-text-muted); }
  .cred-list { display: flex; flex-wrap: wrap; gap: 6px; }
  .banner-ok {
    background: var(--lung-status-ok-bg);
    border: 1px solid var(--lung-status-ok);
    color: var(--lung-status-ok-text);
    padding: 10px 14px;
    border-radius: var(--lung-radius);
  }
  .drawer-backdrop {
    position: fixed;
    inset: 0;
    background: var(--lung-backdrop);
    display: flex;
    justify-content: flex-end;
    z-index: 40;
  }
  .drawer {
    width: min(820px, 100%);
    height: 100%;
    overflow-y: auto;
    background: var(--lung-surface);
    border-left: 1px solid var(--lung-border);
    padding: 20px;
    display: grid;
    align-content: start;
    gap: 16px;
  }
  .editor-section { display: grid; gap: 8px; border-top: 1px solid var(--lung-border); padding-top: 12px; }
  .provider-list, .routes-editor { display: grid; gap: 8px; }
  .provider-row { display: grid; grid-template-columns: auto 1fr 1fr auto 1fr 1fr; gap: 6px; align-items: center; }
  .class-block {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px;
    display: grid;
    gap: 8px;
  }
  .hop-row { display: grid; grid-template-columns: 92px 1fr 1.4fr 1fr auto; gap: 6px; align-items: center; }
  .hop-actions, .add-class-row, .drawer-actions { display: flex; gap: 6px; align-items: center; flex-wrap: wrap; }
  .drawer-actions { justify-content: flex-end; border-top: 1px solid var(--lung-border); padding-top: 12px; }
  .budget-grid { display: grid; grid-template-columns: repeat(auto-fit, minmax(180px, 1fr)); gap: 10px; }
  .budget-field { display: grid; gap: 4px; font-size: 12px; color: var(--lung-text-muted); }
  .json-editor {
    width: 100%;
    background: var(--lung-bg);
    color: var(--lung-text);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 10px;
    resize: vertical;
  }
  @media (max-width: 640px) {
    .provider-row,
    .hop-row {
      grid-template-columns: 1fr;
    }
    .meta-strip {
      grid-template-columns: 1fr;
    }
  }
</style>
