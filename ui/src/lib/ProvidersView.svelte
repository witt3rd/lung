<script lang="ts">
  import type { ProjectProviders, RouteHop } from "./gateway";

  let {
    projects,
    onEdit,
  }: {
    projects: ProjectProviders[] | null;
    onEdit: (proj: ProjectProviders) => void;
  } = $props();

  function routeRows(proj: ProjectProviders): Array<{ cls: string; primary: string; fallback: string }> {
    const out: Array<{ cls: string; primary: string; fallback: string }> = [];
    for (const [cls, val] of Object.entries(proj.models)) {
      if (!Array.isArray(val) || val.length === 0) continue;
      const hops = val as RouteHop[];
      const primary = `${hops[0].providerRef}/${hops[0].model}`;
      const fallback = hops.length > 1 ? hops.slice(1).map((h) => `${h.providerRef}/${h.model}`).join(" → ") : "—";
      out.push({ cls, primary, fallback });
    }
    return out;
  }
</script>

<section class="panel">
  <div class="panel-head">
    <div>
      <h2>Providers &amp; Models</h2>
      <p class="muted">Model routing per project (class, primary route, fallback chain).</p>
    </div>
  </div>

  {#if !projects}
    <p class="muted">Loading provider configuration…</p>
  {:else if projects.length === 0}
    <p class="muted">No provider configurations found.</p>
  {:else}
    <div class="project-grid">
      {#each projects as proj (proj.project_id)}
        <article class="project-card">
          <div class="panel-head">
            <div>
              <h3>{proj.project}</h3>
              <div class="muted">
                {proj.providers.map((p) => `${p.ref} (${p.kind})`).join(", ") || "No providers"}
              </div>
            </div>
            <button type="button" class="btn-ghost btn-sm" onclick={() => onEdit(proj)}>Edit</button>
          </div>

          <div class="table-wrap">
            <table>
            <thead>
              <tr><th>Class</th><th>Primary</th><th>Fallback</th></tr>
            </thead>
            <tbody>
              {#each routeRows(proj) as row (row.cls)}
                <tr>
                  <td class="mono">{row.cls}</td>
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

<style>
  .project-grid {
    display: grid;
    gap: 16px;
    min-width: 0;
  }
  .project-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: 6px;
    padding: 16px;
    display: grid;
    gap: 12px;
    min-width: 0;
    overflow-wrap: anywhere;
    word-break: break-word;
  }
  .project-card h3 {
    margin: 0 0 2px;
    font-size: 15px;
    color: var(--lung-text);
  }
</style>
