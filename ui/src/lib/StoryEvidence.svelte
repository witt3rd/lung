<script lang="ts">
  import { GatewayError, formatPicoUsd, type GatewayClient } from './gateway';

  let { client, project, goal, epic, story, revision, generation, openInitiative }: {
    client: GatewayClient; project: string; goal: string; epic: string; story: string;
    revision: string; generation: number; openInitiative: (id: string) => void;
  } = $props();
  let request = $state.raw<ReturnType<GatewayClient['storyEvidence']> | null>(null);
</script>

<button type="button" class="btn-ghost btn-sm" aria-expanded={request !== null}
  onclick={() => request = request ? null : client.storyEvidence(project, goal, epic, story, revision, generation)}>
  {request ? 'Hide work and assessment history' : 'View work and assessment history'}
</button>
{#if request}
  {#await request}
    <p role="status">Reading published assessments and assignment records…</p>
  {:then data}
    <section aria-label="Engineering work">
      <h3>Engineering work · {data.work.length}</h3>
      {#each data.work as w (w.id)}
        <details>
          <summary>{w.item} · {w.status} · {w.link === 'explicit' ? 'Explicit link' : 'Matching ID only'}</summary>
          <button type="button" class="btn-ghost btn-sm" onclick={() => openInitiative(w.initiativeId)}>{w.initiative}</button>
          <p>{w.criterion}</p>
          {#each w.attempts as a}
            <p><strong>#{a.message} · generation {a.generation}</strong> · {a.outcome ?? 'Unknown'} · {a.kind ?? '—'}<br />
              Reported cost: {a.spend === null ? 'Unknown' : formatPicoUsd(a.spend)}{a.spend !== null && !a.exact ? ' (partial or unconfirmed)' : ''}</p>
            {#if a.commit}<p>Reported commit: <code>{a.commit}</code></p>{/if}
          {:else}
            <p>No matching archived attempts for this criterion.</p>
          {/each}
        </details>
      {:else}
        <p>No matching assignments in the current records. Earlier or unlinked work may exist.</p>
      {/each}
      {#if data.work.length}<p class="muted">Matching IDs are leads, not confirmed links. Reported costs are not a settled bill.</p>{/if}
    </section>
    <section aria-label="Assessment history">
      <h3>Assessment history · {data.publications.length} {data.publications.length === 1 ? 'publication' : 'publications'}</h3>
      <p class="muted">Newest first. A repeated verdict is not another review. Assessor identities are declared by the publisher.</p>
      {#each data.publications.slice().reverse() as publication (publication.generation)}
        {@const s = publication.story}
        <details open={publication.generation === generation}>
          <summary>{publication.generation === generation ? 'Current' : `Generation ${publication.generation}`} · {s?.verdict ?? 'Absent from this publication'}</summary>
          <p>Published at <code>{publication.revision}</code></p>
          {#if s}
            {#if publication.generation !== generation}
              <p>{s.title}</p>
              {#if s.scope}<p>Scope: {s.scope}</p>{/if}
              <p><strong>Done when:</strong> {s.done}</p>
              <p>{s.evidence}</p>
              {#if s.qualification}<p>{s.qualification}</p>{/if}
            {/if}
            {#if s.assessment}
              {@const a = s.assessment}
              <p><strong>{a.assessor}</strong> assessed {a.producer}’s work · {a.date}</p>
              <p>Product tested: <code>{a.product}</code></p>
              <p><strong>{a.result}:</strong> {a.observation}</p>
              <p>Control: {a.control}</p><p>Independence: {a.basis}</p><p>Source: {a.ref}</p>
            {:else}
              <p class="muted">Unattributed · no structured assessor record.</p>
            {/if}
          {/if}
        </details>
      {/each}
    </section>
  {:catch err}
    <p role="alert">{err instanceof GatewayError && err.status === 409 ? 'Publication changed. Reload the objective.' : 'Evidence unavailable. Check the local operator gateway and reopen this section.'}</p>
  {/await}
{/if}

<style>
  section { border-left: 2px solid var(--lung-border); padding-left: 1rem; margin: 1rem 0; overflow-wrap: anywhere; }
  summary { cursor: pointer; padding: .5rem 0; }
  p { white-space: pre-line; }
</style>
