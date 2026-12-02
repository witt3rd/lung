<script lang="ts">
  import type { CaseNarrative } from "./gateway";
  import Markdown from "./Markdown.svelte";

  let {
    narrative,
    label = "Work Unit",
    onSelectMention,
  }: {
    narrative: CaseNarrative;
    label?: string;
    onSelectMention?: (kind: "initiative" | "incident" | "item" | "commit", id: string) => void;
  } = $props();

  const SLOTS = ["Symptom", "Root Cause", "Action", "Prevention"] as const;

  const isIncidentCase = $derived(label === "Self-Healing Case" || label === "Blocked Case");

  const caseSteps = $derived.by(() => {
    const stages = narrative.stages ?? [];
    if (stages.length === 0) return [];
    if (!isIncidentCase) {
      return stages.map((st) => ({
        slot: st.stage,
        tone: st.tone,
        title: st.title || "—",
        detail: st.detail ?? "",
        rawStage: st.stage,
      }));
    }
    const bySlot = new Map<string, typeof stages[number]>();
    const unmatched: typeof stages = [];
    for (const st of stages) {
      const lower = st.stage.toLowerCase();
      if (lower.includes("symptom") || lower.includes("detect") || lower.includes("block") || lower.includes("fail")) {
        if (!bySlot.has("Symptom")) { bySlot.set("Symptom", st); continue; }
      }
      if (lower.includes("root") || lower.includes("cause") || lower.includes("investigat")) {
        if (!bySlot.has("Root Cause")) { bySlot.set("Root Cause", st); continue; }
      }
      if (lower.includes("action") || lower.includes("remediat") || lower.includes("fix") || lower.includes("restart")) {
        if (!bySlot.has("Action")) { bySlot.set("Action", st); continue; }
      }
      if (lower.includes("prevent") || lower.includes("resolv") || lower.includes("land") || lower.includes("verif")) {
        if (!bySlot.has("Prevention")) { bySlot.set("Prevention", st); continue; }
      }
      unmatched.push(st);
    }
    return SLOTS.map((slot, idx) => {
      const matched = bySlot.get(slot) ?? unmatched[idx] ?? null;
      return {
        slot,
        tone: matched ? matched.tone : ("neutral" as const),
        title: matched?.title ?? "—",
        detail: matched?.detail ?? "",
        rawStage: matched?.stage ?? slot,
      };
    }).filter((entry) => entry.title !== "—" || entry.detail !== "");
  });

  function badgeClass(tone: string): string {
    if (tone === "ready") return "progress";
    if (tone === "blocked") return "failure";
    if (tone === "running") return "running";
    if (tone === "warn") return "cost";
    return "";
  }
</script>

<section class="case-card" aria-label="Self-healing case narrative">
  <div class="case-head">
    <span class="badge insight">{label}</span>
    <span class="case-headline">{narrative.headline}</span>
  </div>

  {#if narrative.summary}
    <div class="case-summary muted">
      <Markdown text={narrative.summary} />
    </div>
  {/if}

  {#if caseSteps.length > 0}
    <ol class="case-ladder">
      {#each caseSteps as step, idx (`${step.slot}-${idx}`)}
        <li class="case-step">
          <div class="case-step-head">
            <span class="badge {badgeClass(step.tone)}">{step.slot}</span>
            {#if step.rawStage.toLowerCase() !== step.slot.toLowerCase()}
              <span class="muted mono">{step.rawStage}</span>
            {/if}
          </div>
          <div class="case-step-title"><Markdown text={step.title} /></div>
          {#if step.detail}
            <div class="case-step-detail muted mono"><Markdown text={step.detail} /></div>
          {/if}
        </li>
      {/each}
    </ol>
  {/if}

  {#if narrative.mentions.length > 0}
    <div class="case-mentions">
      {#each narrative.mentions as m (`${m.kind}-${m.id}`)}
        {#if onSelectMention && (m.kind === "item" || m.kind === "incident" || m.kind === "initiative")}
          <button type="button" class="btn-ghost btn-sm mono" onclick={() => onSelectMention?.(m.kind, m.id)}>
            {m.kind}: {m.label}
          </button>
        {:else}
          <span class="badge mono">{m.kind}: {m.label}</span>
        {/if}
      {/each}
    </div>
  {/if}
</section>

<style>
  .case-card {
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 12px 14px;
    display: grid;
    gap: 10px;
    min-width: 0;
  }
  .case-head {
    display: flex;
    align-items: center;
    flex-wrap: wrap;
    gap: 8px;
  }
  .case-headline {
    font-size: 13px;
    font-weight: 600;
    color: var(--lung-text);
  }
  .case-summary {
    font-size: 12px;
  }
  .case-ladder {
    list-style: none;
    margin: 0;
    padding: 0;
    display: grid;
    grid-template-columns: repeat(auto-fit, minmax(170px, 1fr));
    gap: 8px;
  }
  .case-step {
    background: var(--lung-bg);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    padding: 8px 10px;
    display: grid;
    gap: 4px;
    align-content: start;
    min-width: 0;
  }
  .case-step-head {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 6px;
    flex-wrap: wrap;
    font-size: 11px;
  }
  .case-step-title {
    font-size: 12px;
    font-weight: 500;
    color: var(--lung-text);
  }
  .case-step-detail {
    font-size: 11px;
  }
  .case-mentions {
    display: flex;
    flex-wrap: wrap;
    gap: 6px;
  }
</style>
