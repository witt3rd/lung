<script lang="ts">
  import type { Snippet } from "svelte";

  type TextSegment =
    | { kind: "text"; value: string }
    | { kind: "code"; lang: string; value: string };

  let {
    role,
    content = "",
    timestamp = null,
    author = null,
    children,
  }: {
    role: "user" | "assistant" | "notice" | "system";
    content?: string;
    timestamp?: number | string | null;
    author?: string | null;
    children?: Snippet;
  } = $props();

  const segments = $derived.by((): TextSegment[] => {
    if (!content) return [];
    const parts: TextSegment[] = [];
    const lines = content.split("\n");
    let inCode = false;
    let codeLang = "";
    let buf: string[] = [];

    for (const line of lines) {
      if (!inCode && line.startsWith("```")) {
        if (buf.length > 0) {
          parts.push({ kind: "text", value: buf.join("\n") });
          buf = [];
        }
        inCode = true;
        codeLang = line.slice(3).trim();
      } else if (inCode && line.startsWith("```")) {
        parts.push({ kind: "code", lang: codeLang, value: buf.join("\n") });
        buf = [];
        inCode = false;
        codeLang = "";
      } else {
        buf.push(line);
      }
    }
    if (buf.length > 0) {
      parts.push(inCode ? { kind: "code", lang: codeLang, value: buf.join("\n") } : { kind: "text", value: buf.join("\n") });
    }
    return parts;
  });

  const formattedTime = $derived.by(() => {
    if (timestamp === null || timestamp === undefined || timestamp === "") return null;
    if (typeof timestamp === "number") return new Date(timestamp).toLocaleTimeString();
    return timestamp;
  });

  const roleLabel = $derived(
    author ?? (role === "user" ? "You" : role === "assistant" ? "Assistant" : role === "notice" ? "Notice" : "System"),
  );
</script>

<article class="ae-msg ae-msg-{role}">
  <header class="ae-msg-head">
    <span class="ae-msg-role">{roleLabel}</span>
    {#if formattedTime}
      <time class="ae-msg-time">{formattedTime}</time>
    {/if}
  </header>

  {#if segments.length > 0}
    <div class="ae-msg-body">
      {#each segments as seg, i (i)}
        {#if seg.kind === "code"}
          <pre class="ae-code"><code>{seg.value}</code></pre>
        {:else}
          <div class="ae-prose">{seg.value}</div>
        {/if}
      {/each}
    </div>
  {/if}

  {#if children}
    <div class="ae-msg-extra">
      {@render children()}
    </div>
  {/if}
</article>

<style>
  .ae-msg {
    display: grid;
    gap: 8px;
    padding: 12px 14px;
    border-radius: var(--ui-radius, var(--lung-radius));
    border: 1px solid var(--ui-border, var(--lung-border));
    background: var(--ui-surface, var(--lung-surface));
    min-width: 0;
  }
  .ae-msg-user {
    background: var(--ui-surface-muted, var(--lung-surface-muted));
    border-color: var(--ui-accent, var(--lung-accent));
    margin-left: 28px;
  }
  .ae-msg-assistant {
    margin-right: 28px;
  }
  .ae-msg-notice,
  .ae-msg-system {
    background: transparent;
    border-style: dashed;
    font-size: 13px;
  }
  .ae-msg-head {
    display: flex;
    justify-content: space-between;
    align-items: center;
    gap: 8px;
    font-size: 12px;
  }
  .ae-msg-role {
    font-weight: 650;
    color: var(--ui-text, var(--lung-text));
  }
  .ae-msg-time {
    color: var(--ui-text-muted, var(--lung-text-muted));
    font-size: 11px;
  }
  .ae-msg-body {
    display: grid;
    gap: 8px;
    min-width: 0;
  }
  .ae-prose {
    white-space: pre-wrap;
    overflow-wrap: anywhere;
    word-break: break-word;
    line-height: 1.5;
  }
  .ae-code {
    margin: 0;
    padding: 10px 12px;
    background: var(--ui-bg, var(--lung-bg));
    border: 1px solid var(--ui-border, var(--lung-border));
    border-radius: 6px;
    overflow-x: auto;
    white-space: pre-wrap;
    overflow-wrap: anywhere;
    font-family: var(--ui-font-mono, var(--lung-font-mono));
    font-size: 12px;
  }
  .ae-msg-extra {
    display: grid;
    gap: 8px;
  }
</style>
