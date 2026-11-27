<script lang="ts">
  import { renderMarkdown } from "./markdown";

  let {
    text = "",
    class: className = "",
  }: {
    text?: string | null;
    class?: string;
  } = $props();

  const html = $derived(renderMarkdown(text ?? ""));
</script>

{#if html}
  <div class="markdown {className}">
    {@html html}
  </div>
{/if}
