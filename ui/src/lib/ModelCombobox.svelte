<script lang="ts">
  export interface ComboboxOption {
    id: string;
    name: string;
    meta?: string;
  }

  interface Props {
    value: string;
    options: readonly ComboboxOption[];
    placeholder?: string;
    classFilterLabel?: string;
    onChange?: (next: string) => void;
  }

  let {
    value = $bindable(""),
    options,
    placeholder = "Search models…",
    classFilterLabel = "",
    onChange,
  }: Props = $props();

  let open = $state(false);
  let activeIdx = $state(0);
  let containerEl: HTMLDivElement | undefined = $state();

  const filtered = $derived.by(() => {
    const q = value.trim().toLowerCase();
    if (!q) return options.slice(0, 60);
    const tokens = q.split(/\s+/).filter(Boolean);
    const exactOrPrefix: ComboboxOption[] = [];
    const contains: ComboboxOption[] = [];
    for (const opt of options) {
      const hay = `${opt.id} ${opt.name}`.toLowerCase();
      if (!tokens.every((t) => hay.includes(t))) continue;
      if (opt.id.toLowerCase().startsWith(q)) exactOrPrefix.push(opt);
      else contains.push(opt);
    }
    return [...exactOrPrefix, ...contains].slice(0, 60);
  });

  const activeOption = $derived(filtered[activeIdx] ?? null);

  function selectOption(opt: ComboboxOption) {
    value = opt.id;
    open = false;
    activeIdx = 0;
    onChange?.(opt.id);
  }

  function handleInput(e: Event) {
    value = (e.currentTarget as HTMLInputElement).value;
    open = true;
    activeIdx = 0;
    onChange?.(value);
  }

  function handleKeydown(e: KeyboardEvent) {
    if (!open && (e.key === "ArrowDown" || e.key === "ArrowUp")) {
      open = true;
      activeIdx = 0;
      e.preventDefault();
      return;
    }
    if (!open) return;
    if (e.key === "ArrowDown") {
      e.preventDefault();
      if (filtered.length > 0) activeIdx = (activeIdx + 1) % filtered.length;
    } else if (e.key === "ArrowUp") {
      e.preventDefault();
      if (filtered.length > 0) activeIdx = (activeIdx - 1 + filtered.length) % filtered.length;
    } else if (e.key === "Enter" && activeOption) {
      e.preventDefault();
      selectOption(activeOption);
    } else if (e.key === "Escape") {
      e.preventDefault();
      open = false;
    }
  }

  function handleWindowClick(e: MouseEvent) {
    if (!open) return;
    if (containerEl && e.target instanceof Node && !containerEl.contains(e.target)) {
      open = false;
    }
  }
</script>

<svelte:window onclick={handleWindowClick} />

<div bind:this={containerEl} class="mc-wrap">
  <input
    type="text"
    class="mc-input mono"
    {value}
    {placeholder}
    role="combobox"
    aria-expanded={open}
    aria-autocomplete="list"
    onfocus={() => {
      open = true;
      activeIdx = 0;
    }}
    oninput={handleInput}
    onkeydown={handleKeydown}
  />

  {#if open}
    <div class="mc-popover" role="listbox">
      {#if filtered.length === 0}
        <div class="mc-empty">No matching {classFilterLabel || "models"} (press Enter to keep custom ID)</div>
      {:else}
        <ul class="mc-list">
          {#each filtered as opt, idx (opt.id)}
            {@const isActive = idx === activeIdx}
            <li>
              <button
                type="button"
                role="option"
                aria-selected={isActive}
                class="mc-item"
                class:mc-active={isActive}
                onmouseenter={() => (activeIdx = idx)}
                onmousedown={(e) => {
                  e.preventDefault();
                  selectOption(opt);
                }}
              >
                <span class="mc-arrow" aria-hidden="true">{isActive ? "→" : ""}</span>
                <span class="mc-id mono">{opt.id}</span>
                {#if opt.meta}
                  <span class="mc-meta mono">{opt.meta}</span>
                {/if}
              </button>
            </li>
          {/each}
        </ul>
        <div class="mc-footer">
          <span class="mono">({Math.min(activeIdx + 1, filtered.length)}/{filtered.length}{options.length > filtered.length ? ` of ${options.length}` : ""})</span>
          {#if activeOption}
            <span class="mc-footer-name">{activeOption.name}</span>
          {/if}
        </div>
      {/if}
    </div>
  {/if}
</div>

<style>
  .mc-wrap {
    position: relative;
    min-width: 0;
    width: 100%;
  }
  .mc-input {
    width: 100%;
    padding: 5px 8px;
    font-size: 12px;
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-surface);
    color: var(--lung-text);
  }
  .mc-popover {
    position: absolute;
    top: calc(100% + 4px);
    left: 0;
    min-width: 100%;
    width: max-content;
    max-width: min(520px, 85vw);
    z-index: 60;
    border: 1px solid var(--lung-border-strong);
    border-radius: var(--lung-radius-sm);
    background: var(--lung-surface);
    box-shadow: var(--lung-shadow);
    overflow: hidden;
  }
  .mc-list {
    list-style: none;
    margin: 0;
    padding: 4px 0;
    max-height: 240px;
    overflow-y: auto;
  }
  .mc-item {
    display: flex;
    align-items: baseline;
    gap: 6px;
    width: 100%;
    padding: 5px 10px;
    border: none;
    background: transparent;
    color: var(--lung-text);
    text-align: left;
    font-size: 12px;
    cursor: pointer;
  }
  .mc-item.mc-active {
    background: var(--lung-bg);
    color: var(--lung-accent);
  }
  .mc-arrow {
    width: 12px;
    flex-shrink: 0;
    font-weight: 700;
  }
  .mc-id {
    font-weight: 500;
    white-space: nowrap;
  }
  .mc-meta {
    margin-left: auto;
    font-size: 10.5px;
    color: var(--lung-text-muted);
    white-space: nowrap;
    padding-left: 10px;
  }
  .mc-footer {
    display: flex;
    align-items: center;
    gap: 10px;
    padding: 5px 10px;
    border-top: 1px solid var(--lung-border);
    background: var(--lung-bg);
    font-size: 11px;
    color: var(--lung-text-muted);
  }
  .mc-footer-name {
    overflow: hidden;
    text-overflow: ellipsis;
    white-space: nowrap;
    color: var(--lung-text);
  }
  .mc-empty {
    padding: 10px 12px;
    font-size: 12px;
    color: var(--lung-text-muted);
  }
</style>
