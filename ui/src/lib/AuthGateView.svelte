<script lang="ts">
  import type { OAuthProvider } from "./auth";

  let {
    mode,
    reason,
    supabaseUrl,
    busy,
    authError,
    onLogin,
    onLogout,
  }: {
    mode: "sign-in" | "not-approved";
    reason?: string | null;
    supabaseUrl: string | null;
    busy: boolean;
    authError: string | null;
    onLogin: (provider: OAuthProvider) => void;
    onLogout: () => void;
  } = $props();
</script>

<main class="auth-gate-shell">
  <section class="auth-gate-card" aria-labelledby="auth-gate-title">
    <div class="auth-gate-kicker mono">LUNG OVERSIGHT</div>
    {#if mode === "not-approved"}
      <h1 id="auth-gate-title">Not approved</h1>
      <p class="muted">
        Your account is authenticated, but you do not have an active principal invitation in this workspace.
        Contact a workspace owner to invite or activate your principal.
      </p>
      {#if reason}
        <div class="auth-reason mono">{reason}</div>
      {/if}
      <div class="auth-actions">
        <button type="button" onclick={onLogout} disabled={busy}>
          Sign out &amp; try another account
        </button>
      </div>
    {:else}
      <h1 id="auth-gate-title">Sign in to continue</h1>
      <p class="muted">
        Authenticate with Google or GitHub. Access is restricted to approved workspace principals.
      </p>
      {#if authError}
        <div class="banner-error" role="alert">{authError}</div>
      {/if}
      {#if supabaseUrl}
        <div class="auth-actions">
          <button type="button" onclick={() => onLogin("google")} disabled={busy}>
            Continue with Google
          </button>
          <button type="button" class="btn-ghost" onclick={() => onLogin("github")} disabled={busy}>
            Continue with GitHub
          </button>
        </div>
      {:else}
        <div class="banner-error" role="alert">
          Supabase Auth URL is not configured on the gateway.
        </div>
      {/if}
    {/if}
  </section>
</main>

<style>
  .auth-gate-shell {
    min-height: 100vh;
    display: grid;
    place-items: center;
    padding: 24px;
    background: var(--lung-bg);
  }
  .auth-gate-card {
    width: min(440px, 100%);
    background: var(--lung-surface);
    border: 1px solid var(--lung-border);
    border-radius: var(--lung-radius);
    padding: 24px;
    display: grid;
    gap: 14px;
  }
  .auth-gate-kicker {
    font-size: 11px;
    letter-spacing: 0.08em;
    color: var(--lung-text-subtle);
  }
  .auth-gate-card h1 {
    margin: 0;
    font-size: 20px;
    color: var(--lung-text);
  }
  .auth-gate-card p {
    margin: 0;
    line-height: 1.5;
  }
  .auth-reason {
    padding: 8px 10px;
    border-radius: var(--lung-radius-sm);
    background: var(--lung-surface-muted);
    border: 1px solid var(--lung-border);
    color: var(--lung-text-muted);
    font-size: 12px;
  }
  .auth-actions {
    display: flex;
    flex-wrap: wrap;
    gap: 10px;
    padding-top: 4px;
  }
</style>
