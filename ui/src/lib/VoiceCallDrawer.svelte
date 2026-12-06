<script lang="ts">
  import { GatewayClient, GatewayError } from "./gateway";

  let {
    client,
    profile = "steward",
    project = null,
    sessionId = null,
    onSessionStarted,
    onCallStateChange,
  }: {
    client: GatewayClient;
    profile?: "steward" | "product_user";
    project?: string | null;
    sessionId?: string | null;
    onSessionStarted?: (sessionId: string) => void;
    onCallStateChange?: (state: "idle" | "connecting" | "live" | "ended" | "error") => void;
  } = $props();

  type CallState = "idle" | "connecting" | "live" | "ended" | "error";

  let callState = $state<CallState>("idle");
  let muted = $state(false);
  let errorText = $state<string | null>(null);
  let lkRoom: {
    disconnect: () => Promise<void>;
    localParticipant?: { setMicrophoneEnabled: (v: boolean) => Promise<unknown> };
  } | null = null;
  let audioEl = $state<HTMLAudioElement | null>(null);

  function setState(next: CallState) {
    callState = next;
    onCallStateChange?.(next);
  }

  async function startCall() {
    if (callState === "connecting" || callState === "live") return;
    setState("connecting");
    errorText = null;
    try {
      const tok = await client.voiceToken({ profile, project, session_id: sessionId });
      onSessionStarted?.(tok.session_id);

      const lkModName = "livekit-client";
      const lk = (await import(/* @vite-ignore */ lkModName).catch(() => null)) as {
        Room?: new () => {
          connect: (url: string, token: string) => Promise<void>;
          disconnect: () => Promise<void>;
          on: (ev: string, fn: (...args: unknown[]) => void) => void;
          localParticipant: { setMicrophoneEnabled: (v: boolean) => Promise<unknown> };
        };
      } | null;

      if (!lk?.Room) {
        errorText = `Voice SDK missing in web bundle (room ${tok.room_name}).`;
        setState("error");
        return;
      }

      const room = new lk.Room();
      room.on("trackSubscribed", (track: unknown) => {
        const t = track as { kind?: string; attach?: (el?: HTMLMediaElement) => HTMLMediaElement };
        if (t?.kind === "audio" && t.attach && audioEl) {
          t.attach(audioEl);
          void audioEl.play().catch(() => {});
        }
      });
      room.on("disconnected", () => {
        lkRoom = null;
        setState("ended");
      });
      // Unlock mobile browser audio playback inside the click user-gesture before connecting
      if (audioEl) {
        audioEl.muted = false;
        void audioEl.play().catch(() => {});
      }
      await room.connect(tok.url, tok.token);
      if (typeof (room as unknown as { startAudio?: () => Promise<void> }).startAudio === "function") {
        await (room as unknown as { startAudio: () => Promise<void> }).startAudio().catch(() => {});
      }
      await room.localParticipant.setMicrophoneEnabled(true);
      lkRoom = room;
      muted = false;
      setState("live");
    } catch (err) {
      errorText =
        err instanceof GatewayError
          ? `${err.code}: ${err.message}`
          : err instanceof Error
            ? err.message
            : String(err);
      setState("error");
    }
  }

  async function toggleMute() {
    if (!lkRoom?.localParticipant) return;
    const next = !muted;
    await lkRoom.localParticipant.setMicrophoneEnabled(!next);
    muted = next;
  }

  async function hangUp() {
    if (lkRoom) {
      await lkRoom.disconnect().catch(() => {});
      lkRoom = null;
    }
    setState("ended");
  }

  $effect(() => {
    return () => {
      if (lkRoom) {
        void lkRoom.disconnect().catch(() => {});
        lkRoom = null;
      }
    };
  });
</script>

<span class="voice-inline-wrap">
  <audio bind:this={audioEl} autoplay playsinline></audio>
  {#if callState === "live"}
    <button
      type="button"
      class="voice-icon-btn"
      class:voice-muted={muted}
      aria-label={muted ? "Unmute microphone" : "Mute microphone"}
      title={muted ? "Unmute microphone" : "Mute microphone"}
      onclick={toggleMute}
    >
      {#if muted}
        <svg viewBox="0 0 24 24" class="voice-svg" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
          <line x1="2" y1="2" x2="22" y2="22" />
          <path d="M18.89 13.23A7.12 7.12 0 0 0 19 12v-2" />
          <path d="M5 10v2a7 7 0 0 0 12 5" />
          <path d="M15 9.34V5a3 3 0 0 0-5.68-1.33" />
          <path d="M9 9v3a3 3 0 0 0 5.12 2.12" />
          <line x1="12" y1="19" x2="12" y2="22" />
        </svg>
      {:else}
        <svg viewBox="0 0 24 24" class="voice-svg" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
          <path d="M12 2a3 3 0 0 0-3 3v7a3 3 0 0 0 6 0V5a3 3 0 0 0-3-3Z" />
          <path d="M19 10v2a7 7 0 0 1-14 0v-2" />
          <line x1="12" y1="19" x2="12" y2="22" />
        </svg>
      {/if}
    </button>
    <button
      type="button"
      class="voice-icon-btn voice-live"
      aria-label="Hang up voice call"
      title="Hang up voice call"
      onclick={hangUp}
    >
      <svg viewBox="0 0 24 24" class="voice-svg" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
        <path d="M10.68 13.31a16 16 0 0 0 3.41 2.6l1.27-1.27a2 2 0 0 1 2.11-.45 12.84 12.84 0 0 0 2.81.7 2 2 0 0 1 1.72 2v3a2 2 0 0 1-2.18 2 19.79 19.79 0 0 1-8.63-3.07 19.42 19.42 0 0 1-3.33-2.67m-2.67-3.34a19.79 19.79 0 0 1-3.07-8.63A2 2 0 0 1 4.11 2h3a2 2 0 0 1 2 1.72 12.84 12.84 0 0 0 .7 2.81 2 2 0 0 1-.45 2.11L8.09 9.91" />
        <line x1="22" y1="2" x2="2" y2="22" />
      </svg>
    </button>
  {:else if callState === "connecting"}
    <button
      type="button"
      class="voice-icon-btn voice-connecting"
      aria-label="Connecting voice call"
      title="Connecting voice call…"
      disabled
    >
      <svg viewBox="0 0 24 24" class="voice-svg" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
        <path d="M22 16.92v3a2 2 0 0 1-2.18 2 19.79 19.79 0 0 1-8.63-3.07 19.5 19.5 0 0 1-6-6 19.79 19.79 0 0 1-3.07-8.67A2 2 0 0 1 4.11 2h3a2 2 0 0 1 2 1.72 12.84 12.84 0 0 0 .7 2.81 2 2 0 0 1-.45 2.11L8.09 9.91a16 16 0 0 0 6 6l1.27-1.27a2 2 0 0 1 2.11-.45 12.84 12.84 0 0 0 2.81.7A2 2 0 0 1 22 16.92z" />
      </svg>
    </button>
  {:else}
    <button
      type="button"
      class="voice-icon-btn"
      class:voice-error={callState === "error"}
      aria-label="Start voice call"
      title={errorText ? `Voice error: ${errorText} (click to retry)` : "Start voice call"}
      onclick={startCall}
    >
      <svg viewBox="0 0 24 24" class="voice-svg" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">
        <path d="M22 16.92v3a2 2 0 0 1-2.18 2 19.79 19.79 0 0 1-8.63-3.07 19.5 19.5 0 0 1-6-6 19.79 19.79 0 0 1-3.07-8.67A2 2 0 0 1 4.11 2h3a2 2 0 0 1 2 1.72 12.84 12.84 0 0 0 .7 2.81 2 2 0 0 1-.45 2.11L8.09 9.91a16 16 0 0 0 6 6l1.27-1.27a2 2 0 0 1 2.11-.45 12.84 12.84 0 0 0 2.81.7A2 2 0 0 1 22 16.92z" />
      </svg>
    </button>
  {/if}
</span>

<style>
  .voice-inline-wrap {
    display: inline-flex;
    align-items: center;
    gap: 6px;
  }
  .voice-icon-btn {
    display: inline-flex;
    align-items: center;
    justify-content: center;
    width: 32px;
    height: 32px;
    padding: 0;
    border-radius: var(--lung-radius-sm, 6px);
    background: transparent;
    color: var(--lung-text-muted, currentColor);
    border: 1px solid var(--lung-border, currentColor);
    cursor: pointer;
    flex-shrink: 0;
  }
  .voice-icon-btn:hover:not(:disabled) {
    background: var(--lung-surface-muted, transparent);
    color: var(--lung-text, currentColor);
    border-color: var(--lung-border-strong, currentColor);
    opacity: 1;
  }
  .voice-svg {
    width: 16px;
    height: 16px;
  }
  .voice-live {
    background: var(--lung-semantic-failure, var(--lung-status-blocked, crimson));
    border-color: var(--lung-semantic-failure, var(--lung-status-blocked, crimson));
    color: var(--lung-bg, white);
  }
  .voice-live:hover:not(:disabled) {
    opacity: 0.9;
  }
  .voice-muted {
    background: var(--lung-status-warn-bg, transparent);
    border-color: var(--lung-status-warn, currentColor);
    color: var(--lung-status-warn, currentColor);
  }
  .voice-connecting {
    border-color: var(--lung-semantic-progress, currentColor);
    color: var(--lung-semantic-progress, currentColor);
    animation: voice-pulse 1.2s ease-in-out infinite;
  }
  .voice-error {
    border-color: var(--lung-status-blocked, currentColor);
    color: var(--lung-status-blocked, currentColor);
  }
  @keyframes voice-pulse {
    0%, 100% { opacity: 1; }
    50% { opacity: 0.45; }
  }
</style>
