<script lang="ts">
  import { GatewayClient, GatewayError } from "./gateway";

  let {
    client,
    open = false,
    profile = "steward",
    project = null,
    sessionId = null,
    onClose,
    onSessionStarted,
  }: {
    client: GatewayClient;
    open?: boolean;
    profile?: "steward" | "product_user";
    project?: string | null;
    sessionId?: string | null;
    onClose: () => void;
    onSessionStarted?: (sessionId: string) => void;
  } = $props();

  type CallState = "idle" | "connecting" | "live" | "ended" | "error";

  let callState = $state<CallState>("idle");
  let statusText = $state("Ready to connect via WebRTC.");
  let muted = $state(false);
  let roomName = $state<string | null>(null);
  let activeSessionId = $state<string | null>(null);
  let errorText = $state<string | null>(null);
  let lkRoom: { disconnect: () => Promise<void>; localParticipant?: { setMicrophoneEnabled: (v: boolean) => Promise<unknown> } } | null = null;
  let audioEl = $state<HTMLAudioElement | null>(null);

  async function startCall() {
    if (callState === "connecting" || callState === "live") return;
    callState = "connecting";
    errorText = null;
    statusText = "Requesting voice session token…";
    try {
      const tok = await client.voiceToken({ profile, project, session_id: sessionId });
      roomName = tok.room_name;
      activeSessionId = tok.session_id;
      onSessionStarted?.(tok.session_id);
      statusText = `Connecting to ${tok.room_name}…`;

      // Dynamic import keeps livekit-client optional for deployments without WebRTC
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
        callState = "error";
        errorText = `Voice token minted for room "${tok.room_name}", but "livekit-client" is not installed in this web bundle.`;
        statusText = "Client SDK missing.";
        return;
      }

      const room = new lk.Room();
      room.on("trackSubscribed", (track: unknown) => {
        const t = track as { kind?: string; attach?: (el?: HTMLMediaElement) => HTMLMediaElement };
        if (t?.kind === "audio" && t.attach && audioEl) {
          t.attach(audioEl);
        }
      });
      room.on("disconnected", () => {
        callState = "ended";
        statusText = "Call ended. Full transcript is saved in chat history.";
        lkRoom = null;
      });
      await room.connect(tok.url, tok.token);
      await room.localParticipant.setMicrophoneEnabled(true);
      lkRoom = room;
      muted = false;
      callState = "live";
      statusText = "Live — speak naturally (interrupt anytime).";
    } catch (err) {
      callState = "error";
      errorText = err instanceof GatewayError ? `${err.code}: ${err.message}` : err instanceof Error ? err.message : String(err);
      statusText = "Could not start voice call.";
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
    callState = "ended";
    statusText = "Call ended.";
  }

  async function handleClose() {
    if (callState === "live" || callState === "connecting") await hangUp();
    callState = "idle";
    errorText = null;
    onClose();
  }
</script>

{#if open}
  <div class="voice-backdrop" role="dialog" aria-modal="true" aria-label="Voice Call">
    <div class="voice-card">
      <div class="voice-head">
        <div>
          <span class="badge insight">{profile === "steward" ? "Steward Voice" : "Voice Assistant"}</span>
          {#if project}
            <span class="badge mono">{project}</span>
          {/if}
          <h3>Live Voice Session</h3>
        </div>
        <button type="button" class="btn-ghost btn-sm" onclick={handleClose}>Close</button>
      </div>

      <p class="muted">{statusText}</p>
      {#if roomName}
        <p class="muted mono" style="font-size: 12px;">room: {roomName} · session: {activeSessionId}</p>
      {/if}
      {#if errorText}
        <div class="banner-error" role="alert">{errorText}</div>
      {/if}

      <audio bind:this={audioEl} autoplay></audio>

      <div class="voice-actions">
        {#if callState === "idle" || callState === "ended" || callState === "error"}
          <button type="button" onclick={startCall}>Start Voice Call</button>
        {:else if callState === "connecting"}
          <button type="button" disabled>Connecting…</button>
        {:else if callState === "live"}
          <button type="button" class="btn-ghost" onclick={toggleMute}>{muted ? "Unmute Mic" : "Mute Mic"}</button>
          <button type="button" class="btn-danger" onclick={hangUp}>Hang Up</button>
        {/if}
      </div>
    </div>
  </div>
{/if}

<style>
  .voice-backdrop {
    position: fixed;
    inset: 0;
    background: var(--lung-backdrop, color-mix(in srgb, var(--lung-text) 45%, transparent));
    display: grid;
    place-items: center;
    z-index: 60;
    padding: 16px;
  }
  .voice-card {
    width: min(440px, 100%);
    background: var(--lung-surface);
    border: 1px solid var(--lung-border-strong);
    border-radius: var(--lung-radius);
    padding: 18px;
    display: grid;
    gap: 12px;
  }
  .voice-head {
    display: flex;
    justify-content: space-between;
    align-items: flex-start;
    gap: 10px;
  }
  .voice-head h3 {
    margin: 6px 0 0;
  }
  .voice-actions {
    display: flex;
    gap: 8px;
    justify-content: flex-end;
    flex-wrap: wrap;
    margin-top: 4px;
  }
  @media (max-width: 640px) {
    .voice-backdrop {
      align-items: end;
      padding: 0;
    }
    .voice-card {
      width: 100%;
      border-radius: var(--lung-radius) var(--lung-radius) 0 0;
      padding: 16px 14px calc(16px + env(safe-area-inset-bottom, 0px));
    }
  }
</style>
