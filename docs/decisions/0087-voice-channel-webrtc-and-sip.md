# 0087 — Voice Channel (Self-Hosted LiveKit WebRTC + SIP Cascade over OpenRouter)

- **Status:** Accepted (Slice 1: spec & schema landing now)
- **Date:** 2026-12-05
- **Related:** 0007 (ports), 0028 (identity & memory), 0070 (zero Doppler in prod), 0080 (state in Postgres), 0083 (Lung as an Application Framework), 0086 (single gateway core over ports)

## Context

Lung applications need real-time, voice-to-voice interaction for both:
1. **Product end-users** (e.g., growers calling "Ask Loamis" from a browser via WebRTC or from a mobile phone via SIP).
2. **Operators / owners** talking to fleet stewards hands-free, with live tool execution (`db_query`, `submit_work`, `set_initiative_status`, `answer_ask`).

## Decision

Voice is implemented as a first-class **Channel Adapter** (`cloud/channels/voice/`), mirroring `cloud/channels/telegram/` with zero new agent core and zero duplicated auth or chat state:

1. **Self-hosted LiveKit SFU + SIP Ingress + LiveKit Agents cascade:**
   - Runs identically on LAN (`livekit-server` + `livekit-sip` container) and cloud deployments alongside Cloudflare Workers + Supabase + ClickHouse.
   - Pure voice channel adapter (**WebRTC/SIP + Silero VAD + barge-in + OpenRouter STT/TTS**) delegating **100%** of LLM reasoning, tools, guardrails, spend accounting, and Postgres `0027` chat persistence to our **ONE shared Lung gateway** (`LungGatewayLLM` -> `/v1/commands/send_chat` for stewards, `/api/ask/sessions/<id>/messages` for product users) — identical to Web and Telegram, with zero duplicated agent logic or direct LLM calls in the voice worker.
   - **Silero VAD + turn detection + barge-in:** user speech interrupts in-flight TTS immediately without corrupting monotonic `seq` in `lung.chat_events`.
2. **Unified transcript & persistence (`0027_chat_sessions` + `0028_voice_channel`):**
   - Every voice call creates a standard `lung.chat_sessions` row (`voice-<room>`) and appends `user`, `status`, `assistant`, `usage`, and `turnEnd` events to `lung.chat_events`, complete with fast-model auto-titling. Calls can be read or continued by text in Web UI or Telegram.
   - Call telemetry/metadata (transport, duration, STT/LLM/TTS models, spend) lives in `lung.voice_calls`.
3. **Fail-closed authorization (`spec/LungSpec/VoiceChannel.lean`):**
   - **WebRTC:** Browser authenticates with its verified session JWT to `POST /v1/voice/token` on `@lung/ui/server`, which verifies active `lung.principals` + scoped roles before minting a short-lived LiveKit room token.
   - **SIP:** LiveKit SIP ingress resolves E.164 caller ID via `lung_channel_resolve_principal('phone', e164)`. Unlinked or inactive callers fail closed.
   - **Steward SIP step-up:** Steward/operator voice sessions over SIP require explicit DTMF PIN verification (`pinVerified = true`) to defeat caller-ID spoofing.
   - **Spoken confirmation for mutations:** Read-only voice tools (`db_query`, `product_context`, `recall`) run immediately; mutating voice tools (`submit_work`, `set_initiative_status`, `answer_ask`) require explicit spoken confirmation (`confirmed = true`).

## Rollout
- **Slice 1 (this change):** Decision `0087`, proved Lean spec `spec/LungSpec/VoiceChannel.lean`, and migration `pool/migrations/0028_voice_channel.json`.
- **Slice 2:** `POST /v1/voice/token` in `@lung/ui/server` + drop-in `VoiceCallButton.svelte` / `VoiceCallDrawer.svelte` in `@lung/ui`.
- **Slice 3:** Self-hosted `cloud/channels/voice/` LiveKit Agents worker (OpenRouter STT/LLM/TTS, Silero VAD, sentence streaming, barge-in, Postgres transcript persistence).
- **Slice 4:** Self-hosted LiveKit SIP ingress config + E.164 phone linking in `UsersView.svelte` + DTMF PIN step-up.
