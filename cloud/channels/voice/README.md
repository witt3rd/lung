# Lung Voice Channel (`cloud/channels/voice/`)

Self-hosted **LiveKit WebRTC + SIP** voice adapter for the Lung App Framework (Decision `0087`, `LungSpec.VoiceChannel`).

## Quick Start (LAN or Self-Hosted Cloud)

```bash
export LIVEKIT_API_KEY="lk_key"
export LIVEKIT_API_SECRET="lk_secret_at_least_32_chars"
export OPENROUTER_API_KEY="sk-or-..."
export LUNG_DATABASE_URL="postgres://..."   # or LUNG_SUPABASE_URL + LUNG_SUPABASE_SECRET_KEY

# WebRTC only (browser voice calls):
docker compose up -d

# WebRTC + SIP telephony (real phone calls via Twilio/Telnyx SIP trunk):
docker compose --profile sip up -d
```

Then point your gateway (`gateway/server.ts` or `@lung/ui/server` `EdgeGatewayConfig`) at:
- `LIVEKIT_URL=ws://127.0.0.1:7880` (or `wss://lk.yourdomain.com`)
- `LIVEKIT_API_KEY` & `LIVEKIT_API_SECRET`

Every voice call automatically records to `lung.voice_calls` (`0028`) and streams transcripts into `lung.chat_sessions` / `lung.chat_events` (`0027`).
