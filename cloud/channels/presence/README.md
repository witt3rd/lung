# `cloud/channels/presence/` — Full-Duplex WebRTC A/V Presence Channel

Generic full-duplex multimodal audio/video presence channel for Lung Cloud Apps (alongside
`cloud/channels/telegram/` and `cloud/channels/voice/`). Formal state-machine invariants live in
`spec/LungSpec/PresenceChannel.lean`.

## Capabilities
- **Transport-agnostic A/V adapters:** supports (a) browser / LiveKit WebRTC rooms (`actpass`)
  and (b) GStreamer `webrtcsink` hardware endpoints (DTLS server role, `a=setup:passive`), with
  48 kHz → 24 kHz PCM16 resampling, speaker echo gating, and 512 px JPEG periodic frame ingest.
- **Pluggable external TTS port (`tts_streamer.py`):** streams clause-segmented text to any
  HTTP `POST /synthesize` endpoint returning 24 kHz mono PCM16, with generation-counter barge-in
  cancellation (`LungSpec.PresenceChannel.onBargeIn`).
- **Two-speed wiring (`presence.py`):** fast System-1 `/v1/realtime` (`modalities: ["text"]`,
  hydrated from Prospecta v2.0+ `POST /docs/get`) escalating `[DEFER: ...]` / typed tool calls to
  `lung-agent` System-2 and persisting situation updates via Prospecta `POST /docs/put`.

## Smoke Test
```bash
python3 cloud/channels/presence/smoke_test.py
```
