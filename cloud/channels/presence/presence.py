"""Generic Full-Duplex WebRTC A/V Presence Channel for Lung Apps (D3).

Supports:
  - Browser / LiveKit WebRTC (`transport="browser_livekit"`, SDP `a=setup:actpass`)
  - GStreamer `webrtcsink` hardware endpoints (`transport="gstreamer_webrtcsink"`, SDP `a=setup:passive`)
  - 48 kHz -> 24 kHz PCM16 audio resampling + speaker echo gate + instant barge-in
  - 512 px JPEG periodic camera frame ingest
  - Two-speed System-1 (`/v1/realtime`, `modalities: ["text"]`) + `lung-agent` System-2 escalation
  - Prospecta v2.0+ `POST /docs/get` hydration & `POST /docs/put` live situation updates
"""

from __future__ import annotations

import asyncio
import json
import urllib.request
from dataclasses import dataclass
from typing import Awaitable, Callable, Literal, Optional

from tts_streamer import PresenceState, TtsClauseStreamer

TransportKind = Literal["browser_livekit", "gstreamer_webrtcsink"]


def dtls_setup_role(transport: TransportKind) -> str:
    """Matches `LungSpec.PresenceChannel.dtlsSetupRole`."""
    return "passive" if transport == "gstreamer_webrtcsink" else "actpass"


def patch_sdp_setup_role(sdp: str, transport: TransportKind) -> str:
    """Ensure answer SDP carries the required `a=setup:` role (passive for GStreamer webrtcsink)."""
    role = dtls_setup_role(transport)
    out = []
    for line in sdp.splitlines():
        if line.startswith("a=setup:"):
            out.append(f"a=setup:{role}")
        else:
            out.append(line)
    return "\r\n".join(out) + "\r\n"


def parse_system1_directive(raw_text: str) -> tuple[str, str]:
    """Parse System-1 text output into `(kind, payload)`: `stay_silent`, `defer_to_slow`, or `speak`."""
    stripped = raw_text.strip()
    if not stripped or stripped == "[STAY_SILENT]":
        return ("stay_silent", "")
    if stripped.startswith("[DEFER:") and stripped.endswith("]"):
        return ("defer_to_slow", stripped[7:-1].strip())
    return ("speak", stripped)


@dataclass
class PresenceConfig:
    agent_id: str
    memory_base_url: str
    memory_bank: str
    memory_token: str
    tts_url: str
    transport: TransportKind = "browser_livekit"
    situation_doc: str = "live_situation.md"


class PresenceSession:
    """Transport-agnostic full-duplex presence session tying System-1, TTS, System-2, and Prospecta."""

    def __init__(
        self,
        cfg: PresenceConfig,
        play_pcm24k: Callable[[bytes], Awaitable[None]],
        system1_fn: Callable[[bytes, Optional[bytes]], Awaitable[str]],
        system2_fn: Callable[[str], Awaitable[str]],
        tts_synth_fn: Optional[Callable[[str, str], bytes]] = None,
        doc_put_fn: Optional[Callable[[str, str, str], dict]] = None,
    ) -> None:
        self.cfg = cfg
        self.state = PresenceState()
        self.tts = TtsClauseStreamer(cfg.tts_url, self.state, play_pcm24k, synth_fn=tts_synth_fn)
        self._system1_fn = system1_fn
        self._system2_fn = system2_fn
        self._doc_put_fn = doc_put_fn or self._http_doc_put
        self.latest_frame_jpeg: Optional[bytes] = None

    def _http_doc_put(self, bank: str, source: str, content: str) -> dict:
        req = urllib.request.Request(
            f"{self.cfg.memory_base_url.rstrip('/')}/docs/put",
            data=json.dumps({"bank": bank, "source": source, "content": content, "author": self.cfg.agent_id}).encode(),
            headers={
                "Content-Type": "application/json",
                "Authorization": f"Bearer {self.cfg.memory_token}",
            },
            method="POST",
        )
        with urllib.request.urlopen(req, timeout=10) as resp:
            return json.loads(resp.read().decode())

    def ingest_camera_frame(self, jpeg_bytes: bytes) -> None:
        self.latest_frame_jpeg = jpeg_bytes

    def trigger_barge_in(self) -> int:
        return self.state.on_barge_in()

    async def handle_audio_turn(self, pcm24k: bytes, barge_in_detected: bool = False) -> dict:
        """Process one incoming 24 kHz PCM16 audio turn through echo gate -> System-1 -> TTS / System-2."""
        if not self.state.should_accept_mic_audio(barge_in_detected):
            return {"status": "suppressed_echo_gate", "delivered_chunks": 0}
        if barge_in_detected and self.state.speaking:
            self.state.on_barge_in()

        raw = await self._system1_fn(pcm24k, self.latest_frame_jpeg)
        kind, payload = parse_system1_directive(raw)
        if kind == "stay_silent":
            return {"status": "stay_silent", "delivered_chunks": 0}
        if kind == "defer_to_slow":
            slow_reply = await self._system2_fn(payload)
            self._doc_put_fn(self.cfg.memory_bank, self.cfg.situation_doc, slow_reply)
            delivered = await self.tts.speak_text(slow_reply)
            return {"status": "escalated_system2", "reply": slow_reply, "delivered_chunks": delivered}
        delivered = await self.tts.speak_text(payload)
        return {"status": "spoke_system1", "reply": payload, "delivered_chunks": delivered}
