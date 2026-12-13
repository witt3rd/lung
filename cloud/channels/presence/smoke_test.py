"""Self-contained smoke test for cloud/channels/presence/ (D3 acceptance criterion #4)."""

import asyncio
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from presence import PresenceConfig, PresenceSession, dtls_setup_role, patch_sdp_setup_role  # noqa: E402


async def main() -> None:
    played: list[bytes] = []
    docs_written: list[tuple[str, str, str]] = []

    cfg = PresenceConfig(
        agent_id="agent-1",
        memory_base_url="http://127.0.0.1:8099",
        memory_bank="test-bank",
        memory_token="tok",
        tts_url="http://127.0.0.1:8880",
        transport="gstreamer_webrtcsink",
    )

    assert dtls_setup_role("gstreamer_webrtcsink") == "passive"
    assert dtls_setup_role("browser_livekit") == "actpass"
    assert "a=setup:passive" in patch_sdp_setup_role("v=0\r\na=setup:actpass\r\n", "gstreamer_webrtcsink")

    async def play_pcm(chunk: bytes) -> None:
        played.append(chunk)

    async def sys1(pcm: bytes, frame: bytes | None) -> str:
        assert frame == b"\xff\xd8jpeg512"
        if pcm == b"defer":
            return "[DEFER: summarize recent decisions]"
        return "Hello there. Everything looks nominal!"

    async def sys2(brief: str) -> str:
        return f"System-2 resolved: {brief}."

    session = PresenceSession(
        cfg=cfg,
        play_pcm24k=play_pcm,
        system1_fn=sys1,
        system2_fn=sys2,
        tts_synth_fn=lambda clause, voice: f"PCM24K:{clause}".encode(),
        doc_put_fn=lambda bank, src, body: docs_written.append((bank, src, body)) or {"status": "ok"},
    )
    session.ingest_camera_frame(b"\xff\xd8jpeg512")

    # 1. Normal System-1 turn -> 2 clauses synthesized
    r1 = await session.handle_audio_turn(b"hello")
    assert r1["status"] == "spoke_system1" and r1["delivered_chunks"] == 2, r1

    # 2. Echo gate suppresses mic audio while speaking without barge-in
    session.state.start_speaking()
    r_echo = await session.handle_audio_turn(b"feedback", barge_in_detected=False)
    assert r_echo["status"] == "suppressed_echo_gate", r_echo

    # 3. Barge-in cancels stale generation and escalates System-1 -> System-2 -> Prospecta POST /docs/put
    r2 = await session.handle_audio_turn(b"defer", barge_in_detected=True)
    assert r2["status"] == "escalated_system2" and r2["delivered_chunks"] == 2, r2
    assert len(docs_written) == 1 and docs_written[0][1] == "live_situation.md", docs_written

    print("presence smoke_test: ok (DTLS passive, echo gate, barge-in, System-1 -> System-2 -> Prospecta /docs/put)")


if __name__ == "__main__":
    asyncio.run(main())
