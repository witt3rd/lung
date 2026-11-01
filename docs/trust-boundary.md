# Trust boundary

Everything the proofs *assume* and do not prove. Changes are spec-level (locked, CODEOWNERS).

| Component | Where | What we assume | Plan |
|---|---|---|---|
| `curl` subprocess | `impl/Lung/Http.lean` | Performs one HTTPS POST honestly; returns the real body; non-2xx / transport error => nonzero exit. Credential passed on stdin, never argv. | Replace with a static-TLS C23 substrate (the toolchain's bundled glibc cannot link system libcurl). |
| `Lean.Json.parse` | `impl/Lung/Main.lean` | Total, returns `Except`; extracts `choices[0].message.content`. | Verified JSON parser (adversarial input). |
| Payload store | `impl/Lung/Main.lean` | Handle -> string map, append-only, in the driver. | Out-of-line context store with journal. |
| Synchronous driver loop | `impl/Lung/Main.lean` | Calls `llmComplete` exactly once per in-flight request after the HTTP call returns. `Lung.llmComplete` is **not yet proven** to refine `LungSpec.llmComplete`. | Prove refinement; move calls to worker threads. |
| Lean runtime / compiler / kernel | toolchain | Sound; extraction preserves semantics. | `leanchecker` replay in Tier 2. |

Known gap: report codes (`failedCode`, `exhaustedCode`) are in the same `Payload := Nat` space as
store handles and collide (handle 0 is the first stored string). Structured payloads fix this.
