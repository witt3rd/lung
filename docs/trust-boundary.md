# Trust boundary

Everything the proofs *assume* and do not prove. Changes are spec-level (locked, CODEOWNERS).

| Component | Where | What we assume | Plan |
|---|---|---|---|
| `curl` subprocess | `impl/Lung/Http.lean` | Performs one HTTPS POST honestly; returns the real body; non-2xx / transport error => nonzero exit. Credential passed on stdin, never argv. | Replace with a static-TLS C23 substrate (the toolchain's bundled glibc cannot link system libcurl). |
| `Lean.Json.parse` | `impl/Lung/Main.lean` | Total, returns `Except`; extracts `choices[0].message.content`. | Verified JSON parser (adversarial input). |
| Payload store | `impl/Lung/Main.lean` | Handle -> string map, append-only, in the driver. | Out-of-line context store with journal. |
| Synchronous driver loop | `impl/Lung/Main.lean` | Calls `llmComplete` exactly once per in-flight request after the HTTP call returns. (`Lung.llmComplete` is proven to refine the spec; the driver's *calling discipline* is the assumption.) | Move calls to worker threads; model the driver's obligation in the spec. |
| Journal file | `impl/Lung/JournalIO.lean`, `Main.lean` | Write-ahead discipline: each action is appended and flushed *before* it is applied; the file is not tampered with; `Json.parse` is total. A bad line or out-of-range actor aborts recovery (fail closed). The content store (`put` records) is trusted to be append-only and in order. | Checksummed/hash-chained entries; fsync policy; journal as the content store. |
| `inject` sender | `LungSpec.inject` | The caller vouches for `e.sender` (the principal/steward on whose behalf it injects). | Authenticated principal identity. |
| Lean runtime / compiler / kernel | toolchain | Sound; extraction preserves semantics. | `leanchecker` replay in Tier 2. |

(Resolved: payloads are now `ref handle | status code`; the spaces are disjoint by construction.)
