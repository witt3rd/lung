# Vendored OpenSSL 4.1 headers

Public headers for OpenSSL 4.1 matching the OpenSSL 4.1.0 statically linked into Lean 4.37.0's toolchain.
Put first on the include path by `lakefile.lean` so `substrate/http.c` always compiles against the exact ABI
it links at runtime (checked both at compile time via `_Static_assert` and at the first TLS handshake in `tls_start`).
