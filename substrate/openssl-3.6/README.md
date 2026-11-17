# Vendored OpenSSL 3.6 headers

The headers `substrate/http.c` compiles against, first on the include path (`lakefile.lean`). Copied from OpenSSL 3.6.5 (`/usr/include/openssl` of the Arch package `openssl 3.6.5-1`), licence Apache-2.0 (`LICENSE.txt`).

Why they are here: the Lean toolchain links OpenSSL **3.6.0** statically, and the substrate used to compile against the host's system headers, whatever they were. A host whose system OpenSSL moved to 4.1 compiled against a different major ABI than the one linked (and failed on a deprecation first). With these headers every host compiles the same 3.6 API. `http.c` asserts the headers are 3.6 at compile time and checks the linked library's major and minor at the first handshake. 3.6.5 headers over a 3.6.0 library is the same series (a patch-level difference, as on every host before this change).

Replace them together with the toolchain: when the Lean release links another OpenSSL series, copy that series' headers here and change the two numbers in `substrate/http.c`.
