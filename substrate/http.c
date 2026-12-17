// Trusted substrate: one HTTP/1.1 request (GET, POST or PUT) over TLS (docs/trust-boundary.md).
// Small by design: no redirects, no proxies, no cookies, no keep-alive, no compression, a silence
// deadline (every byte read restarts it: a hung route ends the call, a long answer does not; in an event stream only a `data:` event does, so a route that keeps the
// connection warm with comment lines and never answers ends the call too), bounded response. Nothing here is verified; everything the proofs assume
// about it is listed in the trust boundary. TLS: OpenSSL (statically linked from the Lean
// toolchain), TLS >= 1.2, peer certificate and hostname verified.
#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <openssl/err.h>
#include <openssl/ssl.h>
#include <openssl/x509v3.h>
#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <netdb.h>
#include <poll.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdint.h>
#include <time.h>
#include <unistd.h>

// The OpenSSL headers are VENDORED (substrate/openssl-4.1/, put first on the include path by the lakefile): the Lean toolchain links OpenSSL 4.1 statically, and a build that
// compiled against another major version's headers (a host whose system OpenSSL moved to 4.x did exactly that) would call one ABI and link another. The headers and the linked
// library must agree: refused at compile time here, and again at the first handshake (tls_start) against the library actually linked.
_Static_assert(OPENSSL_VERSION_MAJOR == 4 && OPENSSL_VERSION_MINOR == 1, "substrate/http.c is built against the vendored OpenSSL 4.1 headers");

enum { MAX_RESPONSE = 64 * 1024 * 1024, MAX_ERR = 200 };

typedef struct { char *p; size_t n, cap; } buf_t;
typedef struct {
  _Atomic uint64_t bytes_received;
  _Atomic int      connected;     // 0 = disconnected, 1 = connected
  _Atomic int      status;        // -1 = unknown (headers not yet parsed), >= 0 = HTTP status
  _Atomic int64_t  last_event_ms; // -1 = no event yet, >= 0 = CLOCK_MONOTONIC ms
} progress_t;

typedef struct {
  int fd; SSL *ssl; SSL_CTX *ctx; long long deadline, idle_ms;
  int sse;              // an event stream: a byte restarts the deadline only if it carries a `data:` event (see lung_http_request)
  int headers_done;     // 1 once \r\n\r\n has been seen
  int cancel_fd;        // eventfd that aborts the call when it becomes readable (-1 = none)
  progress_t *prog;     // optional live progress counters (NULL = none)
  char err[512];        // message
  char tag[24];         // classification tag: transport | timeout | output | http<status>
  long long retry_ms;   // provider-requested wait (Retry-After), -1 if none
} conn_t;

static long long now_ms(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (long long)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}

static int fail_t(conn_t *c, const char *tag, const char *msg) {
  if (!c->err[0]) {
    snprintf(c->err, sizeof c->err, "%s", msg);
    snprintf(c->tag, sizeof c->tag, "%s", tag);
  }
  return -1;
}
static int fail(conn_t *c, const char *msg) { return fail_t(c, "transport", msg); }

static int buf_add(buf_t *b, const char *s, size_t n) {
  if (b->n + n + 1 > b->cap) {
    size_t cap = b->cap ? b->cap : 4096;
    while (cap < b->n + n + 1) cap *= 2;
    char *q = realloc(b->p, cap);
    if (!q) return -1;
    b->p = q; b->cap = cap;
  }
  memcpy(b->p + b->n, s, n);
  b->n += n;
  b->p[b->n] = '\0';
  return 0;
}

// Wait for `events` on fd until the deadline (which every byte read pushes out by `idle_ms`).
static int wait_fd(conn_t *c, short events) {
  for (;;) {
    long long left = c->deadline - now_ms();
    if (left <= 0) return fail_t(c, "timeout", "timeout");
    struct pollfd p[2] = { { .fd = c->fd, .events = events }, { .fd = c->cancel_fd, .events = POLLIN } };
    int r = poll(p, c->cancel_fd >= 0 ? 2 : 1, left > 1000000 ? 1000000 : (int)left);
    if (r > 0) {
      if (c->cancel_fd >= 0 && (p[1].revents & POLLIN)) return fail_t(c, "interrupted", "cancelled");
      return 0;
    }
    if (r < 0 && errno != EINTR) return fail(c, "poll failed");
  }
}

static int conn_write(conn_t *c, const char *s, size_t n) {
  while (n > 0) {
    if (c->ssl) {
      int r = SSL_write(c->ssl, s, (int)(n > 1 << 20 ? 1 << 20 : n));
      if (r > 0) { s += r; n -= (size_t)r; continue; }
      int e = SSL_get_error(c->ssl, r);
      if (e == SSL_ERROR_WANT_READ) { if (wait_fd(c, POLLIN)) return -1; }
      else if (e == SSL_ERROR_WANT_WRITE) { if (wait_fd(c, POLLOUT)) return -1; }
      else return fail(c, "tls write failed");
    } else {
      ssize_t r = write(c->fd, s, n);
      if (r > 0) { s += r; n -= (size_t)r; continue; }
      if (r < 0 && (errno == EAGAIN || errno == EWOULDBLOCK)) { if (wait_fd(c, POLLOUT)) return -1; }
      else if (r < 0 && errno == EINTR) continue;
      else return fail(c, "write failed");
    }
  }
  return 0;
}

// Returns bytes read, 0 on clean EOF, -1 on error.
static ssize_t conn_read(conn_t *c, char *out, size_t cap) {
  for (;;) {
    if (c->ssl) {
      int r = SSL_read(c->ssl, out, (int)cap);
      if (r > 0) {
        if (c->prog) atomic_fetch_add_explicit(&c->prog->bytes_received, (uint64_t)r, memory_order_relaxed);
        if (!c->sse) {
          long long t = now_ms();
          c->deadline = t + c->idle_ms;
          if (c->prog) atomic_store_explicit(&c->prog->last_event_ms, (int64_t)t, memory_order_release);
        }
        return r;
      }
      int e = SSL_get_error(c->ssl, r);
      if (e == SSL_ERROR_ZERO_RETURN) return 0;
      if (e == SSL_ERROR_WANT_READ) { if (wait_fd(c, POLLIN)) return -1; }
      else if (e == SSL_ERROR_WANT_WRITE) { if (wait_fd(c, POLLOUT)) return -1; }
      else if (e == SSL_ERROR_SYSCALL && r == 0) return 0;  // peer closed without close_notify
      else return fail(c, "tls read failed");
    } else {
      ssize_t r = read(c->fd, out, cap);
      if (r > 0) {
        if (c->prog) atomic_fetch_add_explicit(&c->prog->bytes_received, (uint64_t)r, memory_order_relaxed);
        if (!c->sse) {
          long long t = now_ms();
          c->deadline = t + c->idle_ms;
          if (c->prog) atomic_store_explicit(&c->prog->last_event_ms, (int64_t)t, memory_order_release);
        }
      }
      if (r >= 0) return r;
      if (errno == EAGAIN || errno == EWOULDBLOCK) { if (wait_fd(c, POLLIN)) return -1; }
      else if (errno != EINTR) return fail(c, "read failed");
    }
  }
}

// Own decimal parser: avoids glibc's C23 strtol redirect (__isoc23_*), which the toolchain's
// bundled older glibc does not provide.
static long long dec_ll(const char *s) {
  while (*s == ' ' || *s == '\t') s++;
  long long v = 0;
  while (*s >= '0' && *s <= '9') { v = v * 10 + (*s - '0'); if (v > (1LL << 40)) return -1; s++; }
  return v;
}

static int has_ctl(const char *s) {
  for (; *s; s++) if ((unsigned char)*s < 0x20 || *s == 0x7f) return 1;
  return 0;
}

typedef struct { int tls; char host[256]; char port[8]; char path[2048]; } url_t;

/* Bounded copy: the caller has checked strlen(src) < cap (the symbol gate bans strcpy). */
static void copy_into(char *dst, size_t cap, const char *src) {
  size_t n = strlen(src);
  if (n >= cap) n = cap - 1;
  memcpy(dst, src, n);
  dst[n] = '\0';
}

static int parse_url(const char *u, url_t *o) {
  const char *p;
  if (strncmp(u, "https://", 8) == 0) { o->tls = 1; p = u + 8; copy_into(o->port, sizeof o->port, "443"); }
  else if (strncmp(u, "http://", 7) == 0) { o->tls = 0; p = u + 7; copy_into(o->port, sizeof o->port, "80"); }
  else return -1;
  const char *slash = strchr(p, '/');
  size_t alen = slash ? (size_t)(slash - p) : strlen(p);
  if (alen == 0 || alen >= 256) return -1;
  char auth[256]; memcpy(auth, p, alen); auth[alen] = '\0';
  char *colon = strrchr(auth, ':');
  if (colon && auth[0] != '[') {
    *colon = '\0';
    if (strlen(colon + 1) == 0 || strlen(colon + 1) >= sizeof o->port) return -1;
    copy_into(o->port, sizeof o->port, colon + 1);
  }
  if (strlen(auth) == 0) return -1;
  copy_into(o->host, sizeof o->host, auth);
  const char *path = slash ? slash : "/";
  if (strlen(path) >= sizeof o->path) return -1;
  copy_into(o->path, sizeof o->path, path);
  return 0;
}

static int tcp_connect(conn_t *c, const url_t *u) {
  struct addrinfo hints = { .ai_family = AF_UNSPEC, .ai_socktype = SOCK_STREAM }, *res = NULL;
  if (getaddrinfo(u->host, u->port, &hints, &res) != 0) return fail(c, "dns lookup failed");
  int rc = -1;
  for (struct addrinfo *a = res; a; a = a->ai_next) {
    int fd = socket(a->ai_family, a->ai_socktype | SOCK_CLOEXEC, a->ai_protocol);
    if (fd < 0) continue;
    int fl = fcntl(fd, F_GETFL, 0);
    fcntl(fd, F_SETFL, fl | O_NONBLOCK);
    c->fd = fd;
    int r = connect(fd, a->ai_addr, a->ai_addrlen);
    if (r == 0 || (r < 0 && errno == EINPROGRESS)) {
      if (r < 0 && wait_fd(c, POLLOUT) == 0) {
        int err = 0; socklen_t l = sizeof err;
        getsockopt(fd, SOL_SOCKET, SO_ERROR, &err, &l);
        if (err == 0) { rc = 0; break; }
      } else if (r == 0) { rc = 0; break; }
    }
    close(fd); c->fd = -1;
    if (c->err[0]) break;  // timeout: do not try more addresses
  }
  freeaddrinfo(res);
  return rc == 0 ? 0 : fail(c, "connect failed");
}

static int tls_start(conn_t *c, const url_t *u) {
  if ((OpenSSL_version_num() >> 28) != OPENSSL_VERSION_MAJOR || ((OpenSSL_version_num() >> 20) & 0xff) != OPENSSL_VERSION_MINOR) return fail(c, "openssl header and library versions differ");
  c->ctx = SSL_CTX_new(TLS_client_method());
  if (!c->ctx) return fail(c, "ssl ctx failed");
  SSL_CTX_set_min_proto_version(c->ctx, TLS1_2_VERSION);
  SSL_CTX_set_verify(c->ctx, SSL_VERIFY_PEER, NULL);
  const char *cands[] = { getenv("SSL_CERT_FILE"), "/etc/ssl/certs/ca-certificates.crt",
                          "/etc/pki/tls/certs/ca-bundle.crt", "/etc/ssl/cert.pem" };
  int loaded = 0;
  for (size_t i = 0; i < sizeof cands / sizeof *cands && !loaded; i++)
    if (cands[i] && cands[i][0] && SSL_CTX_load_verify_locations(c->ctx, cands[i], NULL) == 1) loaded = 1;
  if (!loaded) return fail(c, "no CA bundle found");
  c->ssl = SSL_new(c->ctx);
  if (!c->ssl) return fail(c, "ssl new failed");
  SSL_set_fd(c->ssl, c->fd);
  SSL_set_tlsext_host_name(c->ssl, u->host);
  if (SSL_set1_ipaddr(c->ssl, u->host) != 1 && SSL_set1_dnsname(c->ssl, u->host) != 1) return fail(c, "ssl set host failed");
  for (;;) {
    int r = SSL_connect(c->ssl);
    if (r == 1) return 0;
    int e = SSL_get_error(c->ssl, r);
    if (e == SSL_ERROR_WANT_READ) { if (wait_fd(c, POLLIN)) return -1; }
    else if (e == SSL_ERROR_WANT_WRITE) { if (wait_fd(c, POLLOUT)) return -1; }
    else {
      long v = SSL_get_verify_result(c->ssl);
      if (v != X509_V_OK) snprintf(c->err, sizeof c->err, "tls verify failed: %s", X509_verify_cert_error_string(v));
      return fail(c, "tls handshake failed");
    }
  }
}

static int ci_prefix(const char *s, const char *name) {
  size_t n = strlen(name);
  for (size_t i = 0; i < n; i++) if (tolower((unsigned char)s[i]) != name[i]) return 0;
  return 1;
}

// Decode a chunked body in place into out; returns 0 on a complete, well-formed body.
static int dechunk(const char *p, size_t n, buf_t *out) {
  size_t i = 0;
  for (;;) {
    size_t sz = 0; int digits = 0;
    while (i < n && isxdigit((unsigned char)p[i])) {
      sz = sz * 16 + (size_t)(isdigit((unsigned char)p[i]) ? p[i] - '0' : tolower((unsigned char)p[i]) - 'a' + 10);
      if (sz > MAX_RESPONSE) return -1;
      i++; digits++;
    }
    if (!digits) return -1;
    while (i < n && p[i] != '\n') i++;       // skip chunk extensions
    if (i >= n) return -1;
    i++;
    if (sz == 0) return 0;                   // last chunk (trailers ignored)
    if (i + sz + 2 > n) return -1;
    if (buf_add(out, p + i, sz)) return -1;
    i += sz;
    if (p[i] != '\r' || p[i + 1] != '\n') return -1;
    i += 2;
  }
}

static lean_obj_res io_err(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static lean_obj_res http_request_impl(b_lean_obj_arg method, b_lean_obj_arg url, b_lean_obj_arg bearer,
                                      b_lean_obj_arg headers, b_lean_obj_arg ctype,
                                      b_lean_obj_arg body, uint32_t timeout_ms, uint32_t cancel_fd,
                                      progress_t *prog, int with_headers) {
  if (prog) {
    atomic_store_explicit(&prog->bytes_received, 0, memory_order_relaxed);
    atomic_store_explicit(&prog->connected, 0, memory_order_relaxed);
    atomic_store_explicit(&prog->status, -1, memory_order_relaxed);
    atomic_store_explicit(&prog->last_event_ms, -1, memory_order_relaxed);
  }
  conn_t c = { .fd = -1, .cancel_fd = cancel_fd == 0xFFFFFFFFu ? -1 : (int)cancel_fd, .prog = prog, .retry_ms = -1, .idle_ms = timeout_ms };
  c.deadline = now_ms() + c.idle_ms;
  buf_t raw = {0}, dec = {0};
  char *req = NULL;
  lean_obj_res result = NULL;
  const char *tok = lean_string_cstr(bearer);
  const char *bd = lean_string_cstr(body);
  size_t bl = lean_string_size(body) - 1;
  url_t u;
  const char *meth = lean_string_cstr(method);
  const char *ct = lean_string_cstr(ctype);
  const char *xh = lean_string_cstr(headers);   // extra header lines, separated by '\n'
  char *xhc = NULL;                              // the same with CRLF separators

  if (timeout_ms == 0) { fail_t(&c, "http400", "timeout_ms must be positive"); goto out; }
  if (strcmp(meth, "GET") != 0 && strcmp(meth, "POST") != 0 && strcmp(meth, "PUT") != 0) { fail(&c, "unsupported method"); goto out; }
  if (parse_url(lean_string_cstr(url), &u) != 0) { fail(&c, "unsupported or malformed url"); goto out; }
  if (has_ctl(u.host) || has_ctl(u.path) || has_ctl(tok) || has_ctl(ct)) { fail(&c, "control character in url or credential"); goto out; }
  {
    // each extra header line is `Name: value` with no control byte (a '\n' only separates lines)
    size_t xl = strlen(xh);
    xhc = malloc(2 * xl + 3);
    if (!xhc) { fail(&c, "oom"); goto out; }
    size_t k = 0, linelen = 0;
    for (size_t i = 0; i < xl; i++) {
      unsigned char ch = (unsigned char)xh[i];
      if (ch == '\n') {
        if (linelen == 0 || !memchr(xhc + k - linelen, ':', linelen)) { fail(&c, "malformed header line"); goto out; }
        xhc[k++] = '\r'; xhc[k++] = '\n'; linelen = 0;
      } else if (ch < 0x20 || ch == 0x7f) { fail(&c, "control character in header"); goto out; }
      else { xhc[k++] = (char)ch; linelen++; }
    }
    if (linelen > 0) {
      if (!memchr(xhc + k - linelen, ':', linelen)) { fail(&c, "malformed header line"); goto out; }
      xhc[k++] = '\r'; xhc[k++] = '\n';
    }
    xhc[k] = '\0';
  }
  if (tcp_connect(&c, &u) != 0) goto out;
  if (u.tls && tls_start(&c, &u) != 0) goto out;
  if (c.prog) atomic_store_explicit(&c.prog->connected, 1, memory_order_release);

  size_t rl = strlen(u.path) + strlen(u.host) + strlen(tok) + strlen(ct) + strlen(xhc) + bl + 256;
  req = malloc(rl);
  if (!req) { fail(&c, "oom"); goto out; }
  int is_get = strcmp(meth, "GET") == 0;
  if (is_get) bl = 0;
  char clen_hdr[48] = "";
  if (!is_get) snprintf(clen_hdr, sizeof clen_hdr, "Content-Length: %zu\r\n", bl);
  int hn = snprintf(req, rl,
    "%s %s HTTP/1.1\r\nHost: %s\r\nUser-Agent: lung\r\nAccept: application/json\r\n"
    "%s%s%s%s%s%sConnection: close\r\n\r\n",
    meth, u.path, u.host,
    is_get ? "" : "Content-Type: ", is_get ? "" : ct, is_get ? "" : "\r\n",
    tok[0] ? "Authorization: Bearer " : "", tok, tok[0] ? "\r\n" : "");
  if (hn > 0 && (size_t)hn < rl) {
    int h2 = snprintf(req + hn - 2, rl - (size_t)hn + 2, "%s%s\r\n", xhc, clen_hdr);
    if (h2 < 0 || (size_t)h2 >= rl - (size_t)hn + 2) hn = -1; else hn = hn - 2 + h2;
  }
  if (hn < 0 || (size_t)hn >= rl) { fail(&c, "request too large"); goto out; }
  if (conn_write(&c, req, (size_t)hn) || conn_write(&c, bd, bl)) goto out;

  char tmp[16384];
  size_t scan = 0;                           // event stream: where the search for a new `data:` line resumes
  for (;;) {
    ssize_t r = conn_read(&c, tmp, sizeof tmp);
    if (r < 0) goto out;
    if (r == 0) break;
    if (raw.n + (size_t)r > MAX_RESPONSE) { fail_t(&c, "output", "response too large"); goto out; }
    if (buf_add(&raw, tmp, (size_t)r)) { fail(&c, "oom"); goto out; }
    // Progress in an event stream is a `data:` event, not any byte: SSE comment lines (": OPENROUTER PROCESSING") keep a hung route's
    // connection warm for ever. Everything up to the end of the headers restarts the deadline as before.
    if (!c.headers_done) {
      char *he = strstr(raw.p, "\r\n\r\n");
      if (he) {
        c.headers_done = 1;
        if (strncmp(raw.p, "HTTP/1.", 7) == 0) {
          int st = (int)dec_ll(raw.p + 9);
          if (c.prog) atomic_store_explicit(&c.prog->status, st, memory_order_release);
        }
        for (const char *h = raw.p; h < he; h++) if (strncasecmp(h, "text/event-stream", 17) == 0) c.sse = 1;
        scan = (size_t)(he - raw.p) + 2;     // the CRLF that ends the last header line may open a `\ndata:` line
        long long t = now_ms();
        c.deadline = t + c.idle_ms;
        if (c.prog) atomic_store_explicit(&c.prog->last_event_ms, (int64_t)t, memory_order_release);
      }
    }
    if (c.sse) {
      for (const char *d; scan < raw.n && (d = strstr(raw.p + scan, "\ndata:")); scan = (size_t)(d - raw.p) + 6) {
        long long t = now_ms();
        c.deadline = t + c.idle_ms;
        if (c.prog) atomic_store_explicit(&c.prog->last_event_ms, (int64_t)t, memory_order_release);
      }
      if (raw.n > 6 && scan < raw.n - 6) scan = raw.n - 6;
    }
  }

  // Parse status line + headers.
  char *hend = raw.p ? strstr(raw.p, "\r\n\r\n") : NULL;
  if (!hend || strncmp(raw.p, "HTTP/1.", 7) != 0) { fail_t(&c, "output", "malformed http response"); goto out; }
  int status = (int)dec_ll(raw.p + 9);
  *hend = '\0';
  char *bodyp = hend + 4;
  size_t bodyn = raw.n - (size_t)(bodyp - raw.p);
  int chunked = 0; long long clen = -1;
  for (char *l = strchr(raw.p, '\n'); l; l = strchr(l + 1, '\n')) {
    const char *h = l + 1;
    if (ci_prefix(h, "transfer-encoding:") && strstr(h, "chunked")) chunked = 1;
    else if (ci_prefix(h, "content-length:")) clen = dec_ll(h + 15);
    else if (ci_prefix(h, "retry-after:")) {
      long long secs = dec_ll(h + 12);
      if (secs >= 0) c.retry_ms = (secs > 120 ? 120 : secs) * 1000;  // honour, capped at 120 s
    }
  }
  const char *outp = bodyp; size_t outn = bodyn;
  if (chunked) {
    if (dechunk(bodyp, bodyn, &dec) != 0) { fail_t(&c, "output", "malformed chunked body"); goto out; }
    outp = dec.p ? dec.p : ""; outn = dec.n;
  } else if (clen >= 0 && (size_t)clen != bodyn) {
    fail_t(&c, "output", "truncated response body"); goto out;
  }
  if (status < 200 || status >= 300) {
    char t[24]; snprintf(t, sizeof t, "http%d", status);
    char m[MAX_ERR + 40];
    snprintf(m, sizeof m, "http status %d: %.*s", status, (int)(outn < MAX_ERR ? outn : MAX_ERR), outp);
    fail_t(&c, t, m);
    goto out;
  }
  if (with_headers) {
    size_t hdr_len = (size_t)(hend - raw.p);
    lean_object *pair = lean_alloc_ctor(0, 2, 0);
    lean_ctor_set(pair, 0, lean_mk_string_from_bytes(raw.p, hdr_len));
    lean_ctor_set(pair, 1, lean_mk_string_from_bytes(outp, outn));
    result = lean_io_result_mk_ok(pair);
  } else {
    result = lean_io_result_mk_ok(lean_mk_string_from_bytes(outp, outn));
  }

out:
  if (c.prog) atomic_store_explicit(&c.prog->connected, 0, memory_order_release);
  if (c.ssl) SSL_free(c.ssl);
  if (c.ctx) SSL_CTX_free(c.ctx);
  if (c.fd >= 0) close(c.fd);
  free(raw.p); free(dec.p); free(req); free(xhc);
  if (result) return result;
  char final[1100];
  snprintf(final, sizeof final, "lung:%s:%lld:%s", c.tag[0] ? c.tag : "transport", c.retry_ms,
           c.err[0] ? c.err : "http failed");
  return io_err(final);
}

static lean_external_class *g_progress_class = NULL;
static pthread_once_t g_progress_once = PTHREAD_ONCE_INIT;
static void progress_finalize(void *p) { free(p); }
static void progress_foreach(void *p, b_lean_obj_arg f) { (void)p; (void)f; }
static void progress_init_class(void) {
  g_progress_class = lean_register_external_class(progress_finalize, progress_foreach);
}

LEAN_EXPORT lean_obj_res lung_http_progress_new(void) {
  pthread_once(&g_progress_once, progress_init_class);
  progress_t *p = malloc(sizeof *p);
  if (!p) return io_err("oom");
  atomic_init(&p->bytes_received, 0);
  atomic_init(&p->connected, 0);
  atomic_init(&p->status, -1);
  atomic_init(&p->last_event_ms, -1);
  return lean_io_result_mk_ok(lean_alloc_external(g_progress_class, p));
}

LEAN_EXPORT lean_obj_res lung_http_progress_read(b_lean_obj_arg prog) {
  progress_t *p = (progress_t *)lean_get_external_data(prog);
  uint64_t bytes = atomic_load_explicit(&p->bytes_received, memory_order_acquire);
  int conn = atomic_load_explicit(&p->connected, memory_order_acquire);
  int st = atomic_load_explicit(&p->status, memory_order_acquire);
  int64_t ev = atomic_load_explicit(&p->last_event_ms, memory_order_acquire);

  lean_obj_res opt_ev = lean_box(0);
  if (ev >= 0) {
    opt_ev = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(opt_ev, 0, lean_uint64_to_nat((uint64_t)ev));
  }
  lean_obj_res opt_st = lean_box(0);
  if (st >= 0) {
    opt_st = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(opt_st, 0, lean_unsigned_to_nat((unsigned)st));
  }
  lean_obj_res p3 = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p3, 0, opt_st);
  lean_ctor_set(p3, 1, opt_ev);

  lean_obj_res p2 = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p2, 0, lean_box(conn ? 1 : 0));
  lean_ctor_set(p2, 1, p3);

  lean_obj_res p1 = lean_alloc_ctor(0, 2, 0);
  lean_ctor_set(p1, 0, lean_uint64_to_nat(bytes));
  lean_ctor_set(p1, 1, p2);

  return lean_io_result_mk_ok(p1);
}

LEAN_EXPORT lean_obj_res lung_http_request(b_lean_obj_arg method, b_lean_obj_arg url, b_lean_obj_arg bearer,
                                           b_lean_obj_arg headers, b_lean_obj_arg ctype,
                                           b_lean_obj_arg body, uint32_t timeout_ms, uint32_t cancel_fd) {
  return http_request_impl(method, url, bearer, headers, ctype, body, timeout_ms, cancel_fd, NULL, 0);
}

LEAN_EXPORT lean_obj_res lung_http_request_watched(b_lean_obj_arg method, b_lean_obj_arg url, b_lean_obj_arg bearer,
                                                   b_lean_obj_arg headers, b_lean_obj_arg ctype,
                                                   b_lean_obj_arg body, uint32_t timeout_ms, uint32_t cancel_fd,
                                                   b_lean_obj_arg progress) {
  progress_t *p = (progress_t *)lean_get_external_data(progress);
  return http_request_impl(method, url, bearer, headers, ctype, body, timeout_ms, cancel_fd, p, 0);
}

LEAN_EXPORT lean_obj_res lung_http_request_with_headers(b_lean_obj_arg method, b_lean_obj_arg url, b_lean_obj_arg bearer,
                                                        b_lean_obj_arg headers, b_lean_obj_arg ctype,
                                                        b_lean_obj_arg body, uint32_t timeout_ms, uint32_t cancel_fd) {
  return http_request_impl(method, url, bearer, headers, ctype, body, timeout_ms, cancel_fd, NULL, 1);
}

// A cancel handle: an eventfd. Firing it makes a call in `lung_http_request` that polls it fail as
// `interrupted` promptly (a blocking getaddrinfo is the one stage it cannot interrupt).
#include <sys/eventfd.h>
#include <stdint.h>

LEAN_EXPORT lean_obj_res lung_cancel_new(void) {
  int fd = eventfd(0, EFD_NONBLOCK | EFD_CLOEXEC);
  if (fd < 0) return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("eventfd failed")));
  return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res lung_cancel_fire(uint32_t fd) {
  uint64_t one = 1;
  ssize_t r = write((int)fd, &one, sizeof one);
  (void)r;
  return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lung_cancel_close(uint32_t fd) {
  close((int)fd);
  return lean_io_result_mk_ok(lean_box(0));
}
