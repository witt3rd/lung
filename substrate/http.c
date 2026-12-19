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

typedef struct {
  int fd; SSL *ssl; SSL_CTX *ctx; long long deadline;
  int cancel_fd;        // eventfd that aborts the call when it becomes readable (-1 = none)
  char err[512];        // message
  char tag[24];         // classification tag: transport | timeout | output | http<status>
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

// Wait for events until the supplied monotonic deadline.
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
      if (r > 0) return r;
      int e = SSL_get_error(c->ssl, r);
      if (e == SSL_ERROR_ZERO_RETURN) return 0;
      if (e == SSL_ERROR_WANT_READ) { if (wait_fd(c, POLLIN)) return -1; }
      else if (e == SSL_ERROR_WANT_WRITE) { if (wait_fd(c, POLLOUT)) return -1; }
      else if (e == SSL_ERROR_SYSCALL && r == 0) return 0;  // peer closed without close_notify
      else return fail(c, "tls read failed");
    } else {
      ssize_t r = read(c->fd, out, cap);
      if (r >= 0) return r;
      if (errno == EAGAIN || errno == EWOULDBLOCK) { if (wait_fd(c, POLLIN)) return -1; }
      else if (errno != EINTR) return fail(c, "read failed");
    }
  }
}

typedef struct { const char *host, *port; } url_t;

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

static lean_obj_res io_err(const char *msg) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(msg)));
}

static void disconnect(conn_t *c) {
  if (c->ssl) { SSL_free(c->ssl); c->ssl = NULL; }
  if (c->ctx) { SSL_CTX_free(c->ctx); c->ctx = NULL; }
  if (c->fd >= 0) { close(c->fd); c->fd = -1; }
}
static lean_obj_res failure(conn_t *c) {
  char msg[600];
  snprintf(msg, sizeof msg, "lung:%s:-1:%s", c->tag[0] ? c->tag : "transport", c->err);
  return io_err(msg);
}

static lean_external_class *socket_class;
static pthread_once_t once = PTHREAD_ONCE_INIT;
static void finalize(void *p) { disconnect(p); free(p); }
static void visit(void *p, b_lean_obj_arg f) { (void)p; (void)f; }
static void init_class(void) { socket_class = lean_register_external_class(finalize, visit); }

LEAN_EXPORT lean_obj_res lung_http_open(b_lean_obj_arg host, b_lean_obj_arg port, uint8_t tls,
    uint32_t timeout_ms, uint32_t cancel_fd) {
  pthread_once(&once, init_class);
  conn_t *c = calloc(1, sizeof *c);
  if (!c) return io_err("lung:transport:-1:oom");
  c->fd = -1; c->cancel_fd = cancel_fd == UINT32_MAX ? -1 : (int)cancel_fd;
  c->deadline = now_ms() + timeout_ms;
  url_t u = { lean_string_cstr(host), lean_string_cstr(port) };
  if (tcp_connect(c, &u) || (tls && tls_start(c, &u))) {
    lean_obj_res err = failure(c); finalize(c); return err;
  }
  return lean_io_result_mk_ok(lean_alloc_external(socket_class, c));
}
LEAN_EXPORT lean_obj_res lung_http_write(b_lean_obj_arg socket, b_lean_obj_arg bytes) {
  conn_t *c = lean_get_external_data(socket);
  if (conn_write(c, (const char *)lean_sarray_cptr(bytes), lean_sarray_size(bytes))) return failure(c);
  return lean_io_result_mk_ok(lean_box(0));
}
LEAN_EXPORT lean_obj_res lung_http_read(b_lean_obj_arg socket, uint64_t deadline) {
  conn_t *c = lean_get_external_data(socket);
  c->deadline = (long long)deadline;
  char tmp[16384];
  ssize_t n = conn_read(c, tmp, sizeof tmp);
  if (n < 0) return failure(c);
  lean_object *chunk = lean_alloc_sarray(1, n, n);
  if (n) memcpy(lean_sarray_cptr(chunk), tmp, n);
  return lean_io_result_mk_ok(chunk);
}
LEAN_EXPORT lean_obj_res lung_http_close(b_lean_obj_arg socket) {
  disconnect(lean_get_external_data(socket));
  return lean_io_result_mk_ok(lean_box(0));
}

// A cancel handle: an eventfd. Firing it makes a call in `wait_fd` that polls it fail as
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
