// Trusted substrate: durable journal appends and SHA-256 (docs/trust-boundary.md).
// A journal record is one `write` of a complete line followed by `fsync`, so a crash leaves
// either the whole record or a torn tail that the reader drops. Nothing here is verified.
#define _POSIX_C_SOURCE 200809L
#include <lean/lean.h>
#include <openssl/evp.h>
#include <errno.h>
#include <fcntl.h>
#include <libgen.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

static lean_obj_res io_err(const char *what, int e) {
  char buf[256];
  snprintf(buf, sizeof buf, "%s: %s", what, strerror(e));
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(buf)));
}

static int fsync_dir_of(const char *path) {
  char *copy = strdup(path);
  if (!copy) return -1;
  int fd = open(dirname(copy), O_RDONLY | O_DIRECTORY | O_CLOEXEC);
  free(copy);
  if (fd < 0) return -1;
  int rc = fsync(fd);
  close(fd);
  return rc;
}

// Append `line` (which must end in '\n') to `path`: one write, then fsync (and fsync of the
// directory when the file was just created). Owner-only permissions.
LEAN_EXPORT lean_obj_res lung_journal_append(b_lean_obj_arg path, b_lean_obj_arg line,
                                             lean_obj_arg w) {
  (void)w;
  const char *p = lean_string_cstr(path);
  const char *s = lean_string_cstr(line);
  size_t n = lean_string_size(line) - 1;
  struct stat st;
  int existed = stat(p, &st) == 0;
  int fd = open(p, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC, 0600);
  if (fd < 0) return io_err("journal open", errno);
  size_t off = 0;
  while (off < n) {
    ssize_t r = write(fd, s + off, n - off);
    if (r < 0) {
      if (errno == EINTR) continue;
      int e = errno; close(fd);
      return io_err("journal write", e);
    }
    off += (size_t)r;
  }
  if (fsync(fd) != 0) { int e = errno; close(fd); return io_err("journal fsync", e); }
  close(fd);
  if (!existed && fsync_dir_of(p) != 0) return io_err("journal dir fsync", errno);
  return lean_io_result_mk_ok(lean_box(0));
}

// Cut `path` back to `len` bytes (drop a torn tail before appending again), durably.
LEAN_EXPORT lean_obj_res lung_journal_truncate(b_lean_obj_arg path, uint64_t len, lean_obj_arg w) {
  (void)w;
  int fd = open(lean_string_cstr(path), O_WRONLY | O_CLOEXEC);
  if (fd < 0) return io_err("journal open", errno);
  if (ftruncate(fd, (off_t)len) != 0) { int e = errno; close(fd); return io_err("journal truncate", e); }
  if (fsync(fd) != 0) { int e = errno; close(fd); return io_err("journal fsync", e); }
  close(fd);
  return lean_io_result_mk_ok(lean_box(0));
}

// Lower-case hex SHA-256 of a string's UTF-8 bytes.
LEAN_EXPORT lean_obj_res lung_sha256_hex(b_lean_obj_arg s) {
  unsigned char md[EVP_MAX_MD_SIZE];
  unsigned int mdlen = 0;
  EVP_MD_CTX *c = EVP_MD_CTX_new();
  if (c && EVP_DigestInit_ex(c, EVP_sha256(), NULL) == 1 &&
      EVP_DigestUpdate(c, lean_string_cstr(s), lean_string_size(s) - 1) == 1 &&
      EVP_DigestFinal_ex(c, md, &mdlen) == 1) {
    char hex[2 * EVP_MAX_MD_SIZE + 1];
    for (unsigned i = 0; i < mdlen; i++) snprintf(hex + 2 * i, 3, "%02x", md[i]);
    EVP_MD_CTX_free(c);
    return lean_mk_string(hex);
  }
  if (c) EVP_MD_CTX_free(c);
  return lean_mk_string("");
}
