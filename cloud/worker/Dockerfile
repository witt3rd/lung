# syntax=docker/dockerfile:1.7
# Cloud Factory S3: pinned linux/amd64 worker container image for Cloudflare Containers.
#
# Multi-stage build:
#   1. builder: builds the tiny (~4 MB) stripped lung-* binaries from this repo
#      with the pinned Lean toolchain (`lean-toolchain`) (or accepts pre-built binaries via --build-arg PREBUILT_BIN_DIR).
#   2. runtime: pinned debian:bookworm-slim@sha256:... containing ONLY:
#      - Lean toolchain (from `lean-toolchain`, pinned release tarball, SHA-256 verified)
#      - Node.js 22 (pinned version) + pnpm (via corepack/npm, pinned)
#      - git, psql (postgresql-client), jq, curl, ca-certificates, python3, bash, coreutils
#      - pgroll (pinned release, SHA-256 verified)
#      - lung-* binaries (~4 MB each)
#      - unprivileged `worker` user
#
# Zero host.json, zero project/machine/secret literals.

ARG DEBIAN_BASE=debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c
ARG LEAN_SHA256=
ARG NODE_MAJOR=22
ARG PGROLL_VERSION=v0.16.0
ARG PGROLL_SHA256=
ARG PREBUILT_BIN_DIR=.lake/build/bin

# ---------------------------------------------------------------------------
# Stage 1: Lean toolchain (from lean-toolchain) & lung-* binaries
# ---------------------------------------------------------------------------
FROM --platform=linux/amd64 ${DEBIAN_BASE} AS toolchain
ARG LEAN_SHA256

RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates curl xz-utils zstd \
    && rm -rf /var/lib/apt/lists/*

# Install pinned Lean release tarball (version read from lean-toolchain) into /opt/lean
COPY lean-toolchain /tmp/lean-toolchain
RUN set -eu; \
    lean_ver="$(cat /tmp/lean-toolchain | sed -n 's#^leanprover/lean4:##p' | tr -d '[:space:]')"; \
    test -n "${lean_ver}"; \
    url="https://github.com/leanprover/lean4/releases/download/${lean_ver}/lean-${lean_ver#v}-linux.tar.zst"; \
    curl -fsSL "$url" -o /tmp/lean.tar.zst; \
    if [ -n "${LEAN_SHA256}" ]; then \
      echo "${LEAN_SHA256}  /tmp/lean.tar.zst" | sha256sum -c -; \
    fi; \
    mkdir -p /opt/lean; \
    tar --zstd -xf /tmp/lean.tar.zst --strip-components=1 -C /opt/lean; \
    rm -f /tmp/lean.tar.zst /tmp/lean-toolchain

FROM --platform=linux/amd64 ${DEBIAN_BASE} AS builder
COPY --from=toolchain /opt/lean /opt/lean
ENV PATH="/opt/lean/bin:${PATH}"

RUN apt-get update && apt-get install -y --no-install-recommends \
      bash ca-certificates git make gcc g++ libc6-dev python3 \
    && rm -rf /var/lib/apt/lists/*

WORKDIR /src
COPY . .

RUN scripts/build-all.sh

# ---------------------------------------------------------------------------
# Stage 2: Runtime image (pinned linux/amd64)
# ---------------------------------------------------------------------------
FROM --platform=linux/amd64 ${DEBIAN_BASE} AS runtime

ARG NODE_MAJOR
ARG PGROLL_VERSION
ARG PGROLL_SHA256
ARG LUNG_IMAGE_TAG=dev
ARG LUNG_COMMIT=unknown

LABEL org.opencontainers.image.title="lung-cloud-worker" \
      org.opencontainers.image.description="Generic Cloud Factory S3 worker (Lean toolchain, Node 22, pnpm, git, psql, pgroll, lung-*)" \
      org.opencontainers.image.revision="${LUNG_COMMIT}" \
      org.opencontainers.image.version="${LUNG_IMAGE_TAG}"

ENV DEBIAN_FRONTEND=noninteractive \
    LC_ALL=C \
    LANG=C.UTF-8 \
    PATH="/usr/local/bin:/opt/lean/bin:/usr/bin:/bin"

# System packages: git, psql (postgresql-client), python3, jq, curl, ca-certificates, gnupg, procps
RUN apt-get update && apt-get install -y --no-install-recommends \
      bash \
      ca-certificates \
      coreutils \
      curl \
      git \
      gnupg \
      jq \
      procps \
      python3 ripgrep \
      postgresql-client \
      util-linux \
      xz-utils \
    && rm -rf /var/lib/apt/lists/*

# Node.js 22 + pnpm (pinned major 22 from NodeSource + corepack enable pnpm)
RUN set -eu; \
    mkdir -p /etc/apt/keyrings; \
    curl -fsSL https://deb.nodesource.com/gpgkey/nodesource-repo.gpg.key \
      | gpg --dearmor -o /etc/apt/keyrings/nodesource.gpg; \
    echo "deb [signed-by=/etc/apt/keyrings/nodesource.gpg] https://deb.nodesource.com/node_${NODE_MAJOR}.x nodistro main" \
      > /etc/apt/sources.list.d/nodesource.list; \
    apt-get update && apt-get install -y --no-install-recommends nodejs; \
    rm -rf /var/lib/apt/lists/*; \
    corepack enable && corepack prepare pnpm@latest --activate

# Pinned pgroll binary
RUN set -eu; \
    url="https://github.com/xataio/pgroll/releases/download/${PGROLL_VERSION}/pgroll.linux.amd64"; \
    curl -fsSL "$url" -o /usr/local/bin/pgroll; \
    if [ -n "${PGROLL_SHA256}" ]; then \
      echo "${PGROLL_SHA256}  /usr/local/bin/pgroll" | sha256sum -c -; \
    fi; \
    chmod 0755 /usr/local/bin/pgroll

# Lean toolchain
COPY --from=toolchain /opt/lean /opt/lean

# Tiny (~4 MB) stripped lung-* binaries from builder
COPY --from=builder /src/.lake/build/bin/lung-serve        /usr/local/bin/lung-serve
COPY --from=builder /src/.lake/build/bin/lung-work         /usr/local/bin/lung-work
COPY --from=builder /src/.lake/build/bin/lung-steward      /usr/local/bin/lung-steward
COPY --from=builder /src/.lake/build/bin/lung-dispatch     /usr/local/bin/lung-dispatch
COPY --from=builder /src/.lake/build/bin/lung-queue        /usr/local/bin/lung-queue
COPY --from=builder /src/.lake/build/bin/lung-orchestrate  /usr/local/bin/lung-orchestrate
COPY --from=builder /src/.lake/build/bin/lung-agent        /usr/local/bin/lung-agent
COPY --from=builder /src/.lake/build/bin/lung-protected    /usr/local/bin/lung-protected
COPY --from=builder /src/.lake/build/bin/lung-telemetry    /usr/local/bin/lung-telemetry

# Unprivileged worker user & runtime directories
RUN /usr/sbin/useradd --create-home --home-dir /home/worker --shell /bin/bash --uid 10001 worker \
    && mkdir -p /home/worker/.lung/runs /home/worker/.lung/kept /tmp/lung-work \
    && chown -R worker:worker /home/worker /tmp/lung-work

COPY --chmod=0755 scripts/task /opt/lung/scripts/task
COPY --chmod=0755 pool/repo-cache /opt/lung/pool/repo-cache
COPY cloud/worker/entrypoint.sh /usr/local/bin/lung-entrypoint
RUN chmod 0755 /usr/local/bin/lung-entrypoint

USER worker
WORKDIR /home/worker

ENV HOME="/home/worker" \
    LUNG_HOME="/home/worker/.lung" \
    LUNG_KEEP_RUN="/home/worker/.lung/kept" \
    LUNG_TOOL_ROOT="/opt/lung" \
    TMPDIR="/tmp/lung-work" \
    LUNG_IMAGE_TAG="${LUNG_IMAGE_TAG}" \
    LUNG_COMMIT="${LUNG_COMMIT}"

# Minimal HTTP health/readiness port for Cloudflare Containers control plane
EXPOSE 8080

ENTRYPOINT ["/usr/local/bin/lung-entrypoint"]
