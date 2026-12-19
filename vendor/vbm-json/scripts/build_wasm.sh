#!/usr/bin/env bash
# Usage after lake build LeanJson:static: build_wasm.sh OUT.wasm [EXTRA.c...]
set -euo pipefail
. "$(dirname "$0")/build_native.sh"
extract wasm "$@"
