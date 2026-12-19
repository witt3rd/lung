#!/usr/bin/env bash
# Test the ABI header generator and ABI checker against real family ABI descriptions (vbm-sse, vbm-json)
# and verify negative self-tests fail as expected.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
t=$(mktemp -d); trap 'rm -rf "$t"' EXIT

# 1. Check existing family headers against their ABI JSONs (with negative self-tests)
python3 "$here/scripts/abi/check_abi.py" "$here/../vbm-sse/abi/vbm_sse.abi.json" "$here/../vbm-sse/include/vbm_sse.h" --selftest
python3 "$here/scripts/abi/check_abi.py" "$here/../vbm-json/abi/vbm_json.abi.json" "$here/../vbm-json/include/vbm_json.h" --selftest

# 2. Generate headers from both ABI JSONs, check them with check_abi.py, and compile them freestanding + hosted
for pair in "vbm-sse:vbm_sse" "vbm-json:vbm_json"; do
  lib=${pair%%:*}
  mod=${pair##*:}
  abi="$here/../$lib/abi/$mod.abi.json"
  hdr="$t/$mod.h"
  python3 "$here/scripts/abi/gen_header.py" "$abi" --out "$hdr"
  python3 "$here/scripts/abi/gen_header.py" "$abi" --check "$hdr"
  python3 "$here/scripts/abi/check_abi.py" "$abi" "$hdr" --selftest
  echo "#include \"$hdr\"" > "$t/use_$mod.c"
  ${CC:-clang} -fsyntax-only -Wall -Wextra -Werror "$t/use_$mod.c"
  ${CC:-clang} -fsyntax-only -ffreestanding -nostdinc -Wall -Wextra -Werror "$t/use_$mod.c"
done

# 3. Negative test for gen_header.py --check drift detection
echo "/* drift */" >> "$t/vbm_sse.h"
if python3 "$here/scripts/abi/gen_header.py" "$here/../vbm-sse/abi/vbm_sse.abi.json" --check "$t/vbm_sse.h" 2>/dev/null; then
  echo "test_abi: gen_header --check failed to reject drifted header" >&2
  exit 1
fi

echo "ran: abi_gen: 3 cases"
