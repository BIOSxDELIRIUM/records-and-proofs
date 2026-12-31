#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN_BIN:-$(command -v lean)}"
PYTHON="${PYTHON_BIN:-$(command -v python3)}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== 1. Lean 4.36.0 kernel check: PbdEssential323334.lean ==="
"$LEAN" -M6144 -j1 -o "$TMP_DIR/PbdEssential323334.olean" PbdEssential323334.lean

echo "=== 2. Negative controls (must fail) ==="
for neg in negative_control.lean neg_control_petersen.lean; do
  if "$LEAN" "$neg" >/dev/null 2>&1; then
    echo "FAIL: $neg unexpectedly compiled" >&2
    exit 1
  fi
  echo "OK rejected: $neg"
done

echo "=== 3. Independent Python verifiers ==="
"$PYTHON" -B verify_637305.py
"$PYTHON" -B independent_verify_637305.py
echo "ALL CHECKS PASSED"
