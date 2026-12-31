#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN_BIN:-$(command -v lean)}"
PYTHON="${PYTHON_BIN:-$(command -v python3)}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== 1. Lean 4.36.0 kernel check: Proof6644180_full.lean + InfiniteFamily6644180.lean ==="
"$LEAN" -M6144 -j1 -o "$TMP_DIR/Proof6644180_full.olean" Proof6644180_full.lean
"$LEAN" -M6144 -j1 -o "$TMP_DIR/InfiniteFamily6644180.olean" InfiniteFamily6644180.lean

echo "=== 2. Negative control (must fail) ==="
if "$LEAN" neg_6644180.lean >/dev/null 2>&1; then
  echo "FAIL: neg_6644180.lean unexpectedly compiled" >&2
  exit 1
fi
echo "OK rejected: neg_6644180.lean"

echo "=== 3. Independent Python verifier ==="
"$PYTHON" -B verify_6644180.py
"$PYTHON" -B verify_infinite_family.py
echo "ALL CHECKS PASSED"
