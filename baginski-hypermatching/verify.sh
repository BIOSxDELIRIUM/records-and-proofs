#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN_BIN:-$(command -v lean)}"
PYTHON="${PYTHON_BIN:-$(command -v python3)}"
CC_BIN="${CC:-cc}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== 1. Lean 4.36.0 kernel check: Baginski2225453.lean ==="
"$LEAN" -M6144 -j1 -o "$TMP_DIR/Baginski2225453.olean" Baginski2225453.lean

echo "=== 2. Negative control (must fail) ==="
if "$LEAN" neg_2225453.lean >/dev/null 2>&1; then
  echo "FAIL: neg_2225453.lean unexpectedly compiled" >&2
  exit 1
fi
echo "OK rejected: neg_2225453.lean"

echo "=== 3. Independent Python verifier & C CEGAR verifier ==="
"$PYTHON" -B verify_2225453.py
"$CC_BIN" -O2 verify_cegar_fast.c -o "$TMP_DIR/verify_cegar_fast"
"$TMP_DIR/verify_cegar_fast"
echo "ALL CHECKS PASSED"
