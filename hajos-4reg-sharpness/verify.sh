#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN_BIN:-$(command -v lean)}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== 1. Lean 4.36.0 kernel check: Hajos4Reg.lean + check_axioms_4061286.lean ==="
"$LEAN" -M6144 -j1 -o "$TMP_DIR/Hajos4Reg.olean" Hajos4Reg.lean
"$LEAN" -M6144 -j1 -o "$TMP_DIR/check_axioms_4061286.olean" check_axioms_4061286.lean

echo "=== 2. Negative controls (must fail) ==="
for neg in negative_control.lean neg_4061286_g0.lean; do
  if "$LEAN" "$neg" >/dev/null 2>&1; then
    echo "FAIL: $neg unexpectedly compiled" >&2
    exit 1
  fi
  echo "OK rejected: $neg"
done
echo "ALL LEAN CHECKS PASSED"
