#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN_BIN:-$(command -v lean)}"
PYTHON="${PYTHON_BIN:-$(command -v python3)}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== 1. Lean 4.36.0 kernel check: TradeBounds, Witnesses, K22Sound, K22T0 ==="
for lf in Kts15TradeBounds.lean Kts15Witnesses.lean Kts15K22Sound.lean Kts15K22T0.lean; do
  mod="${lf%.lean}"
  "$LEAN" -M6144 -j1 -o "$TMP_DIR/${mod}.olean" "$lf"
done

echo "=== 2. Negative controls (must fail) ==="
for neg in Kts15NegCtrl.lean Kts15K22T0NegCtrl.lean neg_ctrl_1895860.lean; do
  if "$LEAN" "$neg" >/dev/null 2>&1; then
    echo "FAIL: $neg unexpectedly compiled" >&2
    exit 1
  fi
  echo "OK rejected: $neg"
done

echo "=== 3. Independent Python verifiers (all 1,830 trees + 24 witnesses + neg controls) ==="
"$PYTHON" -B verify_kts15.py
"$PYTHON" -B verify_k22_all.py
"$PYTHON" -B verify_1895860.py
echo "ALL CHECKS PASSED"
