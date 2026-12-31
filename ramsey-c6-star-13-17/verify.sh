#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
LEAN="${LEAN_BIN:-$(command -v lean)}"
PYTHON="${PYTHON_BIN:-$(command -v python3)}"
TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

echo "=== 1. Lean 4.36.0 kernel check: RC6Star.lean + fidelity_tail_7034413.lean ==="
cat RC6Star.lean fidelity_tail_7034413.lean > "$TMP_DIR/CombinedRC6Star.lean"
"$LEAN" -M6144 -j1 -o "$TMP_DIR/CombinedRC6Star.olean" "$TMP_DIR/CombinedRC6Star.lean"

echo "=== 2. Negative controls (must fail) ==="
for neg in negative_control.lean neg_7034413_star.lean neg_7034413_c6_n16.lean; do
  if "$LEAN" "$neg" >/dev/null 2>&1; then
    echo "FAIL: $neg unexpectedly compiled" >&2
    exit 1
  fi
  echo "OK rejected: $neg"
done

echo "=== 3. Independent Python witness verification ==="
"$PYTHON" -B verify_7034413.py
echo "ALL CHECKS PASSED"
