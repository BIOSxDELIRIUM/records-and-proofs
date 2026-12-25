#!/bin/bash
# Compiles both files with Lean 4.36.0 and checks that the theorems use no axioms besides the three standard ones.
set -euo pipefail
cd "$(dirname "$0")"
check() {                                    # file, theorem
  out=$("${LEAN:-lean}" "$1" 2>&1) || { echo "$out"; echo "FAILED: $1"; exit 1; }
  if grep -qE "error|sorry" <<< "$out"; then echo "$out"; echo "INCOMPLETE: $1"; exit 1; fi
  line=$(tr -s '\n ' ' ' <<< "$out" | grep -oE "'$2' depends on axioms: \[[^]]*\]") || { echo "MISSING: $2"; exit 1; }
  [ "$line" = "'$2' depends on axioms: [propext, Classical.choice, Quot.sound]" ] || { echo "AXIOMS: $line"; exit 1; }
  echo "$line"
}
check Theorem1.lean IntegralMultipartiteThm1.theorem1_infinitely_many_all_s
check Theorem1.lean IntegralMultipartiteThm1.theorem1_integral_multipartite_all_s_ge_2
check Theorem2.lean DistanceIntegral.distance_integral_all_s
echo "BOTH THEOREMS CHECKED"
