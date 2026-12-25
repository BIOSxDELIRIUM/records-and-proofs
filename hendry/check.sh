#!/bin/bash
# Compiles the file with Lean 4.36.0 (about five minutes) and checks that its main theorems use no axioms besides the three standard ones.
set -euo pipefail
cd "$(dirname "$0")"
out=$("${LEAN:-lean}" HamiltonianPathGraphs.lean 2>&1) || { echo "$out"; echo FAILED; exit 1; }
if grep -qE "error|sorry" <<< "$out"; then echo "$out"; echo INCOMPLETE; exit 1; fi
for t in hendry_lower_bound_G2 hendry_odd_half_plus_one hendry_even_half_plus_one hendry_odd_half_plus_two hendry_all_open_up_to_17; do
  line=$(tr -s '\n ' ' ' <<< "$out" | grep -oE "'HendryHamPath.$t' depends on axioms: \[[^]]*\]") || { echo "MISSING: $t"; exit 1; }
  [ "$line" = "'HendryHamPath.$t' depends on axioms: [propext, Classical.choice, Quot.sound]" ] || { echo "AXIOMS: $line"; exit 1; }
  echo "$line"
done
echo "ALL FIVE THEOREMS CHECKED"
