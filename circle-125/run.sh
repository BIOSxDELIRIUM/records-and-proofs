#!/bin/bash
# bash run.sh PROCESSES [GOAL] : refute all 3682 cases and check every refutation; the result goes to cases_new.txt.
# Needs cadical (1.7 or later) and cake_lpr in the PATH or in CADICAL and CAKE_LPR, and 2 GB of memory per process.
# A refutation goes through a pipe from the solver to the checker, so nothing large is stored.
here=$(cd "$(dirname "$0")" && pwd); export here GOAL=${2:-65} CADICAL=${CADICAL:-cadical} CAKE_LPR=${CAKE_LPR:-cake_lpr} OUT=${OUT:-cases_new.txt}
one() { read z Z <<< "$1"; d=$(mktemp -d); python3 "$here/case.py" "$Z" $d/f.cnf $GOAL; mkfifo $d/p; s=$(date +%s)
  "$CADICAL" -q --lrat --no-binary $d/f.cnf $d/p > $d/out & v=$("$CAKE_LPR" --CML_HEAP_SIZE=2000 --CML_STACK_SIZE=500 $d/f.cnf $d/p 2>&1 | tail -n 1); wait
  echo "$z $Z | $(grep '^s' $d/out) | $v | $(( $(date +%s) - s )) | $(sha256sum $d/f.cnf | cut -c1-64)" >> "$OUT"; rm -r $d; }
export -f one; rm -f "$OUT"
python3 "$here/patterns.py" | tr '\n' '\0' | xargs -0 -P ${1:-4} -I{} bash -c 'one "$1"' _ {}
n=$(wc -l < "$OUT"); v=$(grep -c '| s UNSATISFIABLE | s VERIFIED UNSAT |' "$OUT"); echo "cases $n, refuted and verified $v"; [ "$n" = 3682 ] && [ "$v" = 3682 ]
