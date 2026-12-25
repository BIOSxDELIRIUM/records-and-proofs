#!/bin/bash
# bash run.sh PROCESSES [GOAL] : refute all cases and check every refutation; the result goes to cases_new.txt.
# GOAL 65 (the default): 3682 cases. GOAL 64: 3681 cases and the 68 parts of the case Z = {0} from split.py.
# Needs cadical (1.7 or later) and cake_lpr in the PATH or in CADICAL and CAKE_LPR, and 2 GB of memory per process.
# A refutation goes through a pipe from the solver to the checker, so nothing large is stored. ONLY='^6 ' takes only the lines that fit.
here=$(cd "$(dirname "$0")" && pwd); export here GOAL=${2:-65} CADICAL=${CADICAL:-cadical} CAKE_LPR=${CAKE_LPR:-cake_lpr} OUT=${OUT:-cases_new.txt}
one() { read z Z C <<< "$1"; d=$(mktemp -d); python3 "$here/case.py" "$Z" $d/f.cnf $GOAL $C; mkfifo $d/p; s=$(date +%s)
  "$CADICAL" -q --lrat --no-binary $d/f.cnf $d/p > $d/out & v=$("$CAKE_LPR" --CML_HEAP_SIZE=2000 --CML_STACK_SIZE=500 $d/f.cnf $d/p 2>&1 | tail -n 1); wait
  echo "$z $Z${C:+ $C} | $(grep '^s' $d/out) | $v | $(( $(date +%s) - s )) | $(sha256sum $d/f.cnf | cut -c1-64)" >> "$OUT"; rm -r $d; }
export -f one; rm -f "$OUT"
list() { if [ "$GOAL" = 64 ]; then python3 "$here/patterns.py" | grep -v '^1 0$'; python3 "$here/split.py" | sed 's/^/1 0 /'; else python3 "$here/patterns.py"; fi | grep -E "${ONLY:-.}"; }
list | tr '\n' '\0' | xargs -0 -P ${1:-4} -I{} bash -c 'one "$1"' _ {}
N=$(list | wc -l); n=$(wc -l < "$OUT"); v=$(grep -c '| s UNSATISFIABLE | s VERIFIED UNSAT |' "$OUT")
echo "cases $((N)), refuted and verified $((v))"; [ "$n" -eq "$N" ] && [ "$v" -eq "$N" ]
