#!/bin/bash
# One command for everything in paper.tex that a computer verifies.  About one minute on one core.
#   ./check_all.sh            (uses $PY, default: python3 with numpy, scipy, sympy, mpmath)
# Prints one line per check and ALL CHECKS PASSED at the end; exits with status 1 on any failure.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}
CC=${CC:-cc}
fail=0
run() {   # run NAME COMMAND...: keep the last two lines of the output, record failures
  local name=$1; shift
  local t0=$SECONDS
  local out
  out=$("$@" 2>&1); local st=$?
  printf '%-58s %s (%ds)\n' "$name" "$( [ $st -eq 0 ] && echo ok || echo FAILED)" $((SECONDS - t0))
  echo "$out" | tail -n 2 | sed 's/^/      /'
  [ $st -eq 0 ] || fail=1
}
certified() { "$@" | tee /dev/stderr | grep -q "^CERTIFIED"; }
certified_empty() { "$@" | tee /dev/stderr | grep -q "CERTIFIED EMPTY"; }

run "exact algebra (Lemmas 4.1, 5.1, 6.1, 6.6; formula 3.2)" "$PY" -I exact_algebra.py
run "Proposition 5.3, interval arithmetic (main check)"        certified "$PY" -I prop_finite_check.py
$CC -O2 -ffp-contract=off -o lab_programs/cert3 lab_programs/cert3.c -lm || fail=1
run "Proposition 5.3, lab program in C (grid 4000)"            certified ./lab_programs/cert3 0.08 4000
run "Proposition 5.3, lab program in numpy (grid 2000)"        bash -c "'$PY' -I lab_programs/cert3_independent.py 2000 12 | tee /dev/stderr | grep -q 'unresolved 0 CERTIFIED' && echo CERTIFIED"
$CC -O2 -ffp-contract=off -o second_proof/cert_alt second_proof/cert_alt.c -lm || fail=1
run "second proof: certificate (grid 1000 x 2000)"             certified_empty ./second_proof/cert_alt 4.8 1000 2000 0.043 0
run "second proof: exact algebra"                              bash -c "out=\$('$PY' -I second_proof/alt_exact.py); echo \"\$out\"; ! echo \"\$out\" | grep -q False && echo \"\$out\" | grep -q 'coefficients: number 36 min 0' && echo \"\$out\" | grep -q 'W(0.043)= -'"
run "numerical tests on random bodies (evidence only)"        "$PY" -I random_bodies.py --quick
run "Table 1"                                                  "$PY" -I examples.py
if [ $fail -eq 0 ]; then echo "ALL CHECKS PASSED"; else echo "SOME CHECK FAILED"; exit 1; fi
