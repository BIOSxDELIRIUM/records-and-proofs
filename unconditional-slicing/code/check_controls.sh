#!/bin/bash
# Negative controls: each of these must print NOT CERTIFIED.  About two minutes.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}
CC=${CC:-cc}
$CC -O2 -ffp-contract=off -o lab_programs/cert3 lab_programs/cert3.c -lm
$CC -O2 -ffp-contract=off -o second_proof/cert_alt second_proof/cert_alt.c -lm
echo "Proposition 5.3 with 5 replaced by 4.99:";  "$PY" -I prop_finite_check.py --threshold 4.99 | tail -1
echo "Proposition 5.3 without the cut p^2 >= 1.08:"; "$PY" -I prop_finite_check.py --x0 0 | tail -1
echo "C program, threshold 4.99:"; ./lab_programs/cert3 0.08 4000 4.99 | tail -1
echo "C program, no cut:";         ./lab_programs/cert3 0 4000 | tail -1
echo "second proof without the near-cylinder exclusion:"; ./second_proof/cert_alt 4.8 1000 2000 0.0 0 | tail -2 | head -1
echo "second proof with the constant 24/5 replaced by 6:"; ./second_proof/cert_alt 6.0 1000 2000 0.043 0 | tail -2 | head -1
