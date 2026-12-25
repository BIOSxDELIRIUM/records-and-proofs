# Eight near misses: recorded packings that do not reach the simplex bound

For each of these packings the smallest distance agrees with the simplex bound to between six and twelve decimals. This folder proves that
within the radius below of each of them there is **no** exact packing on the bound. This is not a claim that
[Henry Cohn's table](https://cohn.mit.edu/grassmannian) is wrong: a star there says only that the printed distance agrees with a bound to
ten decimals. All eight rows stay open.

## Statement

Put c = n(nN - m) / (m(N - 1)). Reaching the bound means tr(P_i P_j) <= c for all pairs, and the smallest squared
chordal distance is then n - c. "Distance" below is geodesic distance between configurations: the square root of
the sum of the squares of all principal angles between U_i and U'_i.

| row | packing | bound n - c | packing has max tr - c = | radius of the ball | every configuration in the ball has min d^2 <= bound minus |
|---|---|---|---|---|---|
| (8,4,31) | table, starred | 31/15 | 2.31e-13 | 5e-5 | 2.19e-13 |
| | | | | 1e-4 | 1.71e-13 |
| (11,2,33) | table, starred | 27/16 | 4.64e-11 | 2e-4 | 4.59e-11 |
| | | | | 1e-3 | 1.87e-11 |
| (14,2,43) | [ours](../tight63/better), in the table, starred | 86/49 | 8.66e-13 | 3e-5 | 8.64e-13 |
| | | | | 3e-4 | 4.15e-13 |
| (15,2,46) | [ours](../tight63/better), in the table, starred | 1196/675 | 1.24e-12 | 4e-5 | 1.24e-12 |
| | | | | 4e-4 | 2.30e-13 |
| (12,2,35) | [ours](../tight63/better), in the table | 175/102 | 4.77e-11 | 1e-4 | 4.76e-11 |
| | | | | 1e-3 | 2.21e-11 |
| (11,3,46) | [ours](packing-11-3-46.txt), 25 December 2026 | 368/165 | 1.54e-9 | 3e-4 | 1.53e-9 |
| | | | | 3e-3 | 7.68e-10 |
| (7,2,18) | [ours](packing-7-2-18.txt), 25 December 2026 | 180/119 | 1.10e-10 | 1e-4 | 1.09e-10 |
| | | | | 1e-3 | 3.04e-11 |
| (8,3,29) | [ours](packing-8-3-29.txt), 25 December 2026 | 435/224 | 5.59e-7 | 1e-3 | 5.55e-7 |
| | | | | 1e-2 | 1.75e-7 |

(Precisely, the balls are centred at the point in the certificate; the recorded coordinates are within 6e-9 of it for (8,4,31), within
8.1e-6 for (11,2,33) and within 2e-15 for the others.) For example, near the table's packings the best value is
31/15 - 2.3e-13 = 2.0666666666..., 27/16 - 4.6e-11 = 1.6874999999...

**Not proved:** that the bound cannot be reached somewhere else.

## What was known

R. Vos, *Resolutions in the Conway-Hardin-Sloane Grassmannian packing table* (v2, 2026, [doi:10.5281/zenodo.21640498](https://doi.org/10.5281/zenodo.21640498)), had already reported strong numerical evidence of a local obstruction at the first two rows, and for (11,2,33) signs that the best value stays below the bound. This folder turns the local part into a proof, within the radius stated above.

## Check

    python3 check.py        standard library only, about a second

Every decision uses Python integers and fractions. Projections are rounded to 2^-200 and the rounding error is
added to every bound. The program also rejects three tampered certificates.

## Proof

Write f_ij = tr(P_i P_j) - c, E = N(N-1)/2 and S = sum of all P_i - (Nn/m) I. Since tr P_i = n,

    sum over i<j of f_ij  =  |S|^2 / 2.                                                    (*)

Take weights lambda_ij >= 0 with sum 1 (in the certificate) and Phi = sum lambda_ij f_ij. Then max f_ij >= Phi,
so it is enough to bound Phi from below on the ball. Move from the centre along geodesics,
P_i(t) = exp(t Z_i) P_i exp(-t Z_i), where Z_i is built from a map B_i : U_i -> U_i^perp and b^2 = sum |B_i|^2 <= R^2. (Z_i is the
skew-symmetric map that sends U_i to its complement by B_i and back by -B_i^T. |.| is the Frobenius norm unless the
operator norm is named; the term 2 rho R uses the operator norm.)
By Taylor, Phi(1) >= Phi(0) - g b - kappa b^2 / 2 where

* g bounds the first derivative: Phi'(0) = 2 sum <B_i, (I - P_i) H_i P_i> with H_i = sum_j lambda_ij P_j,
  so g = 2 (sum_i |(I - P_i) H_i P_i|^2)^(1/2);
* kappa bounds the negative part of the second derivative. With mu = lambda - 1/E, by (*),
  Phi = |S|^2/(2E) + sum mu_ij tr(P_i P_j). In the first term, (|S'|^2 + <S, S''>)/E, the square is >= 0,
  |S| <= |S(0)| + (2N)^(1/2) R and |S''| <= 2 2^(1/2) b^2. In the second put A_i = sum_j mu_ij P_j and
  rho = max_i sum_j |mu_ij|. The terms with P_i'' are tr([Z_i,[Z_i,P_i]] A_i), at most 2 |B_i|^2 times the
  spread (largest minus smallest eigenvalue) of A_i(t); that spread is at most sqrt(2) |A_i - (tr A_i/m) I|
  at t = 0 plus 2 rho R. The terms with P_i' P_j' are together at most 2 rho b^2.
  Hence kappa = 2 sqrt(2) (|S(0)| + (2N)^(1/2) R)/E + 2 max_i spread(A_i(0)) + 2 rho (1 + 2R).

The program checks Phi(0) - g R - kappa R^2/2 > 0. The weights are the Lagrange multipliers of the problem
"minimise max f_ij", so g is about 1e-14. For the first two rows they are within about 1e-6 of 1/E, and kappa is about 1e-5.

## Why ten digits of agreement do not mean attainment

By (*), a packing whose frame sum is off by |S| can have all pairs within |S|^2 / (N(N-1)) of c. Ten digits of
d^2 therefore fix the frame sum to about five. The table's (11,2,33) packing has |S| = 2.2e-4, its (8,4,31)
packing |S| = 1.5e-5.

## What was searched (numerics, no proof)

* The table's (11,2,33) packing has an exact cyclic symmetry of order 11 (three orbits of the shift of the
  coordinates). Counting equations and unknowns under it leaves one equation too many. 8784 random starts with
  that symmetry found only near misses. The smallest least-squares residual was not zero.
* Both table packings are strict local optima of "minimise max tr" (all multipliers positive, Hessian of the
  Lagrangian positive definite on the directions that keep the pairs equal). Other near misses exist: for
  (8,4,31) with a symmetry of order 3 (gap 6.6e-11), for (11,2,33) another of order 11 (gap 3.6e-10).
* Without symmetry the equations for (8,4,31) are also one more than the unknowns (469 against 468), so
  solving them is not to be expected. For (11,2,33) they are 21 more (560 against 539).
* Cyclic symmetries and a list of small groups, chosen by representation theory, gave no exact solution.

The other six packings were found by search over symmetry groups. In all eight cases the multipliers are positive and unique up to a factor.

## Files

check.py, cert-*.json (centre, weights, radii), packing-*.txt (our coordinates), table-*.txt (the table's coordinates, one vector per line:
Cohn's archive hdl.handle.net/1721.1/147005; the (8,4,31) file is the same as C. Kremer's in calistra-math-proofs),
make_cert.py (wrote the certificates from the numerical points; nothing in the proof depends on it).
