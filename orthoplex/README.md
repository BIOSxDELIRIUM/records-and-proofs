# Two solved packing problems

**How should 50 four-dimensional subspaces of R^9 be placed so that the two closest ones are as far apart as possible? And 70 four-dimensional subspaces of R^11?** Both questions now have an exact answer, with a proof that a computer can check in about a minute.

## Statements

The squared chordal distance of two n-dimensional subspaces with orthogonal projections P and Q is d^2 = n - tr(PQ).

**Theorem 1.** There are 50 four-dimensional subspaces of R^9 with all pairwise d^2 >= 20/9.

**Theorem 2.** There are 70 four-dimensional subspaces of R^11 with all pairwise d^2 >= 28/11. We certify two packings with different structures.

These values cannot be improved: for N > D+1, D = (m-1)(m+2)/2, no packing of N subspaces can have all d^2 above n(m-n)/m (the *orthoplex bound* of Conway, Hardin and Sloane, 1996). So the best possible smallest distance is exactly 20/9 for N = 46, ..., 50 in R^9 and exactly 28/11 for N = 67, ..., 70 in R^11.

**Theorem 3.** Let n <= m/2. At most D + floor(D/r) subspaces of dimension n in R^m can meet the orthoplex bound, where r = ceil(m/n) if n does not divide m, and r = m/n - 1 if it does. For n = 4 this gives 58 in R^9 and 86 in R^11.

## Check it yourself

```
python3 orthoplex/verify.py
```

Standard library only. Every decision is made on integers and fractions; there is no floating point in the argument. The files in [points](points) hold the three certificates: a centre with 50 decimals, the groups described below, an approximate inverse and a radius.

## Why it is true

Put V_i = P_i - (n/m) I. These are vectors in the D-dimensional space of traceless symmetric matrices, and <V_i, V_j> = n(m-n)/m - d^2. So "all distances meet the bound" means "all inner products are at most 0".

**Lemma.** Let vectors have pairwise inner products <= 0, and let the graph of the strictly negative pairs be connected. Then in every linear relation all coefficients are nonzero and have the same sign; in particular the vectors span a space of dimension at least their number minus one.
*Proof.* Let x be the part of the relation with positive coefficients; it equals minus the other part, so |x|^2 <= 0 and x = 0. Then 0 = <x, v> for every other vector v, a sum of nonpositive terms, so no negative pair joins v to the positive part. By connectedness there is nothing else.

*The bound.* If all pairs were negative, N-1 of the vectors would be independent, so N <= D+1.

*Theorem 3.* Split the vectors into the connected groups. Different groups are orthogonal, so their ranks add up to at most D, and N is at most D plus the number c of groups with a relation. In such a group of k members the relation reads sum w_i P_i = I with positive weights. If (k-1)n < m, some unit vector x is orthogonal to all members but one, so x = w_i P_i x and w_i = 1; this holds for every i, and the trace gives kn = m. Hence every group with a relation has rank at least r, and rc <= D.

*Theorems 1 and 2.* In our packings the groups have 29, 5, 4, 4, 4, 4 members (R^9), and 47, 7, 6, 5, 5 or 45, 8, 6, 6, 5 members (R^11); their ranks add up to D. It is enough to have orthogonality between groups (770, 1268 and 1347 independent equations; the few remaining zeros follow from the dimension count) and strictly negative products inside groups. The verifier shows with a Newton-Kantorovich argument that an exact solution of all equations exists within 3e-47 of the stated centre, and that the products inside the groups stay below -0.0009 there.

| packing | equations | residual at the centre | defect of the inverse | largest product inside a group |
|---|---|---|---|---|
| 50 in R^9 | 770 | 2.7e-49 | 1.2e-5 | -1.1e-3 |
| 70 in R^11, first | 1268 | 3.6e-49 | 2.1e-5 | -1.6e-3 |
| 70 in R^11, second | 1347 | 3.6e-49 | 2.2e-5 | -9.4e-4 |

## What was known, and what we do not claim

- In Henry Cohn's [table](https://cohn.mit.edu/grassmannian) (21 December 2026) the best values for these N were 2.2219023121 and 2.5451726522, below the bound. The bound was marked as met, to ten decimals, up to N = 49 and N = 69.
- The searches started from public configurations: [nondoli11](https://github.com/nondoli11/grassmannian-records) for R^9 and [Benjamin Meadows](https://github.com/TheBenMeadows/packing-records) for R^11.
- Priority was compared with that table and a few literature searches only. Theorem 3 is elementary and may be known. If you know an earlier source, please open an issue.
- The packings were found, the proofs devised and the texts written by an AI system, Claude Opus 5.6, run by the lab. Nothing here has been refereed: rely on the certificate, not on us.
