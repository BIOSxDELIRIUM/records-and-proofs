# Two packings that meet the orthoplex bound

**How should 50 four-dimensional subspaces of R^9 be placed so that the two closest ones are as far apart as possible? And 70 four-dimensional subspaces of R^11?** Both questions now have an exact answer. The proof is on this page; its numerical part is a certificate that a program checks in about a minute.

## Statements

The squared chordal distance of two n-dimensional subspaces with orthogonal projections P and Q is d^2 = n - tr(PQ).

**Theorem 1.** There are 50 four-dimensional subspaces of R^9 with all pairwise d^2 >= 20/9.

**Theorem 2.** There are 70 four-dimensional subspaces of R^11 with all pairwise d^2 >= 28/11. We certify two packings with different structures.

These values cannot be improved: for N > D+1, D = (m-1)(m+2)/2, no packing of N subspaces can have all d^2 above n(m-n)/m (the *orthoplex bound* of Conway, Hardin and Sloane, 1996). So the best possible smallest squared distance is exactly 20/9 for N = 46, ..., 50 in R^9 and exactly 28/11 for N = 67, ..., 70 in R^11.

**Theorem 3.** Let n <= m/2. At most D + floor(D/r) subspaces of dimension n in R^m can have all pairwise d^2 >= n(m-n)/m, where r = ceil(m/n) if n does not divide m, and r = m/n - 1 if it does. For n = 4 this gives 58 in R^9 and 86 in R^11. (For n > m/2 replace n by m-n: orthogonal complements have the same chordal distances.)

Theorems 1 and 2 are existence theorems. The decimals in [points](points) are not the packing itself: they miss the equations by about 1e-49, and the proof shows that an exact packing lies within 3e-47 of them. We have no closed form for it.

### Update on 30 December 2026

For four-planes in real dimension eleven the maximum number meeting the squared-distance threshold 28/11 now lies **between 71 and 81**. [Duncan Bentley’s certificate](https://zenodo.org/records/25766119) attains 71. His [proof notes](https://gitlab.com/duncanmarcbentley/grassmannian-orbit-packings/-/raw/main/docs/exact-11-4-71.md) explain the connection to the construction above.

Theorem 3 above remains valid. Our [new cardinality theorem](https://biosxdelirium.github.io/planes/orthoplex-81.pdf) uses a stronger constraint on the number of terms in a positive dependence of centered projections. Write g = gcd(m,n) and s = floor((m²−1)/(n(m−n)+g²)). The new bound is **D + floor(D/s)**, where D = (m−1)(m+2)/2. The parameter r in the earlier theorem keeps its original meaning.

| m | n | D | Earlier r | New s | Theorem 3 | New upper bound |
|---|---|---|---|---|---|---|
| 9 | 4 | 44 | 3 | 3 | 58 | 58 |
| 11 | 4 | 65 | 3 | 4 | 86 | **81** |

For dimension eleven, s = floor(120/29) = 4, giving 65 + floor(65/4) = 81. The [Lean proof and replay instructions](https://biosxdelirium.github.io/planes/orthoplex-81.zip) cover all real dimensions with 0 < n < m. The [calculator](https://biosxdelirium.github.io/planes/) illustrates the count. These arguments leave sizes 72 through 81 open in dimension eleven and 51 through 58 in dimension nine. AI agents prepared the follow-up. It has had no external peer review.

## Check it yourself

```
python3 orthoplex/verify.py
```

Standard library only. Every decision is made on integers and fractions; there is no floating point in the argument. The files in [points](points) hold the three certificates: a centre with 50 decimals, the groups described below, a matrix S (an approximate inverse, see the last part of the proof) and a radius.

What you have to trust: the argument on this page, the program (about 320 lines) and the integer arithmetic of Python. Theorems 1 and 2 are also proved in Lean 4 with Mathlib, starting from the same points: [lean](../lean). There you have to trust only the kernel of Lean and the statements. Theorem 3 is not in Lean.

## Why it is true

Put V_i = P_i - (n/m) I. These are vectors in the D-dimensional space of traceless symmetric matrices, and <V_i, V_j> = n(m-n)/m - d^2. So "all distances meet the bound" means "all inner products are at most 0".

**Lemma 1.** Let vectors have pairwise inner products <= 0, and let the graph of the strictly negative pairs be connected. Then in every linear relation that is not identically zero all coefficients are nonzero and have the same sign; in particular any choice of all but one of the vectors is independent.
*Proof.* Change signs so that some coefficient is positive. Let x be the part of the relation with positive coefficients; it equals minus the other part, so |x|^2 <= 0 and x = 0. Then 0 = <x, v> for every other vector v, a sum of nonpositive terms, so no negative pair joins v to the positive part. By connectedness there is nothing else.

*The bound.* If all pairs were negative, N-1 of the vectors would be independent, so N <= D+1.

*Theorem 3.* Split the vectors into groups, the connected components of the graph of strictly negative pairs. Different groups are orthogonal, so their ranks (the dimensions of their spans) add up to at most D. By Lemma 1 a group of k members has rank k or, if there is a relation, k-1. So N is at most D plus the number c of groups with a relation. In such a group of k members the relation reads sum w_i P_i = I with positive weights. If (k-1)n < m, some unit vector x is orthogonal to all members but one, so x = w_i P_i x and w_i = 1; this holds for every i, and the trace gives kn = m. Hence every group with a relation has rank k-1 >= r, and rc <= D.

*Theorems 1 and 2.* In our packings the groups have 29, 5, 4, 4, 4, 4 members (R^9), and 47, 7, 6, 5, 5 or 45, 8, 6, 6, 5 members (R^11). Call one member of each group *extra* and the others *basis members*; there are exactly D basis members.

**Lemma 2.** Suppose that <V_i, V_j> = 0 for every pair from different groups with at least one basis member, and that inside a group all products are <= 0 and the strictly negative pairs connect it. Then <V_i, V_j> = 0 also for two extra members.
*Proof.* By Lemma 1 the basis members of a group are independent; let W_a be their span. The W_a are pairwise orthogonal and their dimensions add up to D, so they fill the whole space. The extra member of group a is orthogonal to every other W_b, so it lies in W_a, and W_a is orthogonal to W_b.

So it is enough to solve 770, 1268 and 1347 equations exactly while the products inside the groups stay negative. That is what the certificate shows.

## From the certificate to an exact solution

This section uses the names that `verify.py` prints. |.| is the Euclidean (Frobenius) norm, ||.|| the operator norm.

The unknown X = (Y_1, ..., Y_N) consists of m x n matrices whose columns span the subspaces, so P = Y M^-1 Y^T with M = Y^T Y. F(X) is the vector of the `size` numbers tr(P_i P_j) - n^2/m that must vanish, J is its Jacobian at the centre X0.

**Derivatives.** Let all singular values of Y be at least sigma, let Y move in the direction H, and put R = I - P, E = H M^-1 Y^T. Then |E| <= |H|/sigma and

    P'  = R E + E^T R,
    P'' = 2 R H M^-1 H^T R - 2 E^T R E - 2 R E^2 - 2 (R E^2)^T.

The two summands of P' are orthogonal, so |P'| <= sqrt(2) |H|/sigma. Each of the four summands of P'' has trace norm at most 2 |H|^2/sigma^2, so P'' has trace norm at most 8 |H|^2/sigma^2. If Y_i and Y_j move by H_i and H_j, the second derivative of tr(P_i P_j) is therefore at most

    (8 |H_i|^2 + 4 |H_i||H_j| + 8 |H_j|^2) / sigma^2 <= 10 (|H_i|^2 + |H_j|^2) / sigma^2.

This is the constant 10/sigma^2 in the program. Hence F' has the Lipschitz constant L = sqrt(size) 10/sigma^2 on every convex set where all singular values are at least sigma. The first derivative of tr(P_i P_j) in Y_i is 2 (I - P_i) P_j Y_i M_i^-1.

**What is computed**, always rounded to the safe side:

- mu >= |Y_i^T Y_i - I| for all i, so all singular values at X0 are at least 1 - mu; eta >= |F(X0)|;
- J~, which is J with every entry rounded down to a multiple of 10^-12, so |J - J~| <= eps = 10^-12 sqrt(2mn size);
- for the symmetric matrix S of the certificate: delta >= |I - J~ J~^T S|, and alpha^2 >= |S| (1 + delta). With A = J~^T S this gives |I - J~ A| <= delta and ||A||^2 = ||S J~ J~^T S|| <= alpha^2.

**The fixed point.** Let rho be the radius in the certificate and Phi(y) = y - F(X0 + A y) for |y| <= rho. On this ball X moves by at most alpha rho, so all singular values stay at least sigma = 1 - mu - alpha rho > 0. Then |Phi(0)| <= eta, and

    ||Phi'(y)|| <= q = delta + eps alpha + L alpha^2 rho.

The program checks q < 1 and eta + q rho <= rho. So Phi maps the ball into itself and is a contraction; its fixed point y gives F(X0 + A y) = 0 exactly, at the point Z = X0 + A y with |Z - X0| <= alpha rho.

**The inequalities.** Between X0 and Z every projection moves by at most sqrt(2) alpha rho/sigma and has norm sqrt(n), so every product <V_i, V_j> moves by at most kappa = 2 sqrt(2n) alpha rho/sigma. The program computes the products inside the groups at X0 exactly and checks that all of them are at most -(gamma + kappa) with gamma > 0. So they are negative at Z, and Lemma 2 finishes the proof.

| certificate | equations | eta | delta | alpha | q | distance from X0 to Z | largest product inside a group |
|---|---|---|---|---|---|---|---|
| 50 in R^9 | 770 | 2.7e-49 | 1.2e-5 | 26.2 | 1.2e-5 | 2.7e-47 | -1.1e-3 |
| 70 in R^11, first | 1268 | 3.6e-49 | 2.1e-5 | 18.5 | 2.1e-5 | 1.9e-47 | -1.7e-3 |
| 70 in R^11, second | 1347 | 3.6e-49 | 2.2e-5 | 16.8 | 2.2e-5 | 1.7e-47 | -9.4e-4 |

## What was known, and what we do not claim

- Henry Cohn's [table](https://cohn.mit.edu/grassmannian) of best known packings stars the rows whose value agrees with the bound to ten decimals. For four-dimensional subspaces of R^9 the last starred row was N = 49 (from the [collection of N. J. A. Sloane](https://neilsloane.com/grass/), 1997), in R^11 it was N = 69 ([Benjamin Meadows](https://github.com/TheBenMeadows/packing-records), November 2026). Until 23 December 2026 the table named no proof that the bound is met exactly for the starred rows N = 46 and 49 in R^9 (47 and 48 are not listed) and N = 67, 68, 69 in R^11. Theorems 1 and 2 cover these N as well, and the table now cites this repository for them.
- On 17 December 2026 [the table](https://web.archive.org/web/20261217170532/https://cohn.mit.edu/grassmannian/) showed 2.2219023121 for N = 50 ([nondoli11](https://github.com/nondoli11/grassmannian-records)) and 2.5451726522 for N = 70 ([C. Kremer](https://github.com/calistra-labs/calistra-math-proofs)); by 22 December it showed 2.2219023446 (VerifyHash) and 2.5453007238 (Meadows). All are below the bounds 2.2222222222... and 2.5454545454... For N = 69 in R^11 Meadows had come within 2e-45 of the bound; that it is met exactly was not claimed.
- Our searches started from public configurations: nondoli11 for R^9 and Meadows for R^11.
- The method is not new. Newton-Kantorovich proofs that a numerically known packing exists were given by H. Cohn, A. Kumar and G. Minton, *Optimal simplices and codes in projective spaces*, Geom. Topol. 20 (2016), by S. R. Davis in a [thesis](https://scholar.afit.edu/etd/7791/) on equichordal fusion frames (2024), and for other cells of this very table, on the simplex bound, by R. Vos ([data set](https://doi.org/10.5281/zenodo.21640498), July 2026) and C. Kremer ([calistra-math-proofs](https://github.com/calistra-labs/calistra-math-proofs), 2026).
- Theorem 3 is elementary and may be known. That at most 2D nonzero vectors of R^D can have pairwise inner products <= 0 is classical (R. A. Rankin, 1955); that 2D subspaces can meet the bound only for m = 2n is Corollary 2.7 of B. G. Bodmann and J. I. Haas, [Maximal orthoplectic fusion frames](https://arxiv.org/abs/1607.04546).
- Linear programming bounds for codes in Grassmannian spaces were developed by C. Bachoc ([2006](https://arxiv.org/abs/math/0610812)); when n divides m, Theorem 3 is her bound of degree two (Section 3.2 there with s = n^2/m), D m/(m-n) rounded down. When n does not divide m, Theorem 3 is smaller: 58 against 79 in R^9 and 86 against 102 in R^11. We have not found this case stated.
- Priority was compared with the table and a few literature searches only. If you know an earlier source, please open an issue.
- The packings were found, the proofs devised and the texts written by an AI system, Claude Opus 5.6, run by the lab. Nothing here has been refereed: rely on the certificate, not on us.
