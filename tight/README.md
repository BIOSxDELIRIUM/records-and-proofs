# Proofs for the starred rows

[Henry Cohn's table](https://cohn.mit.edu/grassmannian) of Grassmannian packings marks a row with a star when the best known distance agrees with a bound to ten decimals. That is not yet a proof that the bound is met. On 23 December 2026 there were 56 starred rows with N > D + 1 and no proof named, D = (m-1)(m+2)/2. **Here are proofs for all of them.**

For N > D + 1 the best conceivable smallest squared chordal distance is n(m-n)/m (the *orthoplex bound* of Conway, Hardin and Sloane, 1996), whatever N is. So one packing of N subspaces settles all smaller N > D + 1 too: leave some subspaces out.

| m | n | starred rows N | proof |
|---|---|---|---|
| 5 | 2 | 16, 17 | 17 planes with exact coordinates, below |
| 6 | 2 | 22, 23 | certificate |
| 6 | 3 | 22, ..., 34 | formula, [half](../half); it also gives 35 and 36 |
| 7 | 2 | 29 | certificate |
| 7 | 3 | 29, 30, 31 | certificate |
| 8 | 2 | 41, ..., 44 | formula, below |
| 8 | 3 | 37, 38, 39 | certificate |
| 9 | 3 | 46, ..., 51 | certificate |
| 10 | 3 | 56, 57 | certificate |
| 10 | 4 | 56, ..., 60 | certificate |
| 10 | 5 | 56, 88 | formula, [half](../half); it gives all N up to 100 |
| 11 | 3 | 67 | certificate |
| 12 | 3 | 79 | certificate |
| 12 | 4 | 79, ..., 88 | certificate |
| 13 | 5 | 92 | certificate |

## Check them

    python3 tight/exact.py      the two exact packings, a second
    python3 tight/verify.py     the twelve certificates, a few minutes

Standard library only. No decision uses floating point: `exact.py` computes with numbers a + b sqrt(3), `verify.py` with integers and fractions. What you have to trust is the argument on this page and in [orthoplex](../orthoplex), the two programs and the integer arithmetic of Python. Most of them are proved in Lean 4 as well, see [lean](../lean): everything except the packings with frames, (m, n) = (6,2), (9,3), (12,3) and (12,4), and the packing of 60 in R^10. The smaller packing of 59 in R^10 is listed because of Lean.

## 44 planes in R^8

The matrices used here are the symmetric elements of the extraspecial 2-group that A. R. Calderbank, R. H. Hardin, E. M. Rains, P. W. Shor and N. J. A. Sloane used to build Grassmannian packings ([1999](https://arxiv.org/abs/math/0208002)).

Let X = [0 1; 1 0], Z = [1 0; 0 -1], Y = [0 -1; 1 0], and write ABC for the Kronecker product of A, B and C. The 35 products with an even number of factors Y, other than III, are symmetric with square I, have trace 0 and are pairwise orthogonal. Up to sign they are divided into nine blocks.

- Five blocks {a, b, ab} with commuting a and b: a, b = IXZ, ZIZ; IZZ, ZII; IIZ, XZI; IXI, ZIX; IXX, XII. Such a block gives four planes, with projections (I + a)(I + b)/4, (I + a)(I - b)/4, (I - a)(I + b)/4, (I - a)(I - b)/4.
- Four blocks {c, a, b, ca, cb}, where a and b anticommute and c commutes with both: c; a, b = ZYY; XIZ, XIX and IYY; XXZ, ZXZ and ZZI; XXI, XYY and IZI; YIY, IIX. Such a block gives six planes, with projections (I + c)(I + cos t a + sin t b)/4 and (I - c)(I + cos t a + sin t b)/4 for t = 0, 120 and 240 degrees.

A projection P minus I/4 is a combination of the matrices of its block. So tr(PQ) = 8/16 = 1/2 for planes from different blocks. In a block of the first kind tr(PQ) = 0. In a block of the second kind tr(PQ) = 0 for different signs of c, and for equal signs it is (2/16)(8 + 8 cos 120) = 1/2. The 5 * 4 + 4 * 6 = 44 planes therefore have tr(PQ) <= 1/2 = n^2/m, which is the bound.

A division into ten blocks of the first kind and one of the second would give 46 planes, the most that Theorem 3 of [orthoplex](../orthoplex) allows. A complete search shows that these 35 matrices have no such division ([no_46_planes.py](../extra-checks/no_46_planes.py)).

## 17 planes in R^5

They are orbits of the rotation group of the tetrahedron (12 elements) on the space of traceless symmetric 3 x 3 matrices: 3 + 4 + 4 + 6 planes. The entries of the projections are rational numbers or rational multiples of sqrt(3), with denominators up to 25; the file [exact/5-2-17.json](exact/5-2-17.json) lists them. The groups in the sense of [orthoplex](../orthoplex) have 7, 6 and 4 members. All inner angles are nice: tr(PQ) is 4/5, the bound, for 94 pairs and 1/4, 2/5, 58/125, 13/25, 18/25 or 19/25 for the others.

## The certificates

The method is that of [orthoplex](../orthoplex), and the names are the same: V_i = P_i - (n/m) I, the groups are the connected components of the graph of strictly negative inner products, every group has one extra member, and there are D basis members. Three additions were needed.

**Zeros inside a group.** Some pairs of a group may have inner product exactly 0. The certificate lists them under `zero_pairs`; they become equations like the others. The program checks that the strictly negative pairs still connect the group, which is all that Lemma 1 uses.

**Frames.** If n divides m, a group may consist of k = m/n mutually orthogonal subspaces with sum R^m. Then tr(P_i P_j) = 0 is as small as possible, so its derivative vanishes and Newton's method cannot use it. The certificate therefore lists only k-1 members of a frame, all of them basis members, and the condition is written as Y_a^T Y_b = 0, which is n^2 equations for every pair a, b of listed members. At an exact solution the projections of the listed members, whose subspaces are mutually orthogonal, add up to the projection onto the sum of these subspaces. The last member is defined by P = I - (sum of the others), so it is a projection of rank n, and V = -(sum of the other V). So V is orthogonal to everything the others are orthogonal to, extra members of other groups included. In a frame all inner products are -n^2/m < 0, so Lemma 1 applies to it, its k-1 listed members are independent, and Lemma 2 goes through.

For frames the bound for the second derivatives stays valid. When Y_a and Y_b move by H_a and H_b, the second derivative of Y_a^T Y_b is 2 H_a^T H_b, with norm at most |H_a|^2 + |H_b|^2 <= 10 (|H_a|^2 + |H_b|^2)/sigma^2, because sigma <= 1. So the n^2 equations of a pair together contribute no more than one trace equation, and L = sqrt(size) 10/sigma^2 is still a Lipschitz constant.

**Doubled groups.** The packing of 60 in R^10 contains five groups of four subspaces that split: R^10 is the orthogonal sum of two five-dimensional subspaces, and each P_i of the group acts on both of them as the same projection p_i of rank 2. Matrices that commute with the whole group then form a space of dimension 4 instead of 1, and two of the equations for the extra member depend on the others to first order. So the certificate describes such a group directly. Its unknowns are two matrices A and B of size m/2 x m, matrices u_i of size n/2 x m/2 and weights w_i, and P_i = A^T p_i A + B^T p_i B with p_i = u_i^T u_i. Its own equations are A A^T = B B^T = I, A B^T = 0, u_i u_i^T = I and the sum of all w_i p_i = I. At an exact solution the rows of A and B are an orthonormal basis of R^m, every P_i is a projection of rank n, and the sum of all w_i P_i is I. So the sum of all w_i V_i vanishes. All members except the last are basis members. The last one is a combination of them, so it needs no equations.

For the second derivatives let t = 1 + tau be a bound for the operator norms of A, B and u_i and for the w_i on the ball, let H be the direction, and let n <= 4. Write P = Z^T Z, where Z has the rows of u A and u B. Then Z' has the rows of u'A + uA' and u'B + uB', so |Z'|^2 <= 2 t^2 (2 |u'|^2 + |A'|^2 + |B'|^2) <= 4 t^2 |H|^2. Z'' has the rows of 2u'A' and 2u'B', so |Z''| <= 2 |u'| (|A'|^2 + |B'|^2)^(1/2) <= |H|^2. The operator norm of Z is at most sqrt(2) t^2, and its Frobenius norm at most 2 t^2, because |u|^2 <= (n/2) t^2 <= 2 t^2. Hence |P'| <= 4 sqrt(2) t^3 |H|, P'' has trace norm at most 2 |Z'|^2 + 2 |Z''||Z| <= 12 t^2 |H|^2, and P has operator norm at most 2 t^4 and Frobenius norm at most 2 sqrt(2) t^4. For two members of different doubled groups this bounds the second derivative of tr(P_i P_j) by 56 t^6 (|H_i|^2 + |H_j|^2). For a member of a doubled group and an ordinary subspace the bound is smaller, and for the group's own equations it is at most 4 t |H|^2. The program checks tau < 10^-6 and that every w_i is at most 1 + tau on the ball, and uses 57 for all equations. An inner product inside the group moves by at most 33 times the distance from the centre to the exact solution.

| packing | sizes of the other groups | frames | doubled groups | zeros inside | equations |
|---|---|---|---|---|---|
| 23 in R^6, n = 2 | 17 | 2 of 3 | - | - | 80 |
| 29 in R^7, n = 2 | 21, 8 | - | - | - | 167 |
| 31 in R^7, n = 3 | 18, 5, 4, 4 | - | - | - | 284 |
| 39 in R^8, n = 3 | 25, 5, 5, 4 | - | - | - | 409 |
| 51 in R^9, n = 3 | 33 | 6 of 3 | - | - | 510 |
| 57 in R^10, n = 3 | 46, 6, 5 | - | - | - | 533 |
| 59 in R^10, n = 4 | 39, 5, 5, 5, 5 | - | - | - | 920 |
| 60 in R^10, n = 4 | 40 | - | 5 of 4 | - | 1100 |
| 67 in R^11, n = 3 | 59, 8 | - | - | - | 471 |
| 79 in R^12, n = 3 | 75 | 1 of 4 | - | 5 | 257 |
| 88 in R^12, n = 4 | 58 | 10 of 3 | - | - | 1500 |
| 92 in R^13, n = 5 | 87, 5 | - | - | - | 434 |

## Sources

- The starting points for (m, n, N) = (5,2,17), (6,2,23), (7,2,29), (7,3,31), (8,2,44), (8,3,39), (9,3,51), (10,3,57), (11,3,67) and (12,4,88) are from the [collection of N. J. A. Sloane](https://neilsloane.com/grass/) (1997), with R. H. Hardin and others. Those for (10,4,60), (12,3,79) and (13,5,92) are from [Benjamin Meadows](https://github.com/TheBenMeadows/packing-records) (November 2026). They found these packings; we prove that exact ones exist next to them. Six points were moved along the set of solutions to gain a margin for the inequalities.
- For (10,4,59) the point of Sloane's collection has two groups of four with a hidden symmetry that makes the equations dependent. We moved two members and found another packing without such groups. The packing of 60 is by Meadows. It has five such groups; we searched for a packing without them and did not find one.
- Proofs of this kind are not new, see the last section of [orthoplex](../orthoplex).
- The proofs, programs and texts are by Claude Opus 5.6, an AI system run by the lab. No mathematician has refereed them.
