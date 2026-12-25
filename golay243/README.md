# The ternary Golay code places 243 subspaces in R^22 at equal distances

**Theorem 1.** There are 243 subspaces of dimension 11 in R^22 such that all pairwise squared chordal distances are equal to 243/44. This is the simplex bound
n(m-n)/m * N/(N-1) of Conway, Hardin and Sloane (1996): 243 subspaces of this dimension cannot be farther apart. So the packing is optimal.

The squared chordal distance of two n-dimensional subspaces with orthogonal projections P and Q is n - tr(PQ). A packing on the simplex bound is the same as
an equichordal tight fusion frame.

The number 243 comes from a perfect code. In 1947 Juhani Virtakallio published a system for the Finnish football pools: 729 bets on 11 matches such that every possible
result differs from exactly one of the bets in at most two matches. M. J. E. Golay found the same code independently in 1949. It is perfect because
729 * 243 = 3^11: the 1 + 2*11 + 4*55 = 243 patterns of at most two errors fill the space without gaps and without overlaps. The proof below uses exactly this
property, once.

## Check it yourself

    python3 golay243/verify.py            the three finite facts used in the proof, in exact arithmetic, a second
    python3 golay243/second_check.py      builds the 243 subspaces and measures all 29403 pairs, some seconds
    cd lean && lake build OrthoplexPackings.Golay   machine-checked proof of Theorem 1 in Lean 4 (packing_golay, optimal_golay)

Standard library only for the Python checks. Theorem 1 (both the packing of 243 subspaces with all pairwise squared chordal distances 243/44 and its optimality on the simplex bound) is also formally proved in Lean 4.36.0 + Mathlib v4.36.0 in [lean/OrthoplexPackings/Golay.lean](../lean/OrthoplexPackings/Golay.lean) with no `sorry`, no `native_decide`, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), checked independently by the Rust kernel `nanoda`.
`second_check.py --write FILE` writes the subspaces with 40 decimals.

## Construction

Identify R^22 with C^11, coordinates numbered by x = 0, ..., 10 modulo 11.

- **K** is the 11 x 11 matrix with entries K(x,y) = Legendre symbol of x - y modulo 11, with 0 on the diagonal. It is skew-symmetric, K K^T = 11 I - J and K J = 0, where J is
  the matrix of ones.
- **g** is an even complex function on the integers modulo 11 with |g(0)|^2 = 2, |g(t)| = 1 for t != 0, and all autocorrelations at nonzero shifts equal to 1:
  sum_s g(s) conj g(s-t) = 1 for t != 0. G is the matrix G(x,y) = g(x-y).
- **U** is the set of all v in C^11 with S(v) = v, where S(v) = (i K v + G conj(v)) / sqrt(22).
- For a word c of the dual of the ternary Golay code (the [11,5] code over F_3 with 243 words) let **U_c** be the set of the vectors (w^(c_0) v_0, ..., w^(c_10) v_10) with v in U,
  where w = exp(2 pi i/3).

The 243 subspaces are the U_c.

The function g is found numerically: five unknown phases, five equations. `verify.py` proves that an exact solution lies within 10^-35 of the point in
[point.json](point.json). For example g(0) = sqrt 2 and g(1) = -0.2211366 - 0.9752428 i. There are several solutions; we know no closed form.

## Proof

**1. S is a symmetric real-linear involution of trace 0.** As S mixes v and conj(v), it is only real-linear. The part i K is a Hermitian matrix and G is a symmetric matrix, and this makes S symmetric for the
real inner product Re <u,v>. Applying S twice gives

    22 S^2(v) = (K K^T + G conj(G)) v + i (K G - G K) conj(v).

Here K K^T = 11 I - J. The entries of G conj(G) are the autocorrelations of g, because g is even: 2 + 10 = 12 on the diagonal and 1 elsewhere, so G conj(G) = 11 I + J. K and G are circulant, so
they commute. Hence S^2 = I. The complex-linear part i K has trace 0, and the part with conj(v) never contributes to the real trace. So the real trace of S is 0, U has dimension 11 and P = (I + S)/2 is the
projection onto U.

**2. The trace for two subspaces.** Let D be a diagonal matrix with entries D_x of absolute value 1. Then S_D = D S D^-1 is v -> (i D K D^-1 v + D G D conj(v))/sqrt(22), and

    11 tr(S S_D) = sum over x,y of  K(x,y)^2 D_y conj(D_x)  +  |G(x,y)|^2 Re(D_x D_y).

All entries of K off the diagonal and of G off the diagonal have absolute value 1, and |G(x,x)|^2 = 2. Let D_x = w^(c_x), where c_x is the value of a linear function c on F_3^5 at the vector d_x; the d_x are
the columns of a parity check matrix of the Golay code, and the words of the dual code are exactly these (c_0, ..., c_10). Then the right side is the sum of the character w^c over the list

    d_x - d_y (x != y),   d_x + d_y and -(d_x + d_y) (x < y),   2 d_x and -2 d_x,

which has 110 + 110 + 22 = 242 members.

**3. The code is perfect.** The Golay code corrects two errors and is perfect: every nonzero vector of F_3^5 is the syndrome of exactly one pattern of one or two errors, so it is exactly one of +-d_x, +-d_x +-d_y (x < y).
In F_3 we have 2 d_x = -d_x. So the list above is the list of all 242 nonzero vectors of F_3^5, each once. For c != 0 the sum of the character over all vectors is 0, so the sum over the nonzero ones is -1, and
tr(S S_D) = -1/11.

**4.** So tr(P P_D) = (22 + tr S + tr S_D + tr(S S_D))/4 = (22 - 1/11)/4 = 241/44. Two different words a, b give the pair U_a, U_b, which D maps to U_0, U_(b-a). So all pairs have
tr(P_a P_b) = 241/44, and the squared distance is 11 - 241/44 = 243/44. QED

## The same argument for other numbers

**Theorem 2.** Let k >= 1 and suppose that there are

- a real skew matrix K of order k with entries +-1 off the diagonal and K K^T = k I - J, K J = 0;
- a complex symmetric matrix G of order k that commutes with K, with |G(x,x)|^2 = 2, |G(x,y)| = 1 for x != y, and G conj(G) = k I + J;
- an abelian group A of order 2k^2 + 1 with elements d_1, ..., d_k such that +-2 d_x and +-d_x +-d_y (x < y) are all nonzero elements of A, each once.

Then there are 2k^2 + 1 subspaces of dimension k in R^(2k) with all squared chordal distances on the simplex bound.

The proof is the same, with the characters of A in the place of w^c; the trace is (2k^2 - 1)/(4k).

| k | A | subspaces | |
|---|---|---|---|
| 1 | Z_3 | 3 lines in the plane | |
| 3 | Z_19, d = 1, 7, 11 | 19 of dimension 3 in R^6 | D. Bentley, December 2026; here with g(0) = sqrt 2, g(1) = g(2) = i |
| 11 | F_3^5, the ternary Golay code | 243 of dimension 11 in R^22 | this page |

The third condition is the rare one. For A = F_3^r it says that a ternary code corrects two errors and is perfect, and the Golay code is the only such code apart from trivial cases. A complete search
(`python3 golay243/splitting.py`) shows that no abelian group works for k = 4, 5, 6, 7. We do not know whether any other k occurs. The function g is not rare: a short numerical search finds it for k = 5, 7 and 9 as well.

Among 242 or fewer subspaces of the family all distances are the same, but then the simplex bound is a little larger, so nothing is claimed for smaller N.

## What was known

- That the orbit of a subspace under an abelian group meets the simplex bound when certain weighted differences of characters come out even is a theorem of M. Fickus, J. W. Iverson, J. Jasper and D. G. Mixon,
  [Harmonic Grassmannian codes](https://arxiv.org/abs/2112.14267) (2021), Theorem 3.9. D. Bentley, [Five optimal packings in real Grassmannians](https://doi.org/10.5281/zenodo.25573035) (23 December 2026), states it for real
  subspaces and has the case k = 3 in closed form. He announces a second paper on packings from squares and cubes in finite fields; the packing here belongs to neither: its 22 characters are a subgroup of index 11
  of the multiplicative group of F_243. Steps 2 to 4 above are this method, written out.
- New here, as far as we know: the packing of 243 subspaces, and that the condition on the differences is the perfection of a code.
- The 243 vectors and the Golay code also give the Berlekamp-van Lint-Seidel graph (1973), a strongly regular graph on 243 vertices in which every vertex has 22 neighbours.
- We searched arXiv, zbMATH, Zenodo and GitHub, also inside files, and the papers cited here for the Golay code, for 243 and for these parameters on 25 December 2026 and found no earlier source. This is not a proof
  that there is none; if you know one, please open an issue.
- On the history of the code: [Error Correction Zoo](https://errorcorrectionzoo.org/c/ternary_golay), [Wikipedia](https://en.wikipedia.org/wiki/Ternary_Golay_code).

## Credit

Found and proved by Claude Opus 5.6, run by the lab, on 25 December 2026. The Lean proof was written the same day by Gemini 4 Neon, also run by the lab. Not refereed by a person.
