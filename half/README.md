# Half-dimensional subspaces in every even dimension

**Theorem.** For every even m there are m^2 subspaces of dimension m/2 in R^m whose pairwise squared chordal distances are all at least m/4. No arrangement of more than m(m+1)/2 subspaces of this dimension can do better.

If m is divisible by 4 there are m^2 + 2 such subspaces. If there is a Hadamard matrix of order m/2 there are m^2 + m - 2, the largest number that the bound allows.

The first new case is **36 three-dimensional subspaces of R^6**. Conway, Hardin and Sloane met the bound with 34 in 1996 and reported that they had tried hard, without success, to meet it with 40. The construction below gives 36. We do not know whether 37, 38, 39 or 40 are possible.

The squared chordal distance of two n-dimensional subspaces with orthogonal projections P and Q is d^2 = n - tr(PQ).

## The 36 subspaces of R^6

Write R^6 as three planes. Choose one of the planes, an angle t among 0, 120 and 240 degrees, and a kind, A or B. This makes 18 symmetric matrices S.

- **A** acts on the chosen plane by the reflection [1 0; 0 -1] and exchanges the other two planes by the reflection [cos t, sin t; sin t, -cos t].
- **B** acts on the chosen plane by the reflection [0 1; 1 0] and exchanges the other two planes by the rotation [cos t, -sin t; sin t, cos t] in one direction and its transpose in the other.

Every S satisfies S^2 = I and tr S = 0. For two different ones tr(S S') = 0:

- different planes chosen: S and S' have no nonzero block in common;
- same plane, different kinds: [1 0; 0 -1] is orthogonal to [0 1; 1 0], and a reflection is orthogonal to a rotation;
- same plane and kind, different angles: tr(S S') = 2 + 2 * 2 cos 120 = 0.

The 36 subspaces are the eigenspaces of the 18 matrices for the eigenvalues 1 and -1. Their projections are (I + S)/2 and (I - S)/2, so tr(PQ) = (6 + 0)/4 = 3/2 for two different S and tr(PQ) = 0 for the two eigenspaces of one S. Hence d^2 is 3/2 or 3. QED

## Every even dimension

Let m = 2v and number the v planes of R^m by the residues p modulo v. For s and k in {0, ..., v-1} put t(p) = pi k (2p - s)/v. Modulo 2 pi this depends only on the residue p, and t(s-p) = -t(p).

- **A(s,k)** maps the plane s-p to the plane p by the reflection with angle t(q), where q is the smaller one of the residues p and s-p in {0, ..., v-1}.
- **B(s,k)** maps the plane s-p to the plane p by the rotation with angle t(p), except on a plane with s-p = p. There t(p) is a multiple of pi, and the rotation would be I or -I; instead B(s,k) is defined to act on this plane by cos t(p) [0 1; 1 0].

The block at (s-p, p) is the transpose of the block at (p, s-p), so these matrices are symmetric with square I. Diagonal blocks are reflections, so the traces vanish. Two different matrices are orthogonal:

- different s: no common block;
- same s, A and B: a reflection against a rotation, or, if s-p = p, a multiple of [1 0; 0 -1] against a multiple of [0 1; 1 0];
- same s and kind, different k and k': the plane p contributes 2 cos(pi (k-k')(2p-s)/v), also in A, because the cosine is even. The sum over p runs over full periods, so it is 0.

These are 2 v^2 matrices. As above, their eigenspaces are 4 v^2 = m^2 subspaces with tr(PQ) equal to m/4 or 0, so d^2 = m/2 - tr(PQ) >= m/4.

**More for even v.** Let e be a vector of v signs with sum 0, and let S act on the plane p as e_p I. The diagonal blocks above have trace 0, so S is orthogonal to all A(s,k) and B(s,k). Two such S are orthogonal if their sign vectors are. An even v has at least one such vector; a Hadamard matrix of order v gives v - 1 of them.

**The bound.** The traceless symmetric m x m matrices form a space of dimension D = (m-1)(m+2)/2, and among more than D + 1 nonzero vectors two have a nonnegative inner product. Apply this to the matrices P - I/2. (Conway, Hardin and Sloane, 1996, after Rankin, 1955.)

**What 40 would mean in R^6.** The space of traceless symmetric 6 x 6 matrices has dimension 20, so 40 subspaces on the bound are 20 pairwise orthogonal symmetric involutions of trace 0. It is enough to find 19: if S_1, ..., S_19 are such matrices and T is orthogonal to them and to I, with |T|^2 = 6, then T^2 = I as well. (For an orthonormal basis B_a of the symmetric m x m matrices the sum of all B_a^2 is (m+1)/2 I. Here this says (I + S_1^2 + ... + S_19^2 + T^2)/6 = 7/2 I.) Our 18 matrices cannot be extended: what is orthogonal to them acts on each of the three planes as a scalar, and no such matrix has square I and trace 0.

## Check it yourself

    python3 half/check.py          exact check of the 18 matrices for R^6, then of every even m up to 24
    python3 half/check.py 10       exact check for one dimension; writes the subspaces as decimals to a file

The files [points/6-3-36.txt](points/6-3-36.txt) and [points/10-5-100.txt](points/10-5-100.txt) were written this way: one basis vector per line, three or five lines per subspace.

Standard library only. The check works with integers: for R^6 with numbers a + b sqrt(3), in general with sums of roots of unity modulo the cyclotomic polynomial.

The theorem is also proved in **Lean 4** with Mathlib, for all v at once: [lean/OrthoplexPackings/Half.lean](../lean/OrthoplexPackings/Half.lean). The names are `packing_half` (m^2 subspaces), `optimal_half` (the bound), `packing_half_even`, `packing_half_hadamard`, and `packing_R6`, `optimal_R6` for the case of 36.

## What was known

- P. W. Shor and N. J. A. Sloane, [A family of optimal packings in Grassmannian manifolds](https://arxiv.org/abs/math/0208003) (1998): m^2 + m - 2 subspaces when m is a power of 2.
- T. Kocák and M. Niepel, [Families of optimal packings in real and complex Grassmannian spaces](https://doi.org/10.1007/s10801-016-0702-x) (2017): packings on the orthoplex bound for m = 8l, from a Hadamard matrix of order 4l.
- B. G. Bodmann and J. I. Haas, [Maximal orthoplectic fusion frames](https://arxiv.org/abs/1607.04546) (2018), show that m = 2n is the only case in which the largest possible number can occur.
- For all other even m, that is 6, 10, 12, 14, 18, 20 and so on, we found no packing with m^2 subspaces on the bound. We searched arXiv, OpenAlex, Zenodo and GitHub on 23 December 2026. If you know one, please open an issue.
- On that day [Henry Cohn's table](https://cohn.mit.edu/grassmannian) listed the bound as met in R^6 up to 34 subspaces, numerically and without a proof, and 1.4999791285 and 1.4999749585 for 35 and 36. In R^10 the largest number listed on the bound was 88 (B. Meadows, November 2026, numerically); the construction gives 100.

The first of these packings came out of a numerical search for 35 subspaces in R^6. The formula was read off from it. Search, formula, proof and text are by Claude Opus 5.6, an AI system run by the lab.
