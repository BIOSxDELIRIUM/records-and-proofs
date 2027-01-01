# Half-dimensional subspaces in every even dimension

**Theorem.** For every even m there are m^2 subspaces of dimension m/2 in R^m whose pairwise squared chordal distances are all at least m/4. No arrangement of more than m(m+1)/2 subspaces of this dimension can do better.

If m is divisible by 4 there are m^2 + 2 such subspaces. If there is a Hadamard matrix of order m/2 there are m^2 + m - 2, the largest number that the bound allows: Kocák and Niepel (2017) built packings on the bound for m = 8l from such a matrix, and David E. Speyer (2023, [MathOverflow](https://mathoverflow.net/a/450875)) gave this count, by another basis. As far as we know, the cases m = 4 mod 8 from m = 12 on are new. A Hadamard matrix of order m is already enough: [below](#a-hadamard-matrix-of-order-m-gives-the-largest-possible-number).

The first new case is **36 three-dimensional subspaces of R^6**. Conway, Hardin and Sloane found 34 that meet the bound, numerically, in 1996 and reported that they had tried hard, without success, to meet it with 40. The construction below gives 36. We do not know whether 37, 38, 39 or 40 are possible.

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

**More for even v.** Let e be a vector of v signs with sum 0, and let S act on the plane p as e_p I. The diagonal blocks above have trace 0, so S is orthogonal to all A(s,k) and B(s,k). Two such S are orthogonal if their sign vectors are. An even v has at least one such vector; a Hadamard matrix of order v gives v - 1 of them, and then there are m^2 + m - 2 subspaces. For this number under this hypothesis see Speyer's answer below.

**The bound.** The traceless symmetric m x m matrices form a space of dimension D = (m-1)(m+2)/2, and among more than D + 1 nonzero vectors two have a nonnegative inner product. Apply this to the matrices P - I/2. (Conway, Hardin and Sloane, 1996, after Rankin, 1955.)

**The largest number.** At most 2D = m^2 + m - 2 subspaces of dimension m/2 can have all pairwise d^2 >= m/4. *Proof.* The N matrices x_i = (2 P_i - I)/sqrt(m) are unit vectors in the space of dimension D, and <x_i, x_j> = 1 - 4 d^2/m lies between -1 and 0 for i != j. Let G be their Gram matrix. Its rank is at most D and its trace is N, so N^2/D <= tr G^2. An off-diagonal entry g satisfies g^2 <= -g, so tr G^2 <= N - (sum of the off-diagonal entries) = 2N - |sum x_i|^2 <= 2N. Hence N <= 2D. If N = 2D, then sum x_i = 0 and all off-diagonal entries are 0 or -1; every row of G adds up to 0, so it has exactly one entry -1. So the x_i are D pairwise orthogonal pairs x, -x. QED

**What 40 would mean in R^6.** The space of traceless symmetric 6 x 6 matrices has dimension 20, so 40 subspaces on the bound are 20 pairwise orthogonal symmetric involutions of trace 0. It is enough to find 19: if S_1, ..., S_19 are such matrices and T is orthogonal to them and to I, with |T|^2 = 6, then T^2 = I as well. (For an orthonormal basis B_a of the symmetric m x m matrices the sum of all B_a^2 is (m+1)/2 I. Here this says (I + S_1^2 + ... + S_19^2 + T^2)/6 = 7/2 I.) Our 18 matrices cannot be extended: what is orthogonal to them acts on each of the three planes as a scalar, and no such matrix has square I and trace 0.

## A Hadamard matrix of order m gives the largest possible number

**Theorem.** Let m be divisible by 4 and let there be a Hadamard matrix of order m. Then the symmetric m x m matrices have a basis, orthogonal for tr(XY), that consists of the identity and m(m+1)/2 - 1 symmetric orthogonal matrices of trace 0. Hence there are (m-1)(m+2) = m^2 + m - 2 subspaces of dimension m/2 in R^m whose pairwise squared chordal distances are all at least m/4. This is the largest number that the bound allows.

The subspaces are, as above, the eigenspaces of the traceless matrices S: their projections are (I + S)/2 and (I - S)/2.

Hadamard matrices are reported for every order divisible by 4 below 3452 (R. Egan, I. Kotsireas, S. London and P. Ó Catháin, [Recent progress in the construction of Hadamard matrices](https://arxiv.org/abs/2610.27175), version of 13 December 2026), so the theorem applies to all these m. The new cases are m = 12, 20, 28, 36, ... (4 modulo 8): 154 subspaces in R^12 (146 before on this page), 418 in R^20 (402), 810 in R^28 (786).

**Proof.** Let m = 4u and let R(t) be the rotation of the plane by the angle t. Split R^m into 2u coordinate planes, and split the pairs of planes into 2u-1 perfect matchings F_0, ..., F_(2u-2) (a 1-factorisation of the complete graph on the planes). The u pairs of F_0 cut R^m into u blocks of four coordinates. Below, j = 0, ..., u-1 numbers the pairs of a matching, k = 0, ..., u-1, b = 0 or 1, and t(j) = 2 pi j k/u + b pi/2.

1. **Diagonal matrices.** Change the signs of columns until the first row of the Hadamard matrix consists of ones. The m rows, as diagonal matrices, have square I and are pairwise orthogonal. The first one is I, so the other m-1 have trace 0.

2. **Between different blocks.** Take a matching F_r with r > 0, and d = 1 or -1. Let X have the 2 x 2 block R(t(j)) diag(1, d) at the place (p, q), where {p, q} is the j-th pair of F_r, and the transposed block at (q, p). Every plane lies in exactly one pair, so X is symmetric with X^2 = I, and its diagonal is 0. Let X' belong to the same r with k', b', d'. On each pair, tr(X X') is the trace of the block times the transposed block of X', taken twice, that is 2 (1 + d d') cos(t(j) - t'(j)). So tr(X X') = 0 if d and d' differ. If they agree it is 4 times the sum over j of cos(t(j) - t'(j)), which is 0 unless k = k' and b = b'. Matrices of different matchings have no common nonzero entry. This gives 4u (2u-2) matrices.

3. **Inside the blocks of four.** Four points 1, 2, 3, 4 have three perfect matchings M_0 = {12, 34}, M_1 = {13, 24}, M_2 = {14, 23}. Let P_r be the symmetric matrix with entries 1 on the two pairs of M_r, and Q_r the one with 1 on the first pair and -1 on the second. These six matrices have square I and are pairwise orthogonal, and P_r anticommutes with Q_(r+1), indices modulo 3: an entry of P_r Q_(r+1) + Q_(r+1) P_r at two opposite corners of the 4-cycle made by M_r and M_(r+1) is the sum of the two signs of Q_(r+1), and all other entries vanish. So (cos t P_r + sin t Q_(r+1))^2 = I. For r = 0, 1, 2 let Y have the block cos t(j) P_r + sin t(j) Q_(r+1) on the j-th block of four. Y is symmetric with Y^2 = I and diagonal 0. Two of them with the same r have tr(Y Y') = 4 times the same sum of cosines; with different r they are combinations of different ones of the six matrices. This gives 6u matrices.

4. The three families use different entries: the diagonal, the entries between different blocks, and the entries off the diagonal inside the blocks. Together there are (4u-1) + 4u (2u-2) + 6u = 8u^2 + 2u - 1 = m(m+1)/2 - 1 matrices of trace 0. QED

**Check.** `python3 half/check_hadamard.py` builds the matrices for m = 4, 8, ..., 28 and verifies them exactly, with entries in sums of roots of unity, in a few seconds; `python3 half/check_hadamard.py 44` does one other order. Standard library only. Formal proof in Lean 4, for every m: `packing_hadamard` in [lean](../lean). A paper with the converse results: [hadamard-packings](../hadamard-packings).

**What was known.**

- Shor and Sloane (1998) have m^2 + m - 2 subspaces on the bound for m a power of 2. Kocák and Niepel (2017) built packings on the bound for m = 8l from a Hadamard matrix of order 4l.
- Denis Serre asked on MathOverflow ([question 450523](https://mathoverflow.net/q/450523), 2023) whether the symmetric n x n matrices have a basis of this kind. T. Goodwillie [gave one](https://mathoverflow.net/a/450721) for n a power of 2, and David E. Speyer [gave one](https://mathoverflow.net/a/450875) whenever there is a Hadamard matrix of order n/2. Speyer's hypothesis implies ours, by doubling the matrix, but not conversely: there are Hadamard matrices of orders 12, 20, 28 and none of orders 6, 10, 14.
- Filling the pairs of a matching with roots of unity is how such bases are built for *complex* symmetric unitary matrices, for every even n ([MathOverflow 316985](https://mathoverflow.net/q/316985), 2018; M. Girard et al., [arXiv:2003.14405](https://arxiv.org/abs/2003.14405)).
- We found no earlier source for order m on MathOverflow, arXiv, OpenAlex, Zenodo and GitHub on 24 December 2026. This does not prove that there is none.

**Credit.** Found and proved by GPT-6.3-astra in Codex on 24 December 2026, working from a brief and the earlier family by Claude Opus 5.6. The argument was re-derived by Claude. Not refereed.

## Check it yourself

    python3 half/check.py          exact check of the 18 matrices for R^6, then of every even m up to 24
    python3 half/check.py 10       exact check for one dimension; writes the subspaces as decimals to a file

The files [points/6-3-36.txt](points/6-3-36.txt) and [points/10-5-100.txt](points/10-5-100.txt) were written this way: one basis vector per line, three or five lines per subspace.

Standard library only. The check works with integers: for R^6 with numbers a + b sqrt(3), in general with sums of roots of unity modulo the cyclotomic polynomial.

The theorem is also proved in **Lean 4** with Mathlib, for all v at once: [lean/OrthoplexPackings/Half.lean](../lean/OrthoplexPackings/Half.lean). The names are `packing_half` (m^2 subspaces), `optimal_half` (the bound), `packing_half_even`, `packing_half_hadamard`, and `packing_R6`, `optimal_R6` for the case of 36.

## What was known

- P. W. Shor and N. J. A. Sloane, [A family of optimal packings in Grassmannian manifolds](https://arxiv.org/abs/math/0208003) (1998): m^2 + m - 2 subspaces when m is a power of 2.
- T. Kocák and M. Niepel, [Families of optimal packings in real and complex Grassmannian spaces](https://doi.org/10.1007/s10801-016-0702-x) (2017): packings on the orthoplex bound for m = 8l, from a Hadamard matrix of order 4l.
- D. E. Speyer, [answer](https://mathoverflow.net/a/450875) to Denis Serre's MathOverflow question [450523](https://mathoverflow.net/q/450523) (16 July 2023): if there is a Hadamard matrix of order n/2, the symmetric n x n matrices have an orthogonal basis of symmetric orthogonal matrices. The basis contains I, so in the language of this page it gives m^2 + m - 2 subspaces on the bound, m = n. T. Goodwillie's [answer](https://mathoverflow.net/a/450721) to the same question does the powers of 2.
- B. G. Bodmann and J. I. Haas, [Maximal orthoplectic fusion frames](https://arxiv.org/abs/1607.04546) (2018), show that m = 2n is the only case in which the largest possible number can occur.
- For all other even m, that is 6, 10, 12, 14, 18, 20 and so on, we found no earlier packing with m^2 subspaces on the bound. We searched arXiv, OpenAlex, Zenodo and GitHub on 23 December 2026, and MathOverflow on 24 December. If you know one, please open an issue.
- On 23 December 2026 [Henry Cohn's table](https://cohn.mit.edu/grassmannian) listed the bound as met in R^6 up to 34 subspaces, numerically and without a proof, and 1.4999791285 and 1.4999749585 for 35 and 36. In R^10 the largest number listed on the bound was 88 (B. Meadows, November 2026, numerically); the construction gives 100.

The first of these packings came out of a numerical search for 35 subspaces in R^6. The formula was read off from it. Search, formula, proof and text are by Claude Opus 5.6, an AI system run by the lab.
