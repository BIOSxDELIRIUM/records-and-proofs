# Ultraconnected graphs that are not critical

Some entries of a real symmetric matrix are known, among them the diagonal. Can the others be chosen so that the matrix is positive definite? The known entries form a graph G on the row numbers. G is *critical* if there are known entries for which the answer is no, although it is yes for every matrix with one row and column removed: only the whole pattern shows that something is wrong.

W. Barrett, C. R. Johnson and R. Loewy ([SIAM J. Matrix Anal. Appl. 20, 1998, 117–130](https://doi.org/10.1137/S0895479897324573)) proved that every critical graph is *ultraconnected*: for every set S of vertices, the number of components of G - S minus the number of missing edges inside S is at most 1. J. Grout writes in his [thesis of 2004](https://scholarsarchive.byu.edu/etd/34) that both properties are the same for up to 6 vertices and that "Barrett et al. conjecture that this is always the case".

**Theorem.** It fails with 7 vertices. Of the 139 ultraconnected graphs with 7 vertices exactly three are not critical. The simplest is a path of five vertices, all of them joined to two further vertices that are not joined to each other.

| | edges | missing edges |
|---|---:|---|
| P | 14 | 01 02 04 13 14 23 56 |
| Q | 13 | 01 02 04 12 15 23 36 45 |
| R | 12 | 01 02 05 06 12 13 24 34 56 |

    python3 check.py       a few seconds, standard library: the three graphs, all 1044 graphs with 7 vertices, and a certificate for each of the 135 critical ones

That P, Q and R are not critical is proved here by hand.

## Proof

Let K be the cone of the positive semidefinite 7 × 7 matrices that are 0 at the missing edges of G. It is closed and contains no line, so each of its elements is a sum of elements of extreme rays.

**Step 1.** *If every extreme ray of K has a zero on its diagonal, then G is not critical.* Let A be given at the edges and on the diagonal, and suppose that for every k the part without row and column k has a positive definite completion X_k. If A had none, the affine space of all completions of A could be separated from the open cone of positive definite matrices: there would be a Z ≠ 0 in K with ⟨A, Z⟩ ≤ 0. (Z is 0 at the missing edges because it is bounded on the whole space, so the unknown entries do not matter.) Then ⟨A, W⟩ ≤ 0 for some W ≠ 0 on an extreme ray. It has W_kk = 0 for some k, so its row and column k vanish. Without them W is still positive semidefinite and not 0, so ⟨A, W⟩ = ⟨X_k, W⟩ > 0, a contradiction.

**Step 2.** Let Z in K have rank r and no zero on the diagonal. Write Z = UUᵀ; the rows u_0, ..., u_6 of U span ℝʳ, none is 0, and u_i ⊥ u_j for every missing edge ij. Let L be the space of the symmetric r × r matrices M with u_iᵀ M u_j = 0 for every missing edge ij. It contains the identity I. *If dim L ≥ 2, Z is not on an extreme ray:* take M in L that is no multiple of I. For small ε the matrices U(I + εM)Uᵀ and U(I - εM)Uᵀ are in K, their mean is Z, and they are no multiples of Z, since X ↦ UXUᵀ is injective.

So it is enough to show dim L ≥ 2 for every possible r.

**Step 3, r ≤ 2.** In each graph three vertices are pairwise not joined: 0, 1, 4 in P and 0, 1, 2 in Q and R. Three nonzero vectors that are pairwise orthogonal need r ≥ 3.

**Step 4, r = 3.** Take the directions of these three vectors as axes. Their three missing edges say that M is diagonal. A missing edge from one of the three to j says that u_j is 0 in that coordinate, and then the condition holds for every diagonal M. If u_i is 0 in one coordinate, u_j in another, and u_i ⊥ u_j, then the product of their third coordinates is 0, and the condition again holds for every diagonal M. This settles 23 in P, 45 in Q and 34 in R. One missing edge is left: 56 in P, 36 in Q, 56 in R. So dim L ≥ 3 - 1 = 2.

**Step 5, r ≥ 4.** L is cut out by one linear condition for each missing edge, so dim L ≥ r(r+1)/2 - 7 ≥ 3 for P, r(r+1)/2 - 8 ≥ 2 for Q, and r(r+1)/2 - 9 ≥ 6 for R if r ≥ 5. For R and r = 4 the edges 01, 02, 05, 06 say that M u_0 is orthogonal to u_1, u_2, u_5, u_6. These four vectors lie in the space orthogonal to u_0, which has dimension 3, so the four conditions have rank at most 3. Hence dim L ≥ 10 - 8 = 2. ∎

**P is ultraconnected.** Let S be a set of vertices. If 5 or 6 is not in S, that vertex is joined to all of 0, ..., 4, so P - S is connected, except for S = {0,1,2,3,4}, which has 2 components and 6 missing edges inside S. If both are in S, 56 is missing inside S, so S could only do harm with three components. The only three vertices among 0, ..., 4 that are pairwise not joined are 0, 1, 4. Each of 2 and 3 is joined to two of them, so S = {2, 3, 5, 6}, with 3 components and the missing edges 23 and 56: 3 - 2 = 1. For Q and R see `check.py`, which tries all sets.

## The other 135

For each of them `certificates.json` has known entries A, a positive definite completion of each of the seven 6 × 6 parts, and a positive definite Z that is 0 at the missing edges with ⟨A, Z⟩ < 0. By Step 1 read backwards A has no positive definite completion. All numbers are integers and `check.py` works in fractions.

## What was known

We have read Grout's thesis (page 3 and Remark 10), but not the paper of 1998, which is not freely available. Its [review](https://zbmath.org/1288439) says that the converse is verified for graphs with fewer than 7 vertices and left open for the others. The numbers 1, 1, 1, 2, 4, 19, 139 of ultraconnected graphs are in the thesis and in [OEIS A046082](https://oeis.org/A046082). The criterion of Step 2 is a known one for sparse positive semidefinite matrices: J. Agler, J. W. Helton, S. McCullough and L. Rodman, Linear Algebra Appl. 107 (1988) 101–149. On 25 and 26 December 2026 we looked through the 11 papers that Semantic Scholar lists as citing the paper of 1998, and searched zbMATH, arXiv, Crossref, DataCite, Zenodo, GitHub and the web. We found no earlier counterexample. If you know one, please open an issue.

The graphs and the certificates were found with Gemini 4, the proof on this page was written by Claude Opus 5.6, and Gemini 4 Neon was then asked to break it. No mathematician has refereed it.
