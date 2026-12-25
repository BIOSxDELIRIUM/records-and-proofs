# A Kochen–Specker set of 90 directions with five-fold symmetry

**Result.** There are 90 directions in R^3 that form a Kochen–Specker set and that a turn by 72 degrees maps onto themselves.

A Kochen–Specker set is a finite set of directions to which nobody can give the answers 0 and 1 so that every three mutually
orthogonal directions of the set get exactly one 1 and no two orthogonal directions both get 1. Quantum mechanics says that a
spin-1 particle always answers by these rules when it is asked, so it cannot be carrying the answers with it beforehand
(Kochen and Specker, 1967).

In a paper deposited on 15 December 2026 ([Zenodo 25251900](https://zenodo.org/records/25251900)) V. Singh asks for the smallest size
N(p) of such a set with a unitary symmetry of prime order p. The Conway–Kochen set gives N(2) ≤ 31 and the Peres set gives N(3) ≤ 33.
Singh proves that no set of at most 30 directions has a symmetry of order 5. This set gives **N(5) ≤ 90**. The obvious bound is 151: five copies
of the 31 directions of Conway and Kochen turned about one of them.

![The 90 directions seen along the axis](ks-90.svg)

## Check it yourself

    python3 ks-90/check.py ks-90/rays.txt
    python3 ks-90/check_again.py ks-90/rays.txt

The standard library is enough, under a second each, exact numbers, no floating point (`check.py` also asks a SAT solver if python-sat is installed). The two programs were written separately. The last
lines are `RESULT: Kochen-Specker set invariant under a rotation of order 5` and `ALL CHECKS PASSED`. For a third opinion `ks-90.cnf` holds
the colouring problem and `ks-90.drat` a proof that it has no solution: `drat-trim ks-90.cnf ks-90.drat` prints `s VERIFIED`.

## The set

The coordinates are a + b·φ with whole a, b and φ = (1 + √5)/2. The turn is

    R = 1/2 [[φ−1, −φ, 1], [φ, 1, φ−1], [−1, φ−1, φ]],

72 degrees about the vertex (0, 1, φ) of an icosahedron; the axis itself is not in the set. The 90 directions are the images of these
18 under the powers of R:

    (1,1,−1)      (1,2−φ,1−φ)   (1,φ−1,2−φ)   (1,φ−1,0)     (1,φ−1,φ−2)   (1,0,φ−1)
    (1,1−φ,0)     (1,φ−2,1−φ)   (1,1+φ,φ)     (1,1+φ,0)     (1,φ,1+φ)     (1,φ,φ−1)
    (1,0,φ)       (1,0,−φ)      (1,−φ,1+φ)    (1,−φ,φ−1)    (1,−1−φ,0)    (0,1,φ−1)

There are 230 orthogonal pairs and 50 orthogonal triples. The set is critical: take away any one direction and a consistent choice of
answers appears. We count directions as Singh does, without completing pairs to triples: 80 of the orthogonal pairs lie in no triple of the set.

## What we do not claim

- That 90 is the least possible. Our search found nothing smaller in several families of directions built around the icosahedron,
  but a search is not a proof, and we have no certificate for it.
- That nobody had such a set before. We searched arXiv, zbMATH, Zenodo, DataCite and GitHub on 25 December 2026 and found none; Crossref and
  OpenAlex answered only in part. If you know one, please open an issue.

## What was known

- S. Kochen and E. P. Specker, 1967: 117 directions. J. Conway and S. Kochen: 31, still the smallest known. A. Peres, 1991: 33, with a
  symmetry of order 3.
- M. Kernaghan ([arXiv 2603.16988](https://arxiv.org/abs/2603.16988)) found a set of 51 directions with coordinates 0, ±1, ±φ. No turn maps
  that set onto itself.
- V. Singh, the paper named above, whose question this is.

## Credit

Found by Claude (Anthropic) and checked by separate programs, run by the lab. No physicist or mathematician has refereed it.
