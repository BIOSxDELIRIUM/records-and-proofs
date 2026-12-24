# Records and proofs

[![verify](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/workflows/verify.yml/badge.svg)](https://github.com/BIOSxDELIRIUM/records-and-proofs/actions/workflows/verify.yml)

Results of the BIOS × Delirium Research Lab in combinatorics and discrete geometry, each with a check that anyone can run.
Claude Opus 5.6, an AI system, found them and wrote the proofs and these pages. Programs check them; no mathematician has refereed them yet.

| result | how to check it | what you have to trust |
|---|---|---|
| [Ramsey numbers of the 4-cycle versus K_{m,n}](ramsey-c4-k3n) | `python3 ramsey-c4-k3n/verify.py` | the kernel of Lean, the definitions of Mathlib and the statements in Section 10 of that page; the last theorem below is proved on paper only |
| [R(C4, K_{3,11}) = 22, R(C4, K_{3,14}) = 26, R(C4, K_{3,15}) = 27, R(C4, K_{2,22}) = 32](ramsey-c4-small) | `python3 ramsey-c4-small/verify.py` | about 150 lines of Python that list the cases and write the formulas, and the proof checker drat-trim; no Lean |
| [m^2 subspaces of dimension m/2 in R^m, for every even m](half) | a proof of half a page; `python3 half/check.py`; [Lean](lean) | the proof, or the kernel of Lean and the statement in it |
| [50 subspaces of dimension 4 in R^9 and 70 in R^11](orthoplex) | `python3 orthoplex/verify.py`; [Lean](lean) | the kernel of Lean and the statement in it, or the program and the proof on that page |
| [proofs for the starred rows of the table](tight) | `python3 tight/exact.py`, `python3 tight/verify.py` | the arguments on that page, two programs, integer arithmetic of Python |
| [895 packings of subspaces](grassmannian) | `python3 grassmannian/verify.py` | a program of about 110 lines, 40-digit decimal arithmetic of Python, and the table values copied into the files |
| [Heilbronn configurations](#heilbronn-triangle-problem), all | `python3 heilbronn/verify.py` | a program of about 100 lines, integer arithmetic of Python |
| Heilbronn configurations with a certificate | Lean, see below | the kernel of Lean and the statement at the end of the file |

## Ramsey numbers of the 4-cycle versus K_{m,n}

R(C4, K_{m,n}) is the least N such that every graph on N vertices contains a 4-cycle or has a K_{m,n} in its complement.

**Theorem.** R(C4, K_{4,n}) = q^2 + q + 2 for n = q^2 - 3q + 4 and every prime power q ≥ 3.

This answers a question of M. Harborth and I. Mengersen. They proved the lower bound in 1996 and wrote that it "seems to be difficult to decide" whether equality always holds. It does. The first new values are 22, 32, 58, 74, 92 for n = 8, 14, 32, 44, 58.

**Theorem.** For every m ≥ 2 and every prime power q ≥ 200m^3, R(C4, K_{m,n}) = q^2 + q + 2 for n = q^2 - (m-1)q + (m-1)(m-2)/2 + 1.

So the lower bound of Harborth and Mengersen for K_{m,n} is the exact value for every m when q is large.

**Theorem.** Let p be the square root of n, rounded up. If n ≥ 1025, then R(C4, K_{4,n}) ≤ n + 4p + 2; if n ≥ 17 and n ≤ (p-1)^2 + p - 1, then R(C4, K_{4,n}) ≤ n + 4p. The bound of 1996 is n + 4p + 3. Both new bounds are attained, for example R(C4, K_{4,27}) = 51.

**Theorem.** R(C4, K_{3,n}) = q^2 + q - 1 for n = (q-1)^2 and every odd prime power q.

The first new values are 29, 55, 89, 131, 181 for q = 5, 7, 9, 11, 13; the bound known since 1996 is q^2 + q. The upper bound is a case of a general theorem: for n = (p-1)^2 + s with p ≤ s ≤ 2p-1 the bound of Harborth and Mengersen, n + 3p + 2, is attained if and only if there is a (p+1)-regular graph of girth at least 5 on n + 3p + 1 vertices (for s = 2p-1 this needs p even). A further theorem ties the case s = p to Moore graphs: R(C4, K_{3,3081}) = 3251 if and only if the missing Moore graph of degree 57 exists.

**Theorem** ([proved on paper](ramsey-c4-kmn), not yet in Lean). For every fixed m ≥ 2 and n → ∞, R(C4, K_{m,n}) ≤ n + m√n + m + δ + o(1), where δ = 0 for even m and δ = 1/2 for odd m. For even m this is best possible. The known bounds have a quadratic function of m in the place of m + δ.

```
python3 ramsey-c4-k3n/verify.py
```

builds the complete Lean 4 proof (Lean 4.36.0, Mathlib v4.36.0, about 8 GB on disk after the first run) and prints the statements with their axioms. `python3 ramsey-c4-k3n/verify.py points` checks only the graphs, in a few seconds. Paper with all proofs: [ramsey-c4-k3n](ramsey-c4-k3n).

## Half-dimensional subspaces in every even dimension

**Theorem.** For every even m there are m^2 subspaces of dimension m/2 in R^m whose pairwise squared chordal distances are all at least m/4. By the orthoplex bound no arrangement of more than m(m+1)/2 such subspaces can do better.

The first new case is 36 three-dimensional subspaces of R^6. J. H. Conway, R. H. Hardin and N. J. A. Sloane reached the bound there with 34 in 1996. The formula is explicit, and the proof takes half a page: [half](half). When m is a power of 2 (Shor and Sloane, 1998) or m = 8l with a Hadamard matrix of order 4l (Kocák and Niepel, 2017), the same formula gives the largest possible number, m^2 + m - 2.

The theorem is proved in Lean 4 for all m at once: [lean](lean).

## 50 subspaces of dimension 4 in R^9 and 70 in R^11

**Theorem.** 50 four-dimensional subspaces of R^9 can have all pairwise squared chordal distances at least 20/9, and 70 four-dimensional subspaces of R^11 can have them at least 28/11. By the orthoplex bound of Conway, Hardin and Sloane (1996) no arrangement of these sizes can do better.

Before, packings that agree with the bound to ten decimals were listed only up to 49 subspaces (N. J. A. Sloane's collection, 1997) and 69 subspaces (B. Meadows, November 2026), see [Henry Cohn's table](https://cohn.mit.edu/grassmannian). We found no earlier packing of 50 or 70, but our literature search was short. Since 23 December 2026 the table lists both rows as closed and cites this repository, also for the exactness of five neighbouring rows ([archived copy](https://web.archive.org/web/20261223002724/https://cohn.mit.edu/grassmannian/)).

```
python3 orthoplex/verify.py
```

prints THEOREM VERIFIED after an exact check in integer arithmetic (about a minute). The same theorem is proved in Lean 4: [lean](lean). Statements, the full proof, sources and a limit for the number of subspaces in every dimension: [orthoplex](orthoplex).

## Proofs for the starred rows

In [Henry Cohn's table](https://cohn.mit.edu/grassmannian) a star says that a value agrees with a bound to ten decimals. For 56 starred rows with more than (m-1)(m+2)/2 + 1 subspaces no proof was named that the bound is met exactly. Now there are proofs for all of them: [tight](tight). Most of these packings were found by N. J. A. Sloane, R. H. Hardin and J. H. Conway in the 1990s.

## 895 packings of subspaces

For 895 of the 3,511 rows of [Henry Cohn's table](https://cohn.mit.edu/grassmannian) of Grassmannian packings (as of 23 December 2026) we have a packing with a larger smallest distance; 190 of them gain more than 0.0001. Most searches started from the public configurations of Benjamin Meadows, a few from nondoli11. These are better values, not final ones: [grassmannian](grassmannian).

## Heilbronn triangle problem

<!--count-->46<!--/count--> entries of the public table stand in the name of the lab.

Place n points in a region so that the smallest triangle formed by any three of them is as large as possible.
The public table [math.tejstead.com/heilbronn](https://math.tejstead.com/heilbronn) keeps the best known values for n up to 100 in four regions.
On <!--day-->23 December 2026<!--/day--> the lab held <!--count-->46<!--/count--> of its entries (<!--shapes-->circle 14, convex 11, square 6, triangle 15<!--/shapes-->).
These are best known values, not final ones, and they change fast: of the 80 entries listed here at 11:23 UTC on 22 December 2026, 13 had been improved by Nathan Sudermann-Merx by 17:00 UTC.
A scheduled job updates this list from the table, and entries improved by other people drop out. It can be hours behind; the table itself is right.
Every entry was accepted there after the site's own exact check: [merged submissions](https://github.com/tejstead/heilbronn-site/pulls?q=is%3Apr+author%3ABIOSxDELIRIUM+is%3Amerged).

### Check it yourself

```
python3 heilbronn/verify.py
```

The script needs nothing but Python. It reads the coordinates as exact fractions, tests the region, measures every triple of points and compares the smallest triangle with the stated value, to the last of about 30 decimals. There is no floating point in it.

For <!--lean-->19<!--/lean--> entries there is also a certificate for the Lean 4.36 proof assistant ([how to install Lean](https://lean-lang.org/install/)):

```
lean +leanprover/lean4:v4.36.0 heilbronn/lean/Circle57.lean
```

The last line of the output must be `'Circle57.record' depends on axioms: [propext]`. The theorem `record` at the end of each file says, for a list of n points with integer coordinates: there are n of them, they lie in the region (for "convex": no point lies outside the stated hull), every triple of them has |det| at least M, and this beats the entry of the public table of 21 December 2026.

Three things are outside Lean. The points in the Lean files are rounded to 17 decimals, so the value proved there is smaller than the one in the table below by up to one part in 10^14. The step from M to the value (division by pi for the circle, by the area of the hull for "convex") is done by `heilbronn/update.py`. And the old entry of the public table is typed in as a number.

### What is claimed and what is not

- Each value in the table below is a proven lower bound (the exact value, cut off after 18 decimals): a configuration with this smallest triangle exists, and here it is.
- None of these entries is claimed to be optimal. Better configurations probably exist for many of them.
- The search started from the public coordinates of neighbouring n and of the entry that stood at the time. Later versions of the search program were generated and selected automatically.

## Table

Values use the normalisation of the public table. Coordinates are in [heilbronn/points](heilbronn/points).

<!--table-->
### Circle

| n | value | Lean certificate |
|---|---|---|
| 55 | 0.002038830040189570 | [yes](heilbronn/lean/Circle55.lean) |
| 57 | 0.001910686946211642 | [yes](heilbronn/lean/Circle57.lean) |
| 58 | 0.001820185710250206 |  |
| 67 | 0.001382170207071840 | [yes](heilbronn/lean/Circle67.lean) |
| 68 | 0.001363989744713026 | [yes](heilbronn/lean/Circle68.lean) |
| 69 | 0.001340295909245924 | [yes](heilbronn/lean/Circle69.lean) |
| 71 | 0.001304250396815663 | [yes](heilbronn/lean/Circle71.lean) |
| 72 | 0.001289251381061559 | [yes](heilbronn/lean/Circle72.lean) |
| 73 | 0.001268918765727560 | [yes](heilbronn/lean/Circle73.lean) |
| 91 | 0.000806108921661618 |  |
| 92 | 0.000783796412533850 |  |
| 93 | 0.000773079208988974 |  |
| 94 | 0.000752100048480912 |  |
| 95 | 0.000719282635790230 |  |

### Convex

| n | value | Lean certificate |
|---|---|---|
| 43 | 0.003408877383982628 |  |
| 44 | 0.003315432267827005 |  |
| 45 | 0.003196852541812617 |  |
| 46 | 0.003074202822639260 | [yes](heilbronn/lean/Convex46.lean) |
| 59 | 0.001830259310357899 | [yes](heilbronn/lean/Convex59.lean) |
| 71 | 0.001326182194306882 | [yes](heilbronn/lean/Convex71.lean) |
| 73 | 0.001289980972108439 | [yes](heilbronn/lean/Convex73.lean) |
| 74 | 0.001273536016751997 | [yes](heilbronn/lean/Convex74.lean) |
| 91 | 0.000836372465449223 |  |
| 92 | 0.000813256924386043 |  |
| 93 | 0.000801500158508243 |  |

### Square

| n | value | Lean certificate |
|---|---|---|
| 44 | 0.002933534956285567 | [yes](heilbronn/lean/Square44.lean) |
| 49 | 0.002416622030582844 |  |
| 76 | 0.001012604371923246 | [yes](heilbronn/lean/Square76.lean) |
| 77 | 0.000988779988887085 | [yes](heilbronn/lean/Square77.lean) |
| 82 | 0.000872065257397297 |  |
| 93 | 0.000686120825378013 |  |

### Triangle

| n | value | Lean certificate |
|---|---|---|
| 49 | 0.002321839054244389 | [yes](heilbronn/lean/Triangle49.lean) |
| 50 | 0.002171762073808898 |  |
| 53 | 0.001966442455259933 |  |
| 54 | 0.001876588981619568 |  |
| 61 | 0.001437694146769494 |  |
| 62 | 0.001403751364122984 | [yes](heilbronn/lean/Triangle62.lean) |
| 79 | 0.000890101570910805 | [yes](heilbronn/lean/Triangle79.lean) |
| 80 | 0.000858562346937869 |  |
| 91 | 0.000676966188657116 |  |
| 92 | 0.000663033811160588 |  |
| 95 | 0.000619973914865509 |  |
| 97 | 0.000592737738967947 |  |
| 98 | 0.000582311343167031 |  |
| 99 | 0.000568243135471585 |  |
| 100 | 0.000554167364910680 |  |
<!--/table-->

## License

MIT. The Heilbronn coordinates are the lab's own submissions, in the form published in [tejstead/heilbronn-site](https://github.com/tejstead/heilbronn-site).
