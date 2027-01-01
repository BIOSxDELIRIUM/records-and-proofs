# Covers that cannot exist

**A bound for antipodal covers of complete graphs**

[Read the note (6 pages)](Covers-That-Cannot-Exist.pdf) · [Editable source](covers-bound.typ) · [По-русски](RU.md)

An (n, r, c)-cover consists of n groups of r vertices. There are no edges inside a group, between any two groups the edges form a perfect matching, and two vertices of different groups that are not adjacent have exactly c common neighbours. For n ≥ 2, r ≥ 2 and c ≥ 1 these graphs are the antipodal distance-regular graphs of diameter 3. Simple conditions exclude many parameters, and for the others one has to find a graph or a proof that there is none.

## Results

Let −m be the least eigenvalue, an integer with m ≥ 4, let c ≥ 2, and let a − 1 = n − 2 − (r − 1)c be the number of common neighbours of two adjacent vertices.

1. **A bound for all covers:** a² + (c − 1)² ≤ 2(c − 1)(n − 1).
2. **A stronger bound for c = 2:** n − 1 > d² + d + 1 − 4d^(3/2) with d = a − 1, if d ≥ 64. For smaller d there is a finite test.
3. **47 parameter sets with n ≤ 1300 are excluded**, among them (65, 17, 3), (91, 40, 2), (120, 54, 2), (175, 50, 3) and (325, 55, 5). All 47 pass the tests in the 2026 scan of [Plummer and Kovaľ](https://doi.org/10.5281/zenodo.25394238). One of them, (66, 28, 2), already follows from the case of equality in a theorem of Brouwer and Neumaier of 1988. The other 46 are out of reach of that theorem and of the theorem of Metsch on large cliques. The full list is in the note.
4. **Spreads.** If a strongly regular graph with the parameters of a generalized quadrangle of order (s, t), t ≥ 4, has a spread, then s² + (t − 2)² ≤ 2st(t − 2), whether the graph comes from a quadrangle or not.

The proof shows that a graph with too many triangles contains large cliques that cover every edge exactly once, and then counts these cliques in two ways. We found no earlier exclusion of these 46 parameter sets and make no claim of priority. This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs both programs, which takes a few seconds.

| Program | What it checks |
|---|---|
| `check/covers.py` | all 47 parameter sets in exact arithmetic, and that none of 26 sample parameter sets of known covers is excluded |
| `check/example.py` | the identities of the proof on a (17, 5, 3)-cover built from a generalized quadrangle |

Code is under the MIT License, text under CC BY 4.0.
