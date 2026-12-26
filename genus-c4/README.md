# The genus of K_{m,m,m} □ C_4 for m = 3, ..., 8

Take four copies of the complete tripartite graph K_{m,m,m}, place them on a circle and join each vertex to its two copies in the neighbouring layers. How many handles does a surface need so that this graph can be drawn on it without crossings?

C. P. Bonnington and T. Pisanski answered this in 2004 for all longer even cycles (*On the orientable genus of the cartesian product of a complete regular tripartite graph with an even cycle*, [Ars Combin. 70, 301–307](https://combinatorialpress.com/article/ars/Volume%20070/volume-70-paper-27.pdf)). For C_4 they proved that the genus lies between 2m² - 5m/2 + 1, rounded up, and 2m² - 2m + 1, and found it for m = 1, 2, 3: it is 1, 5 and 12. For m = 2 the lower bound is 4, so it is not always right.

**Theorem.** For m = 3, ..., 8 the lower bound is right.

| m | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|
| genus | 12 | **23** | **39** | **58** | **82** | **109** |
| 2m² - 2m + 1 | 13 | 25 | 41 | 61 | 85 | 113 |

    python3 verify.py      less than a second, standard library

## Proof

**Lower bound** (Bonnington and Pisanski). The graph has V = 12m vertices and E = 12m(m+1) edges. A surface of the least genus is cut into discs, the faces; let there be F, T of them triangles. The ends of an edge between layers have no common neighbour, so a triangle lies in one layer. At a vertex the two edges to other layers interrupt the circle of the 2m others, which leaves at most 2m - 1 corners for triangles. So 3T ≤ 12m(2m - 1). All other faces have at least four sides, so 4F ≤ 2E + T. Together F ≤ 8m² + 5m, and Euler's formula 2 - 2g = V - E + F gives g ≥ 2m² - 5m/2 + 1.

**Drawings.** A drawing on an oriented surface is given by the circular order of the neighbours at each vertex. `rotations.txt` has these orders, one line for each m; for m = 3 it is

    2c1aY0bX   0a2b1cYX   1b0c2aXY

One word stands for the vertex with this index in each of the three parts and in both even layers; in the odd layers it is read backwards. A digit is the neighbour with this index in the next part, a letter (a = 0) the one in the part after that, X the neighbour in the layer across 0-1 or 2-3, and Y the one across 1-2 or 3-0. `verify.py` glues the surfaces and counts the faces: all are triangles and quadrangles, and the genus is the lower bound rounded up. ∎

Whether it is so for all m ≥ 3 we do not know.

## What was known

The bounds and the values for m = 1, 2, 3 are Theorem 3 of the paper of 2004. On 25 and 26 December 2026 we searched zbMATH, arXiv, Crossref, GitHub and the web and found no values for m ≥ 4. If you know them, please open an issue.

The orders were found with Gemini 4. GPT-6.3-astra was asked to refute them, confirmed them with a program of its own and brought them into this short form. `verify.py` was written by Claude Opus 5.6. No mathematician has refereed it.
