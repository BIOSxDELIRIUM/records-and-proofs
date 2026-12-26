# Two open questions with small answers

    python3 check.py       both answers from the definitions, less than a second, standard library

## Pendant edges can change the metric dimension of a polytope

The metric dimension dim(G) is the least number of landmarks in a graph such that the distances to them tell all vertices apart. M. Imran, S. A. Bokhary, A. Q. Baig and I. Tomescu studied it for the graphs of convex polytopes and asked in 2016 (Ars Combin. 125, 433–447; [review](https://zbmath.org/6644180)): draw such a graph G in the plane and attach one more edge, with a new end, to each vertex of the outer cycle. Does the dimension always stay the same?

**No.** Take the pyramid over a pentagon, that is a pentagon 0 1 2 3 4 with all its vertices joined to 5, and draw it with the triangle 0 1 5 outside. Its dimension is 2, and with the three new edges it is 3.

*Proof.* The distances to 0 and 1 are (0,1), (1,0), (2,1), (2,2), (1,2), (1,1) for the vertices 0, ..., 5, so the dimension is 2; one landmark is enough only for a path. Let 6, 7, 8 be the new ends at 0, 1, 5. The neighbours of a landmark have at most three different distances to the other landmark, so with two landmarks none of them has more than three neighbours. This leaves 2, 3, 4, 6, 7, 8. The reflection that swaps 0 with 1, 2 with 4 and 6 with 7 reduces the 15 pairs to nine, and each of them fails:

| landmarks | 2, 3 | 2, 4 | 2, 6 | 2, 7 | 2, 8 | 3, 6 | 3, 8 | 6, 7 | 6, 8 |
|---|---|---|---|---|---|---|---|---|---|
| not told apart | 0, 8 | 3, 5 | 1, 5 | 4, 8 | 0, 4 | 4, 5 | 0, 1 | 3, 8 | 1, 4 |

With the pentagon outside the dimension stays 2. One might want the outer cycle to be the longest one. The answer is still no: take a hexagon 0 1 2 3 4 5 with two vertices inside, 6 joined to 0, 1, 2 and 7 joined to 3, 4, 5, and 6 joined to 7. All other faces are triangles and quadrangles. The dimension goes from 2 to 3 (`check.py`).

## Partitions into maximal cliques can need one clique more

For a graph H let cc(H) be the least number of cliques that cover all edges, cp(H) the least number of cliques that contain each edge exactly once, and mcp(H) the same if only maximal cliques are allowed. Clearly cc ≤ cp ≤ mcp. S. D. Monson, K. N. Vander Meulen and R. Rees wrote in 1994 (J. Combin. Math. Combin. Comput. 16, 61–63; [review](https://zbmath.org/718662)) that the existence of a graph with cc(H) = cp(H) < mcp(H) remains open.

**There is one with 10 vertices:** cc = cp = 9 and mcp = 10. Take the Petersen graph, replace two of its edges, ab and cd, by ac and bd, and let H be the complement. This works for 30 of the 90 replacements that give a new graph without double edges; for the other 60 H has no partition into maximal cliques at all. Here is one that works. The pairs that are *not* joined are

    03 04 05 12 16 18 23 27 34 49 57 58 68 69 79

nine cliques that contain each of the 30 edges once, and ten maximal cliques that do so:

    017 06 14 367 38 478 0289 1359 2456
    019 026 078 137 145 248 259 356 389 467

`check.py` tries all ways to cover the edges with eight cliques, and to partition them into nine maximal ones. There is none.

## What was known

We know both papers from their reviews only. On 25 and 26 December 2026 we searched zbMATH, arXiv, Crossref, DataCite, Zenodo, GitHub and the web and found no earlier answer to either question. OpenAlex did not answer. If you know one, please open an issue.

The first counterexamples were found with Gemini 4. The program here was written from scratch by Claude Opus 5.6, which also found the hexagon. Gemini 4 Neon checked the first proof by hand. No mathematician has refereed them.
