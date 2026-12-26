# Partitions into maximal cliques can need one clique more

For a graph H let cc(H) be the least number of cliques that cover all edges, cp(H) the least number of cliques that contain each edge exactly once, and mcp(H) the same if only maximal cliques are allowed. Clearly cc ≤ cp ≤ mcp. S. D. Monson, K. N. Vander Meulen and R. Rees wrote in 1994 (*Clique coverings and maximal-clique partitions: an example*, J. Combin. Math. Combin. Comput. 16, 61–63; [review](https://zbmath.org/718662)) that the existence of a graph with cc(H) = cp(H) < mcp(H) remains open.

**There is one with 10 vertices:** cc = cp = 9 and mcp = 10.

    python3 check.py       from the definitions, less than a second, standard library

Take the Petersen graph, replace two of its edges, ab and cd, by ac and bd, and let H be the complement. This works for 30 of the 90 replacements that give a new graph without double edges; for the other 60 H has no partition into maximal cliques at all. Here is one that works. The pairs that are *not* joined are

    03 04 05 12 16 18 23 27 34 49 57 58 68 69 79

nine cliques that contain each of the 30 edges once, and ten maximal cliques that do so:

    017 06 14 367 38 478 0289 1359 2456
    019 026 078 137 145 248 259 356 389 467

`check.py` tries all ways to cover the edges with eight cliques, and to partition them into nine maximal ones. There is none.

## What was known

We know the paper of 1994 from its review only. N. J. Pullman, H. Shank and W. D. Wallis introduced mcp and gave graphs with cc = cp = mcp and with cc < cp < mcp ([Bull. Austral. Math. Soc. 25, 1982, 337–356](https://doi.org/10.1017/S0004972700005414)). On 25 and 26 December 2026 we searched zbMATH, Crossref, DataCite, Zenodo, GitHub and the web and found no earlier answer; arXiv answered in part and OpenAlex not at all. If you know one, please open an issue.

The graph was found with Gemini 4. The program was written from scratch by Claude Opus 5.6 and found it again. No mathematician has refereed it.
