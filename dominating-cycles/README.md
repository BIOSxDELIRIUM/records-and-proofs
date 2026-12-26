# Which cycles are graphs of perfect dominating sets?

A set D of vertices of a graph G is a *perfect dominating set* if every vertex outside D has exactly one neighbour in D. Take the smallest ones and join two of them if one arises from the other by exchanging one vertex. B. Chaluvaraju and V. Vidya studied the graphs that arise in this way (*Perfect dominating set graph of a graph G*, Adv. Appl. Discrete Math. 2, 2008, 49–57; [review](https://zbmath.org/5553874)). They got the cycles C_n for all n that are not divisible by 3, and asked about C_{3m}.

**Theorem.** (a) No graph gives the hexagon C_6. (b) For every q ≥ 4 there is a graph with 4q + 2 vertices that gives C_{4q+2}. So C_18, C_30, C_42, ... do occur.

So the answer to their question depends on m. We do not know it for C_9, C_12, C_15 and most others.

    python3 family.py                                                         (b) for q = 4, ..., 8 from the definition, a second
    c++ -std=c++17 -O3 no_hexagon.cpp -o no_hexagon && ./no_hexagon          (a), all cases, a second

## Proof of (b)

The vertices are the numbers modulo n = 4q + 2; join i and j if j - i is 1, 5, 9, ..., or 4q + 1 modulo n. This is symmetric, since n - (4t + 1) = 4(q - t) + 1.

*Four numbers in a row are a perfect dominating set.* The differences from them to a number outside are four consecutive numbers between 1 and 4q + 1, and exactly one of these is 1 modulo 4.

*There are no others with at most four elements.* Let D be one. At least 4q - 2 ≥ 14 numbers lie outside D, in at most four gaps, so some gap has at least four. Turn the circle so that -4, -3, -2, -1 are outside and 0 is in D; all elements of D are then between 0 and 4q - 3. The number -j is joined to d in D exactly if d + j is 1 modulo 4. So for j = 1, 2, 3, 4 there is exactly one d in D with this remainder: D has one element of each remainder modulo 4, and 0 is the one with remainder 0.

- If 1 were outside, it would be joined to 0 and to the element with remainder 2. So 1 is in D.
- If 2 were outside, it would be joined to 1 and to the element with remainder 3. So 2 is in D.
- If 3 were outside, then 4, which is outside too, would be joined to none of 0, 1, 2 and not to the element with remainder 3. So 3 is in D, and D = {0, 1, 2, 3}.

So the smallest perfect dominating sets are the n runs of four, and two of them differ by one exchange exactly if they start next to each other. ∎

## Proof of (a), by a finite search

Suppose that the smallest perfect dominating sets of G are D_1, ..., D_6 and form a hexagon. Let C be their intersection and W the rest of their union. Every vertex of W enters at one of the six exchanges, so W has at most 6 elements. Consider the family F of all S in W for which C ∪ S is a perfect dominating set. Its smallest members must be exactly the six sets D_i without C. The conditions for S are:

- For x in W: if x is not in S, the neighbours of x in C and in S are one in total. As x is missing from some D_i, it has at most one neighbour in C.
- For y outside C and W: if y has a neighbour in C, it has none in any D_i without C, so none in W, and there is no condition. If not, exactly one of its neighbours is in S.

So F depends only on the graph on W, on the 0 or 1 neighbours in C for each x in W, and on the sets of neighbours in W of the vertices y. The program goes through all graphs on W and all choices, for |W| up to 6, and through all families that arise by adding such y. In none of them do the smallest members form a hexagon. The same program finds the triangle, C_4 and C_5, as it should. ∎

## What was known

We know the paper of 2008 from its review and its abstract. On 26 December 2026 we searched zbMATH, arXiv, Crossref, DataCite, Zenodo, GitHub and the web and found no earlier answer. If you know one, please open an issue.

Both results were first proved in Lean with Gemini 4. GPT-6.3-astra was asked to refute them, and found the short proofs above; it also went through all graphs with at most 9 vertices and met no hexagon. The text and `family.py` are by Claude Opus 5.6. No mathematician has refereed it.
