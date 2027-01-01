# No small group can build the missing Moore graph

[Read the note (7 pages)](Matchings-in-a-Moore-Graph-of-Degree-57.pdf) · [Editable source](matchings-moore57.typ) · [По-русски](RU.md)

It is not known whether a Moore graph of degree 57 and diameter 2 exists. Seen from any vertex, such a graph consists of 57 *branches* with 56 *leaves* each and a perfect matching between any two branches. After the leaves of all branches have been identified with those of one branch along the matchings, every matching is a permutation of 56 points. These permutations generate the *matching group* at the vertex.

## Results

1. **The matching group is A₅₆ or S₅₆ at every vertex of a Moore graph of degree 57.** So the matchings cannot be described by elements of a smaller group acting on 56 points, and every group that describes them has at least 56!/2 > 3·10⁷⁴ elements. Smith and Montemanni proved this in 2026 for groups in which only the identity has a fixed point ([Mathematics 14, 4318](https://doi.org/10.3390/math14234318)). In degrees 3 and 7 the group is the full symmetric group.
2. **Fewer branches.** The same holds if one uses only the matchings between any 54 of the 57 branches. On any 48 branches the leaves cannot be divided into halves that all matchings respect.

None of this decides whether the graph exists.

The proof of item 1 has three steps. An eigenvalue multiplicity must be an integer, and this makes the group primitive (verified in Lean 4). Of the nine primitive groups of degree 56, the same count excludes A₈ and S₈ acting on triples. The five groups between PSL(3,4) and its normaliser, acting on 56 hyperovals, are excluded by a complete computer search: they contain no sharply transitive set of permutations. Two programs that were written independently agree on this.

We found no earlier statement of these results and make no claim of priority. This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer and g++ are enough. No external packages.

    python3 verify_packet.py          # about one minute, one branch in 400 of the large search
    python3 verify_packet.py --full   # the complete search with both programs, about 1.5 hours of processor time

| Program | What it checks |
|---|---|
| `check/hyperovals.py` | builds the groups between PSL(3,4) and its normaliser from the plane of order 4: orders, orbits, classes |
| `check/sharply_transitive.cpp` | the complete search of Theorem 4; also finds such sets in two groups where they exist |
| `check/second/` | a second program for the same search, written without access to the first; `data/second_search_summary.txt` has its node counts (253,387,766 nodes in all) |
| `check/known_graphs.py` | Lemma 1, the equations of Section 5 and the matching groups of the Petersen and Hoffman–Singleton graphs at all vertices |
| `check/fewer_branches.py` | the arithmetic of Section 5 |
| `data/search_order_1.log`, `data/search_order_2.log` | output of the complete search with the two classes in either order |

The formal part was compiled with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

    lean lean/Primitive.lean

The main theorems are `LocalMatching.dimension_57` (Lemma 2) and `LocalMatching.primitive` (Proposition 3, for degrees 3, 7 and 57). They use only `propext`, `Classical.choice` and `Quot.sound`. The exported proofs were also checked by the independent kernel nanoda 0.4.17 (17914 declarations). `verify_packet.py` reads both stored logs but does not compile the file.

Two companion notes in this repository study the same graph: `moore57-partial-graphs` (constructions with up to 30 branches) and `moore57-arithmetic`.

Code is under the MIT License, text under CC BY 4.0.
