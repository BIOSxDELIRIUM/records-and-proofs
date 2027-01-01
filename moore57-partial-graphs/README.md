# Two conjectures on partial Moore graphs of degree 57 are false

[Read the note (7 pages)](Partial-Moore-Graphs-of-Degree-57.pdf) · [Editable source](partial-moore57.typ) · [По-русски](RU.md)

It is not known whether a Moore graph of degree 57 and diameter 2 exists. Fix a root of such a graph, take t of its 57 neighbours (*branches*) and the 56 further neighbours of each (*leaves*). D. H. Smith and R. Montemanni call a graph with the same degrees and girth 5 a *potential t-subgraph*. They constructed such graphs for t ≤ 20 and conjectured in 2026 that there are none for t ≥ 21 ([Axioms 15, 332](https://doi.org/10.3390/axioms15050332), Conjecture 2), which would imply that the Moore graph does not exist, and that the cyclic construction gives none (Conjecture 1).

Both conjectures are false. The existence of the Moore graph remains open.

## Results

1. **30 branches.** Take the plane over the field with 29 elements. Leaves are the non-zero vectors v and the non-zero linear functionals f, and v is joined to f when f(v) = 1. A branch is a line D through 0, with the vectors on D and the functionals that vanish on D. This is a potential 30-subgraph. The same works for every prime power q: q + 1 branches for degree 2q − 1. Thirty is the maximum for graphs in which the leaves split into two classes without inner edges.
2. **22 branches by the cyclic construction**, given by a table of shifts modulo 56.
3. **Another construction goes beyond the bound in item 1 for other degrees.** It gives 31 branches for degree 56, where the bound is 29. For degree 57 we know nothing beyond 30.
4. **23 branches with the eigenvalue condition.** Let H be the adjacency matrix of the leaves of some branches in a Moore graph of degree 57. For every non-zero function f that adds up to zero on every branch, fᵀHf/‖f‖² lies between −8 and 7. The examples in items 1 and 2 violate this, a third one with 23 branches satisfies it strictly.
5. **More edges.** The best graph of girth 5 on 3250 vertices reported by Smith and Montemanni has 51,234 edges (a Moore graph would have 92,625). A construction from the projective plane of order 49 gives 59,109 edges, contains the root, its 57 neighbours and all their neighbours, and every one of the 3192 leaves has degree 36. With edges added by computer there are 62,873. Without the root structure, a graph of Abajo, Araujo-Pardo, Balbuena and Bendala (2017) with 110 vertices deleted has 74,175 edges.

None of these examples for degree 57 is contained in a Moore graph.

The constructions in items 1, 2 and 3 are proved in Lean 4, and so are the negations of both conjectures. We found no earlier statement of the counterexamples and make no claim of priority. The incidence structures are classical. This is an AI-assisted research note from BIOS × Delirium. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer and g++ are enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs all programs. It takes about a minute or two.

| Program | What it checks |
|---|---|
| `check/thirty_branches.py` | item 1: builds the graph from the definition, checks degrees, branches and girth |
| `check/thirty_one_branches.py` | item 3 for q = 31 |
| `check/cyclic22.py` | item 2: the condition on the shifts and, separately, the whole graph |
| `check/eigenvalues23.cpp` | item 4: matchings, girth, both eigenvalue bounds in integer arithmetic, no 24th branch |
| `check/subplanes.py` | item 5: every step of the construction from the plane of order 49 |
| `check/augmented.py` | item 5: the graph with 62,873 edges contains a graph as in Theorem 6 |
| `check/girth.cpp` | item 5: girth by breadth-first search from every vertex, degrees, the radius-two tree |

The formal part was compiled with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

    lean lean/PotentialSubgraphs.lean

The main theorems are `exists_potential_of_field`, `exists_potential_57_30`, `exists_cyclic_57_22`, `exists_potential_thin`, `exists_potential_56_31`, `conjecture_1_is_false` and `conjecture_2_is_false`. They use only `propext`, `Classical.choice` and `Quot.sound`. The exported proofs were also checked by the independent kernel nanoda 0.4.17. `verify_packet.py` reads the stored log but does not compile the file.

## Data

`data/cyclic22.txt` is the 22 × 22 matrix of shifts: leaf a of branch i is joined to leaf a + x(i, j) modulo 56 of branch j. `data/partial23_matchings.txt` starts with the number of branches, and every other line is `g h p_0 … p_55`: leaf x of branch g is joined to leaf p_x of branch h. The two files `data/graph3250_*.txt` start with the numbers of vertices and edges, followed by one edge per line. In `data/graph3250_with_tree.txt` vertex 0 is the root, 1 to 57 are the branches, and the leaves of branch k are 58 + 56(k − 1) + i. They are points for i < 28 and lines for i ≥ 28.

A companion note, *Arithmetic does not obstruct the missing Moore graph* in the folder `moore57-arithmetic` of this repository, studies the graph on 23 branches further.

Code is under the MIT License, text under CC BY 4.0.
