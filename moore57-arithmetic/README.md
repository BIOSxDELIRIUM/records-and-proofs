# Arithmetic does not obstruct the missing Moore graph

[Read the note (9 pages)](Arithmetic-and-the-Missing-Moore-Graph.pdf) · [Editable source](arithmetic-moore57.typ) · [По-русски](RU.md)

It is not known whether a Moore graph of degree 57 and diameter 2 exists. This packet proves neither existence nor non-existence. It replaces the standard lattice by an arbitrary unimodular one and shows that all identities for the adjacency matrix can then be satisfied, even in the presence of a large partial graph. An explicit partial graph is realised in this way although it is impossible. So determinants, discriminant groups and Hasse invariants of the lattice do not detect the obstruction.

This is an AI-assisted research draft from BIOS × Delirium. Reports by language models of two other families led to corrections. It has not been reviewed by an outside mathematician. We found no earlier statement of the main results and make no claim of priority.

## Results

The adjacency matrix of the graph would be a 3250 × 3250 matrix A with A² + A = 56I + J. Call a positive definite unimodular lattice of rank 3250 with an operator A and a characteristic vector j that satisfy the same identities a *Moore lattice*.

1. **Criterion.** The graph exists exactly when some Moore lattice is isometric to ℤ³²⁵⁰. Equivalently, in some Moore lattice j is a shortest characteristic vector (this uses a theorem of Elkies).
2. **A Moore lattice exists**, with the same eigenvalue multiplicities as the graph. Together with j it is isometric to ℤ³²⁵⁰ with the all-one vector over every ring of p-adic integers. Existence is checked in Lean 4.
3. **Extension theorem.** Every simple graph on m ≤ 1517 vertices that satisfies the two semidefinite inequalities valid in a Moore graph can be realised on an orthogonal summand ℤᵐ of a Moore lattice. Under mild conditions the other summand can be chosen locally isometric to ℤ³²⁵⁰⁻ᵐ with the all-one vector.
4. **Example.** The packet contains a graph P on 1346 vertices: a root, its 57 neighbours and all 1288 leaves of 23 branches. Item 3 applies to it in full. No Moore graph of degree 57 contains it, because no leaf of a 24th branch can be added. The graph is also a counterexample to a conjecture of Smith and Montemanni (Axioms 15 (2026) 332, Conjecture 2), see the note *Two conjectures on partial Moore graphs of degree 57 are false* in the folder `moore57-partial-graphs` of this repository.
5. **A fractional test for partial graphs.** Take some branches of a Moore graph. The pairs of leaves of different branches that are neither adjacent nor joined through the given leaves split into sets of neighbours of the missing leaves. The linear relaxation of this condition is a strong test. For degree 7 there are 203 systems on four branches without short cycles (up to relabelling of the leaves, with the order of the branches fixed), 8 satisfy the eigenvalue condition, and exactly one passes the test: the one in the Hoffman–Singleton graph. For degree 57 the first 17 branches of P fail it, with an explicit integral certificate.
6. **From 27 branches on** the leaves must support at least 22 independent eigenvectors with eigenvalue 7. Up to 26 branches the same formulas give no lower bound. This is a special case of a known relation between complementary principal submatrices.
7. **Two parity facts.** The rank of A − I + J over F₃ would be even. The signs of the 5,187,000 matchings between neighbourhoods obey linear equations over F₂. For degree 57 these particular equations are consistent.

## Reproduction

Python 3.9 or newer and g++ are enough. No external packages.

    python3 verify_packet.py

This checks the file hashes, runs every program in `check/` and compares the verdicts. It takes a few minutes. Single steps:

| Program | What it checks |
|---|---|
| `check/lattice18.py` | the rank 18 block and the copies of E8 in the proof of item 2 |
| `check/extension_examples.py` | the gluing construction of item 3, carried out for five small graphs, including the local condition |
| `check/partial_graph.py` | P: perfect matchings, no short cycles, eigenvalue inequalities (uses the symmetry group) |
| `check/second.cpp` | the same and the impossibility of a 24th branch, without the group |
| `check/whole_graph_conditions.py` | the remaining 81-dimensional part of P; with `--all` for every number of branches |
| `check/complement.py` | the homomorphism that makes the second summand locally standard |
| `check/maximal.py` | no 24th branch, first program |
| `check/fractional7.py` | item 5 for degree 7, all 203 systems, 202 certificates |
| `check/fractional7_second.py` | the list, the certificates and the partition again, from an independent enumeration of all 101,040 normalised systems |
| `check/fractional57.cpp` | item 5 for the first 17 branches of P |
| `check/duality_hs.py` | item 6 on the Hoffman–Singleton graph |
| `check/sign_identity.py`, `check/latin_parity.py` | the sign identity on the Petersen and Hoffman–Singleton graphs |

The formal part was compiled with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

    lean lean/MooreLattice.lean

The log is in `lean/MooreLattice.log`. `verify_packet.py` reads this log but does not compile the file. The three theorems use only `propext`, `Classical.choice` and `Quot.sound`. The formal statement of item 2 contains the trace 0 of A. The multiplicities of the eigenvalues follow from it by the short computation given in the note.

## What is not formalised

The extension theorem uses the local–global principle for quadratic forms, and item 1 uses the theorem of Elkies. Both are taken from the literature. The impossibility of a 24th branch rests on two independent exhaustive computer searches.

## Data

`data/partial23_matchings.txt` starts with the number of branches. Every other line is `g h p_0 … p_55`: leaf x of branch g is joined to leaf p_x of branch h. `data/partial23_voltages.txt` is the same graph written with elements of AGL(1,8). The graphs on 20, 21 and 22 branches, completed by a root and its neighbours, are not contained in a Moore graph either.

`data/lattice18.json` holds the Gram matrix S, the operator A (column b is the image of the b-th basis vector) and the vector j.

`data/partial17_weights.txt` and `data/degree7_weights.json` contain the integral certificates of the fractional test. `tools/make_degree7_weights.py` produces the second file and needs numpy and scipy; the check does not.

Code is under the MIT License, text under CC BY 4.0.
