# Unitary Moore graphs

**The equation of the missing graph of degree 57 has solutions in unitary matrices.**

[Read the note (4 pages)](Unitary-Moore-Graphs.pdf) · [Editable source](unitary-moore-graphs.typ) · [По-русски](RU.md)

A Moore graph of degree 57 and diameter 2 would have 3250 vertices. Since 1960 nobody has found one or proved that there is none. Such a graph is a set of permutation matrices of size 56 that satisfy one matrix equation, or unitary matrices of size 55 if the constant vectors are split off. The note keeps the equation and allows any unitary matrices, of any size r. We call a solution a unitary Moore graph of degree k and size r.

## Results

1. **Degrees and sizes.** The degree of a unitary Moore graph is k = q² + q + 1 with an integer q ≥ 1, and the size is a multiple of (2q + 1)/g, where g = 3 if q leaves the remainder 1 modulo 3 and g = 1 otherwise. For size k − 2 this is the theorem of Hoffman and Singleton: k is 3, 7 or 57.
2. **Every such degree occurs.** For every q there is a solution that is invariant under all permutations of the k indices. It comes from the representation of the symmetric group with the Young diagram of q + 1 rows of length q. For q = 1 it is the Petersen graph, and for q = 2 it is the Hoffman–Singleton graph, because of the outer automorphism of S₆.
3. **Tripling.** A solution of degree κ gives a solution of degree 9κ − 6. The degrees 3 and 7 of the two known graphs give 21 and 57. The solution of degree 57 has size 92820.
4. **Degree 21, size 3.** No Moore graph of degree 21 and diameter 2 exists, but a solution of size 3 does, and this is the smallest possible size. It is a 63 × 63 matrix of zeros and sixth roots of unity, given by a formula in one line.

The equation and unitarity alone cannot rule out degree 57 when size is unrestricted. The note does not decide whether the graph exists. Both degree-57 constructions have size greater than 55. Tripling gives size 92820. We do not know whether sizes 5 or 55 are possible.

The existence in item 2 is a special case of a theorem of Fickus, Iverson, Jasper and Mixon ([arXiv:2406.19542](https://arxiv.org/abs/2406.19542), Theorem 5.3); the note contains a short proof. We have not found the connection with Moore graphs and items 3 and 4 in the literature. We make no claim of priority. This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer, standard library only:

    python3 verify_packet.py

This checks the file hashes and runs `check/unitary.py` (a few seconds). The program works with exact integers and fractions. It verifies the formula for degree 21, the tripling in a second case (degree 21, size 15), the lemma behind item 2 for q ≤ 3, and the two known graphs built as in the note. The proofs do not depend on the program.

Code is under the MIT License, text under CC BY 4.0.
