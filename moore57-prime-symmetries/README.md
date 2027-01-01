# Prime symmetries that arithmetic cannot exclude

**Strongly regular graphs with an automorphism of prime order, and the missing Moore graph.**

[Read the note (5 pages)](Prime-Symmetries.pdf) · [Editable source](prime-symmetries.typ) · [По-русски](RU.md)

Nobody knows whether a Moore graph of degree 57 and diameter 2 exists. It would have 3250 vertices. By Mačaj and Širáň and by Ishida an automorphism of prime order could only have order 3, 5, 7, 11, 13 or 19. No contradiction is known for any of these orders.

## Results

The adjacency matrix acts on the lattice Z^3250. We replace this lattice by another positive definite unimodular lattice and keep the identity and both parity conditions in (1) of the note.

1. **The missing Moore graph.** For each of the six primes there is such a lattice with an automorphism of this order. It has the traces that an automorphism of the graph would have, and at every prime it is the same as a permutation of the vertices (17 possible pairs of traces; for the order 5 only the case without fixed vertices). So these lattice axioms and trace data alone cannot rule out any of the six orders.
2. **Strongly regular graphs in general.** Let p be an odd prime that divides the number of vertices but not the difference r − s of the eigenvalues. Djematene and Kovaľ found a condition for automorphisms of order p without fixed vertices: if all prime divisors of r − s have odd order modulo p, a certain divisor of v is a square modulo p. Assuming an SRG lattice exists and the dimension bounds in Theorem 1 hold, this criterion is necessary and sufficient for a lattice with such a symmetry.

To exclude a symmetry one has to use something else, for example that the entries of the matrix are 0 and 1. The note does not say that the graph or an automorphism exists.

The note builds on two others in this repository: [the exact reach of arithmetic conditions](https://github.com/BIOSxDELIRIUM/records-and-proofs/tree/main/srg-arithmetic-exact-reach) and [open graphs that cannot be vertex-transitive](https://github.com/BIOSxDELIRIUM/records-and-proofs/tree/main/srg-not-vertex-transitive). We have not found these results in the literature and make no claim of priority.

## Reproduction

Python 3.9 or newer, standard library only, about 40 seconds:

    python3 verify_packet.py

The program takes the 1221 open parameter sets of Brouwer's table with integral eigenvalues and all primes p within the bounds of the theorem, 1082 pairs. In the 1043 pairs where the condition holds or is empty it constructs the local lattices explicitly, checks them in exact arithmetic and checks the product formulas. In the other 39 it finds none. It also goes through the 17 cases of the Moore graph.

This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician. Code is under the MIT License, text under CC BY 4.0.
