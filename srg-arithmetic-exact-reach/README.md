# The exact reach of arithmetic conditions for strongly regular graphs

**One sign modulo 4, and nothing else.**

[Read the note (5 pages)](Exact-Reach-SRG.pdf) · [Editable source](exact-reach-srg.typ) · [По-русски](RU.md)

The adjacency matrix A of a strongly regular graph on v vertices acts on the lattice Z^v. In the autumn of 2026 D. Obata, D. Djematene, A. Kovaľ and D. Plummer excluded more than seventy open parameter sets by looking at determinants, discriminant forms and characteristic vectors of the eigenspaces in this lattice. All these conditions are necessary. The note determines how far they reach.

## Result

Replace Z^v by any positive definite unimodular lattice L of rank v, with a self-adjoint A and a vector j in place of (1, ..., 1), and keep all identities and parities. We call this an *SRG lattice*. A graph is the same as an SRG lattice with L = Z^v.

**Theorem.** Let r > s be the eigenvalues, assumed to be integers, and let both multiplicities be at least 6 and v at least 17. An SRG lattice exists if and only if one of the following holds:

- −1 is not a square modulo r − s (that is, r − s is divisible by 4 or by a prime that is 3 modulo 4);
- one explicit congruence modulo 4 between the multiplicity of an eigenvalue and a divisor of v holds (formula (3) of the note).

In Brouwer's table up to 1300 vertices (read on 1 January 2027) the congruence fails for 77 complementary pairs, all already known to be nonexistent. Each of the 1221 open pairs with integral eigenvalues has an SRG lattice. So no contradiction can be derived for them from the identities, the integrality and the parities alone. This includes Conway's graph (99, 14, 1, 2), and beyond the table the missing Moore graph (3250, 57, 0, 1). To exclude any of them one needs something else, for example short vectors, theta series or identities of higher degree.

**What is new and what is not.** The necessity of the congruence was known: for odd r − s by Obata and Djematene, in general in the form of Plummer's second-moment test, which excludes the same 77 pairs. New to our knowledge is the converse, the existence of the lattices. We make no claim of priority. The note does not decide the existence of any graph.

## Reproduction

Python 3.9 or newer, standard library only, about one minute:

    python3 verify_packet.py

The program `check/exact_reach.py` evaluates the condition for all 2124 pairs of the table with integral eigenvalues. For each of the 1221 open pairs and for (3250, 57, 0, 1) it follows the proof: it writes down the local lattices at all relevant primes as explicit Gram matrices, checks all axioms in exact arithmetic and checks the product formula for the Hasse invariants.

This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician. Code is under the MIT License, text under CC BY 4.0.
