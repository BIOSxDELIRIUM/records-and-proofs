# Open strongly regular graphs that cannot be vertex-transitive

**32 parameter sets, by a closed form of the criterion of Djematene and Kovaľ.**

[Read the note (4 pages)](Reciprocity-SRG.pdf) · [Editable source](reciprocity-srg.typ) · [По-русски](RU.md) · [The list](data/excluded.txt)

Brouwer's table of strongly regular graphs (read on 1 January 2027) contains 1221 complementary pairs of parameter sets with integral eigenvalues and at most 1300 vertices whose existence is open. We show:

- for 32 of them no graph with these parameters is vertex-transitive;
- for 66 of them, including these 32, no graph is a Cayley graph;
- for 16 of them a certain prime p that divides the number of vertices is not the order of any automorphism (8 of these cases were known).

## The condition

Let r > s be the eigenvalues and let p be an odd prime that divides v but not r − s. Then p divides exactly one of k − r and k − s. Let θ be the eigenvalue for which it does not divide k − θ. If every prime divisor of r − s has odd order modulo p, and there is an automorphism of order p without fixed vertices, then

    the product of q^(exponent of q in v) over the primes q that divide k − θ and not r − s

is a square modulo p. The note also treats automorphisms with fixed vertices.

**What is new and what is not.** The comparison of determinants behind this condition is due to D. Djematene (p = 3, 2026) and A. Kovaľ (all p, November 2026), who excluded prime orders of automorphisms for eleven parameter sets. Kovaľ's criterion already covers 55 of the 66 cases, including all 32. New to our knowledge are the closed form, the consequence for vertex-transitive graphs and the list. We make no claim of priority. None of this excludes the graphs themselves.

## Reproduction

Python 3.9 or newer, standard library only, about 20 seconds:

    python3 verify_packet.py

The program `check/reciprocity.py` computes both sides of the underlying product formula for 71 triples of a real graph, an automorphism and an eigenvalue, tests the condition on two infinite families where the automorphism exists (645 cases), and recomputes the list.

This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician. Code is under the MIT License, text under CC BY 4.0.
