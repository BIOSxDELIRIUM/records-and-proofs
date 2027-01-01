# Conference graphs and sums of two squares: the classical condition is exact

**Every open entry in Brouwer's table admits an SRG lattice.**

[Read the note (3 pages)](Conference-Exact.pdf) · [Editable source](conference-exact.typ) · [По-русски](RU.md)

A conference graph on v vertices is the same as a symmetric conference matrix of order v + 1. Since Belevitch (1950) it is known that v has to be a sum of two squares. For 63 values of v up to 1300 that satisfy this condition no graph is known; the smallest is 145 (Brouwer's table, read on 1 January 2027).

## Result

The adjacency matrix acts on the lattice Z^v. Replace Z^v by any positive definite unimodular lattice of rank v, with a self-adjoint operator and a vector in place of (1, ..., 1), and keep the identity of the matrix and both parity conditions (formula (1) of the note).

**Theorem.** Let v ≥ 13 be 1 modulo 4 and not a square. Such a lattice, called an SRG lattice, exists if and only if v is a sum of two squares.

Arithmetic conditions that follow solely from the SRG lattice axioms give no further restriction. Together with [the exact reach of arithmetic conditions for strongly regular graphs](https://github.com/BIOSxDELIRIUM/records-and-proofs/tree/main/srg-arithmetic-exact-reach), where the parameters with integral eigenvalues are treated, every open entry of Brouwer's table up to 1300 vertices has such a lattice.

The necessity is classical. The existence of the lattices is new to our knowledge; we make no claim of priority. The note does not say that any of the open graphs exists.

## Reproduction

Python 3.9 or newer, standard library only, a few seconds:

    python3 verify_packet.py

The program checks the determinant and the product formula for all 176 nonsquare sums of two squares v ≡ 1 (mod 4) with 13 ≤ v ≤ 1300, writes the local lattices for a sample of v as explicit matrices, and compares the predictions with the actual Paley graphs on 13, 17, 29, 37 and 41 vertices.

This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician. Code is under the MIT License, text under CC BY 4.0.
