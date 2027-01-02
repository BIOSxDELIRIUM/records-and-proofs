# What arithmetic can exclude for distance-regular graphs

**An exact procedure, and the answer for the arrays with integral eigenvalues in the tables of Brouwer, Cohen and Neumaier.**

[Read the note (4 pages)](DRG-Arithmetic.pdf) · [Editable source](drg-arithmetic.typ) · [По-русски](RU.md)

The distance matrices of a distance-regular graph on N vertices act on the lattice Z^N. Determinants, discriminant forms, Hasse invariants and 2-adic characteristic vectors of the eigenspaces in this lattice have excluded many parameter sets, most recently by D. Plummer and A. Kovaľ in December 2026. All these conditions are necessary. How far can they reach?

Replace Z^N by any positive definite unimodular lattice with the same identities and parities. We call this a *scheme lattice*; a graph is the same as a scheme lattice with L = Z^N.

## Result

**Theorem A.** For every symmetric association scheme with integral eigenvalues, the existence of a scheme lattice is decided by a finite computation. At each prime a lattice is enlarged by one vector at a time; if this gets stuck before the lattice is unimodular, there is no local lattice at all, whatever one tries.

**Theorem B.** Among the 445 arrays with integral eigenvalues in the tables of Brouwer, Cohen and Neumaier (diameters 3 and 4, at most 4096 vertices; 1414 arrays in all) a scheme lattice exists for all but 12. Each of the 12 was already known not to exist. For {27,16,9;1,3,12}, known not to exist because it would be a Terwilliger graph, the note gives a new, arithmetic reason.

So on these 445 arrays identities, integrality and parities give no new exclusion. To exclude any further array one needs something else: short vectors, theta series, identities of higher degree, or the geometry of the graph.

**What is new and what is not.** The necessary conditions are those of Plummer–Kovaľ and of our earlier notes; the 12 arrays were known not to exist. New to our knowledge are the exact procedure, the fact that it finds nothing else among the 445 arrays, and the arithmetic reason for {27,16,9;1,3,12}. We make no claim of priority. The note settles no open case: its 12 exclusions were known, and a scheme lattice does not show that a graph exists.

## Reproduction

Python 3.9 or newer, standard library only, about a minute:

    python3 verify_packet.py

It checks all 433 certificates in `data/certificates.jsonl` twice (a certificate is a local scheme lattice at every relevant prime, which by the local-global step gives a scheme lattice): with `check/verify_certs.py` and with `check/check_certs.py`, an independent checker written by another model family (Gemini 4 Neon) from a specification alone, which computes all parameters from the intersection array itself. Then it decides 34 arrays again from scratch, among them nine of the twelve excluded ones. `python3 check/decide_sample.py --all` decides all 445 arrays again (about 1.5 CPU hours). With PARI/GP installed, `gp -q check/drg27_local.gp < /dev/null` repeats the computation at 2 for {27,16,9;1,3,12} in a separate program (about a minute); its output is `data/drg27_local.txt`.

This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician. Code is under the MIT License, text under CC BY 4.0.
