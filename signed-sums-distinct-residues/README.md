# Four out of fourteen

**Signed sums of distinct residues**

[Read the note (4 pages)](Four-out-of-Fourteen.pdf) · [Editable source](four-out-of-fourteen.typ) · [По-русски](RU.md)

Take any fourteen residues modulo 17. Among them there are always four whose sixteen subset sums are all different. A conjecture in B. Bajnok's book *Additive Combinatorics: A Menu of Research Problems* (2018, [arXiv:1705.07444](https://arxiv.org/abs/1705.07444)) says that this fails even for some sets of fifteen residues. The note refutes the conjecture and answers two other questions of the same section.

## Results

1. **Conjecture F.190 is false (Problem F.191).** The smallest counterexample is n = 17 with sets of 14 or 15 residues. The conjecture also fails for n = 2ᵏ + 1 and n = 2ᵏ + 3 with sets of 2ᵏ − 1 residues for every k ≥ 4. For these two families the note gives the exact size from which every set contains k residues with different subset sums. This uses a theorem of [Cambie, Gao, Kim and Liu](https://arxiv.org/abs/2308.03748).
2. **Problem F.158.** For a prime p ≥ 7 the largest set of residues modulo p in which no sum ±a ± b ± c of three different elements is zero has ⌈p/3⌉ elements.
3. **Problem F.161.** For even n and odd h with n/2 − 1 ≤ h ≤ n − 1 the largest set of residues modulo n in which no signed sum of h different elements is zero has max(n/2, h) elements. The only exception is n = 4, h = 1.

We make no claim of priority. This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs `check/distinct.py` (less than a minute): a table of dimensions from all subsets for n ≤ 19, the two families, complete searches for small primes, and the complete search for n ≤ 22 that is a part of the proof of the third result. The optional program `check/dimension.cpp` extends the table to n ≤ 24:

    c++ -O3 -o dimension check/dimension.cpp && ./dimension 24

Code is under the MIT License, text under CC BY 4.0.
