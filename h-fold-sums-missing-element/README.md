# One in h

**Sets whose h-fold sums miss an element**

[Read the note (5 pages)](One-in-h.pdf) · [Editable source](one-in-h.typ) · [По-русски](RU.md)

How many residues modulo n can we choose so that no h of them, repetition allowed, add up to zero? For n = 40 and h = 4 the residues 1, 2, …, 9 will do, and ten are too many. B. Bajnok conjectured the answer for all n and h in his book *Additive Combinatorics: A Menu of Research Problems* (2018, [arXiv:1705.07444](https://arxiv.org/abs/1705.07444)). The note proves the conjecture and gives an upper bound for all finite abelian groups.

## Results

1. **Conjecture F.5 and Problem F.7.** The largest such set of residues modulo n has max over d | n of (n/d)·⌈(d − gcd(d, h))/h⌉ elements, for all n and h. The same is done for sums that miss any other residue t. Conjecture F.22, on sums of three terms with signs, follows at once.
2. **All finite abelian groups.** If no sum of h elements of A is equal to t, then |A| is at most the maximum of |L|·⌈([G : L] − N)/h⌉ over the subgroups L of G, where N is the number of solutions of hx = t + L in G/L.
3. **Problem F.15, in many cases.** The bound is exact if, for every prime p dividing h, the Sylow p-subgroup of hG is cyclic, and also for h = 2.
4. **Where the bound is not exact.** Among the groups of order at most 200, for t = 0, there are six such pairs (G, h) only. The note gives the exact values for them. The smallest is Z₈ × Z₈ with h = 4, where the largest set has 10 elements and the bound is 12. The exact values are also found for two infinite families, Z₉ × Z₃ᵃ (a ≥ 2) with h = 3 and Z₈ × Z₂ᵃ (a ≥ 3) with h = 4.

The abstract of a [talk by J. Terkel](https://math.camden.rutgers.edu/files/PUMC-2023-Program-and-Campus-Map.pdf) (2023) announces the maximum for t = 0 in all cyclic groups and in infinitely many noncyclic ones. We have not found a text with the proof, and we make no claim of priority. This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician.

## Lean

[lean/OneInH.lean](lean/OneInH.lean) proves the general upper bound, the exact value for cyclic groups and every target, and Conjecture F.5 in the form of the book. Kneser's theorem was not in Mathlib, so the file also proves it (after M. DeVos, [arXiv:1303.3539](https://arxiv.org/abs/1303.3539)). Mantas Bakšys and Yaël Dillies had formalised Kneser's theorem in Lean before us, in 2023, in [LeanCamCombi](https://github.com/YaelDillies/cam-combi/blob/594b4b3c02a4785834021938497bee6a77f1599c/LeanCamCombi/Kneser/Kneser.lean). Lean 4.36.0, Mathlib of 16 November 2026, only the axioms `propext`, `Classical.choice`, `Quot.sound`; replayed by the independent checker nanoda (28533 declarations, no errors, [log](lean/OneInH.nanoda.log)). The exactness theorem for noncyclic groups is not formalised.

## Reproduction

Python 3.9 or newer is enough. No external packages.

    python3 verify_packet.py

This checks the file hashes and runs two programs (less than a minute). `check/missing.py` compares the theorems with an exhaustive search in small groups, tests the sets from the proofs by definition and finds the list of exceptions. `check/exceptions.py` proves the six exact values by a complete search. The optional program `check/groups.cpp` repeats the comparison for all groups of order at most 36 and 2 ≤ h ≤ 12:

    c++ -O3 -o groups check/groups.cpp && ./groups 2 36 12

Code is under the MIT License, text under CC BY 4.0.
