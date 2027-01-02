# Antipodal covers of complete graphs and sums of two squares

**What identities and parities can exclude, for every n.**

[Read the note (5 pages)](Two-Squares-Covers.pdf) · [Editable source](two-squares-covers.typ) · [По-русски](RU.md)

Take n groups of r points. Join every point to exactly one point of each other group, so that any two points from different groups that are not joined have exactly c common neighbours. Such a network is an antipodal distance-regular cover of the complete graph K_n. For many triples (n, r, c) nobody knows whether it exists. In December 2026 D. Plummer and A. Kovaľ excluded 101 triples with n ≤ 1300 by a test at the prime 2. Four infinite families are known to be excluded by arguments of this kind (M. J. Dakessian; Plummer and Kovaľ).

## Result

Let a > 0 > b be the two eigenvalues given by ab = 1 − n, a + b = n − 2 − rc. We call (n, r, c) *admissible* if a, b and the multiplicities n(r−1)|b|/(a−b) and n(r−1)a/(a−b) are integers, (r−1)c ≤ n−2, and c is even whenever n and r are both even. Every cover with integral a and b is admissible.

**Theorem 1.** Let (n, r, c) be admissible, let z be one of a, b and z' the other one. Suppose that a − b and gcd(z + 1, r) are both sums of two coprime squares. Then the cover does not exist if

- r is even and n ≡ 6 (mod 8); or
- n is odd, r and z are even and |z'| ≡ 3 (mod 4); or
- n is odd, r ≡ 2 (mod 4), z is odd and r/2 ≢ (−1)^(z'/2) (mod 4); or
- n is odd, r ≡ 3 (mod 4), and z' is even with a − b odd, or divisible by 4 with a − b even.

**Theorem 2.** For all other admissible (n, r, c) there is a positive definite unimodular lattice of rank rn with the identities of the association scheme and the parities of a cover, in place of Z^(rn). So there the identities and the parities give no contradiction, as long as one does not use that the lattice is Z^(rn). (In the cases of Theorem 1 there is no such lattice either.)

**Example by hand.** n = 22, r = 6, c = 4 gives a = 3, b = −7. Now 10 = 1² + 3², gcd(4, 6) = 2 = 1² + 1², and 22 ≡ 6 (mod 8). So there is no such network on 132 points.

The theorem gives the 101 triples of Plummer and Kovaľ with n ≤ 1300, 276 triples with n ≤ 4000, and each of the four infinite families in one line.

**What is new and what is not.** Each single exclusion is of the kind found by Plummer and Kovaľ; by their count 25 of the 101 also follow from Dakessian's rank congruence. New to our knowledge are the closed form for all n and the converse, Theorem 2. We make no claim of priority. Theorem 2 does not say that the covers exist.

## Reproduction

Python 3.9 or newer, standard library only, about two minutes:

    python3 verify_packet.py

The program `check/two_squares.py` does not use the theorems. For each of the 5938 triples with n ≤ 1300 that pass the usual conditions it searches for local lattices at all relevant primes and verifies them from scratch as explicit matrices in exact arithmetic, or it shows that the necessary conditions contradict each other. Then it compares the outcome with Theorems 1 and 2. `python3 check/two_squares.py 4000` goes up to n = 4000.

This is an AI-assisted research note from the BIOS × Delirium Research Lab. It has not been reviewed by an outside mathematician. Code is under the MIT License, text under CC BY 4.0.
