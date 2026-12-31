"""Recover the order-34 sum colouring by a small two-layer search.

A subset of Z/34 is represented by its images in Z/2 x Z/17.
A and B denote residues mod 17 on its even and odd layers.
Search stops at one witness. There is no nonexistence claim.
"""

from itertools import combinations

n = 17
full = (1 << n) - 1


def bits(residues):
    return sum(1 << i for i in residues)


def positions(mask):
    return [i for i in range(n) if mask >> i & 1]


def rotate(mask, d):
    return ((mask << d) | (mask >> (n - d))) & full


def even_layer():
    # It is enough for this search to try five even and eight odd residues.
    # Keep one representative per affine orbit of the five-set.
    seen = set()
    for tail in combinations(range(1, n), 4):
        A = bits(tail) | 1
        if A in seen:
            continue
        yield A
        points = (0,) + tail
        for base in points:
            for a in range(1, n):
                seen.add(bits(a * (j - base) % n for j in points))


def correlations(S):
    return tuple((S & rotate(S, d)).bit_count() for d in range(1, 9))


def recover():
    by_corr = {}
    for items in combinations(range(n), 8):
        B = bits(items)
        v = correlations(B)
        if max(v) <= 5:
            by_corr.setdefault(v, []).append(B)
    for A in even_layer():
        u = correlations(A)
        for v, blocks in by_corr.items():
            if any(x + y > 5 for x, y in zip(u, v)):
                continue
            for B in blocks:
                if (A & B).bit_count() > 2:
                    continue
                if all(
                    (A & rotate(B, d)).bit_count() + (A & rotate(B, 17 - d)).bit_count()
                    <= 5
                    for d in range(1, 9)
                ):
                    return A, B
    raise ValueError("No valid pattern was recovered")


if __name__ == "__main__":
    A, B = recover()
    print("Even layer", positions(A))
    print("Odd layer", positions(B))
    S = [j for j in range(34) if (A, B)[j % 2] >> (j % 17) & 1]
    print("Residues modulo 34", S)
    if bits(S) != 9314770983:
        raise ValueError("The candidate does not match the Lean seed")
    print("Matched seed34", bits(S))
