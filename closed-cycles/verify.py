#!/usr/bin/env python3
"""Closed labelings of cycles, exact and complete, standard library only. See README.md.

    python3 closed-cycles/verify.py          n = 3, ..., 14, about half a minute
    python3 closed-cycles/verify.py 14       one length

A closed labeling of C_n gives a permutation p with x_i + x_{i+1} + x_{p(i)} = 0 for all i. Vectors of F_2^n are written as integers;
the vector v stands for the sum of the x_i with bit i of v set. FORBIDDEN is the set of all vectors that cannot be zero sums, kept as
one integer with 2^n bits: at the start the vectors with one or two bits set and their complements, because the x_i are distinct and
not 0 and the sum of all x_i is 0. If r is a zero sum, then with every v also v + r is forbidden.
"""
import sys, time


def translate(F, r, n, masks):
    """The set {v + r : v in F}."""
    for b in range(n):
        if r >> b & 1:
            F = (F & masks[b]) << (1 << b) | F >> (1 << b) & masks[b]
    return F


def search(n):
    size = 1 << n
    masks = []                                            # masks[b]: all v whose bit b is 0
    for b in range(n):
        m = (1 << (1 << b)) - 1
        for c in range(b + 1, n):
            m |= m << (1 << c)
        masks.append(m)
    J = size - 1
    F = 0
    for i in range(n):
        for k in range(i, n):
            w = 1 << i | 1 << k
            F |= 1 << w | 1 << (J ^ w)
    rel = [[1 << i | 1 << (i + 1) % n | 1 << q if q not in (i, (i + 1) % n) else None for q in range(n)] for i in range(n)]
    kind = lambda i, q: min((q - i) % n, (1 - q + i) % n)  # turning the cycle keeps q - i, reflecting it changes q - i to 1 - (q - i)
    nodes, found = 0, []

    def go(F, p, used, least):
        nonlocal nodes
        nodes += 1
        free = [i for i in range(n) if p[i] is None]
        if not free:
            found.append(list(p))
            return
        best = None
        cols = {q: [] for q in range(n) if not used >> q & 1}
        for i in free:                                    # the place with the fewest possibilities
            o = [(i, q) for q in cols if rel[i][q] and kind(i, q) >= least and not F >> rel[i][q] & 1]
            if best is None or len(o) < len(best):
                best = o
            if not o:
                return
            for x in o:
                cols[x[1]].append(x)
        best = min([best] + list(cols.values()), key=len)
        for i, q in best:
            p[i] = q
            go(F | translate(F, rel[i][q], n, masks), p, used | 1 << q, least)
            p[i] = None

    for d in range(2, (n + 1) // 2 + 1):                  # without loss of generality place 0 has the least kind d, and p(0) = d
        if not F >> rel[0][d] & 1:
            go(F | translate(F, rel[0][d], n, masks), [d] + [None] * (n - 1), 1 << d, d)
    return nodes, found


def labels(n, p):
    """The labeling that belongs to p: reduce the unit vectors modulo the zero sums; checked from the definition."""
    basis = {}
    def red(v):
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        return v
    for i in range(n):
        v = red(1 << i ^ 1 << (i + 1) % n ^ 1 << p[i])
        if v:
            basis[v.bit_length()] = v
    for t in sorted(basis):                               # full reduction, so that every class has one representative
        for s in basis:
            if s > t and basis[s] >> (t - 1) & 1:
                basis[s] ^= basis[t]
    def full(v):
        for t in sorted(basis, reverse=True):
            if v >> (t - 1) & 1:
                v ^= basis[t]
        return v
    x = [full(1 << i) for i in range(n)]
    keep = [b for b in range(n) if b + 1 not in basis]
    x = [sum((v >> b & 1) << j for j, b in enumerate(keep)) for v in x]
    ok = len(set(x)) == n and {x[i] ^ x[(i + 1) % n] for i in range(n)} == set(x)
    return x if ok else None


if __name__ == "__main__":
    known = {3: True, 4: False, 5: False, 6: False, 7: True, 8: False, 9: True, 10: True, 11: False, 12: True, 13: True}   # Jamison and Zheng 1992
    for n in [int(sys.argv[1])] if len(sys.argv) > 1 else range(3, 15):
        t = time.time()
        nodes, found = search(n)
        line = "n = %2d: %d search nodes, " % (n, nodes)
        if found:
            x = labels(n, found[0])
            if x is None:
                sys.exit("FAILED: a solution does not give a closed labeling")
            line += "closed labeling, for example " + " ".join(map(str, x))
        else:
            line += "no closed labeling"
        if n in known and known[n] != bool(found):
            sys.exit("FAILED: disagrees with Jamison and Zheng for n = %d" % n)
        print(line + ", %.1f s" % (time.time() - t), flush=True)
