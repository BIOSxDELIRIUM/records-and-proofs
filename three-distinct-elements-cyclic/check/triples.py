"""Sums of three distinct elements in cyclic groups: the counterexample, the lower bound by levels and the extremal sets.

Exact integer arithmetic, standard library only (Python 3.9+).
"""
import sys
from itertools import combinations
from math import gcd
def triples(A, n): return {sum(t) % n for t in combinations(sorted(A), 3)}
def u(n, m): return min(d * (3 * (-(-m // d)) - 2) for d in range(1, n + 1) if n % d == 0)
def conjectured(n, m):
    """the bound of Corollary D.55, conjectured to be the minimum (D.56)"""
    d0 = gcd(n, m - 1)
    if d0 >= 8: e = 3 + d0
    elif d0 == 7 or (d0 <= 5 and ((n % 3 == 0 and m % 3 == 0) or (n % (3 * m - 9) == 0 and (m - 3) % 5 == 0))): e = 10
    elif d0 == 6 or (m == 6 and n % 10 == 0 and n % 3 != 0): e = 9
    else: e = 8
    return min(u(n, m), 3 * m - e)
def prime(q): return q > 1 and all(q % p for p in range(2, int(q ** 0.5) + 1))
CASES = ((10, 16, 41, (0, 2, 4, 6, 7, 9)), (15, 23, 61, (0, 1, 3, 4, 6, 9, 10, 13)))
def family(d, q, C): return [q * i for i in range(d)] + [(1 + q * c) % (d * q) for c in C]
def smallest(d, h):
    """smallest[t] = least number of sums of h distinct elements of a t-subset of Z_d, 0 for t < h"""
    out = [0] * (d + 1)
    for t in range(h, d + 1): out[t] = min(len({sum(c) % d for c in combinations((0,) + C, h)}) for C in combinations(range(1, d), t - 1))
    return out
def partitions(rest, cap):
    if rest == 0: yield (); return
    for b in range(min(rest, cap), 0, -1):
        for p in partitions(rest - b, b): yield (b,) + p
def level_bound(b, d, U, V, W):
    L = [0] * (d + 1); r = len(b)
    def update(w, number):
        for v in range(1, min(w, d) + 1): L[v] = max(L[v], number)
    for i in range(r):
        for j in range(i, r):
            for k in range(j, r):
                x, y, z = b[i], b[j], b[k]; s = i + j + k; F, P, Q, R, T = W(x, y, z), W(U[x], z), W(U[y], x), W(U[x], y), V[x]
                update(min(F, P, Q, R, T), s + 1)
                if i < j: update(min(F, Q, R), s)
                if j < k: update(min(F, P, R), s)
                if i < k: update(min(F, P, Q), s)
                if i < j < k: update(F, s - 2)
    return sum(L)
if __name__ == "__main__":
    A = [0, 41, 82, 123, 164, 205, 246, 287, 328, 369, 1, 83, 165, 247, 288, 370]
    assert sorted(A) == sorted(family(10, 41, CASES[0][3])) and len(set(A)) == 16 and len(triples(A, 410)) == 39 and conjectured(410, 16) == 40
    print("modulo 410: 16 elements with", len(triples(A, 410)), "sums of three distinct elements, conjectured minimum", conjectured(410, 16))
    for d, m, q0, C in CASES:
        for q in [p for p in range(q0, 400) if prime(p)]: assert len(triples(family(d, q, C), d * q)) == 4 * d - 1 and conjectured(d * q, m) == 4 * d
        U, V = smallest(d, 2), smallest(d, 3); divisors = [g for g in range(1, d + 1) if d % g == 0]
        W = lambda *t: 0 if min(t) == 0 else min(g * (1 + sum((x - 1) // g for x in t)) for g in divisors)
        assert U == sorted(U) and V == sorted(V); res = sorted((level_bound(b, d, U, V, W), b) for b in partitions(m, d))
        assert res[0] == (4 * d - 1, (d, m - d)) and res[1][0] == 4 * d and 2 * m - 4 < q0 and 3 * m - 9 < q0
        best = {frozenset(S) for S in combinations(range(d), m - d) if len(triples(S, d)) == d - 1}; images = {frozenset((a * c + t) % d for c in C) for a in range(d) if gcd(a, d) == 1 for t in range(d)}
        assert best == images and V[m - d] == d - 1
        print(f"d = {d}, m = {m}: {len(res)} partitions, least bound {res[0][0]} only for {res[0][1]}, next {res[1][0]}; {len(best)} extremal sets in Z_{d}, one affine class")
    # the general upper bound: a full cosets and a k-subset C of one more coset
    V = {d: smallest(d, 3) for d in range(3, 15)}; first = None
    for n in range(5, 431):
        for m in range(4, n + 1):
            w = None
            for d in V:
                if n % d == 0 and m > d and m % d:
                    a, k = divmod(m, d)
                    if 3 * a < n // d and 3 * a * d + V[d][k] < (w := conjectured(n, m) if w is None else w): first = first or (n, m, d)
    assert first == (410, 16, 10); print("smallest n for which full cosets of a subgroup of order at most 14 and a part of one more coset give a counterexample:", first[0]); print("TRIPLES PASSED")
