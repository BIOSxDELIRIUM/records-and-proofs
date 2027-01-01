"""Checks for the note "A Subgroup and One More Point" (sums of h >= 3 distinct elements). Python 3.9+, standard library only.
1. Numerical facts in Sections 4 to 8 with exact numbers, for many m and h, and the convexity in Lemma 4.  2. The examples of Section 1.
3. For all sets containing 0 in all abelian groups of order from 5 to 16: Lemma 2, the bounds for |U| and v in Sections 4, 5 and 6,
   Theorem 1, and the description of equality in Theorem 2 for all m >= h+4 (except m = 8, h = 4).
   Lemma 1 for all sets in the groups of order <= 9, Lemma 3 for the orders 8 to 16.
The finite part of the proof (Section 9) is check/gap.cpp; check/small.cpp is a larger search that the proof does not need."""
import sys, time
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

def types(n, last=1):                                   # invariant factors d1 | d2 | ... of the abelian groups of order n
    if n == 1: yield (); return
    for d in range(2, n + 1):
        if n % d == 0 and d % last == 0:
            for r in types(n // d, d): yield (d,) + r

class Group:
    def __init__(s, f):
        s.f = f; s.el = list(product(*map(range, f))); s.n = len(s.el); ix = {e: i for i, e in enumerate(s.el)}
        s.add = [[ix[tuple((a + b) % m for a, b, m in zip(x, y, f))] for y in s.el] for x in s.el]; s.neg = [r.index(0) for r in s.add]

def sums(G, A, h):                                      # the set of the sums of h distinct elements, from the definition
    d = [{0}] + [set() for _ in range(h)]
    for a in A:
        for j in range(h, 0, -1): d[j] |= {G.add[a][s] for s in d[j - 1]}
    return d[h]

def numbers():
    for m in range(7, 1500):                            # Section 4, Step 1, and (3) in Section 5: how small can |U| be?
        n2 = m * (m - 1) // 2
        for c, lo in ((4, 7), (3, 17)):
            if m >= lo:
                U = m - 4 if m % 2 == 0 else m - 3      # one below the claimed bound; then p is at least n2 - floor(m/2)|U|
                assert all((m - 2) * max(0, n2 - m // 2 * u) > m * (2 * m - c - u) for u in range(max(0, U - 5), U + 1)) and (m - 2) * n2 > m * (2 * m - c)
        if m >= 8:                                      # Section 6, Step 1: inequality (7)
            assert 2 * (n2 - 2 * m + 3) >= n2 - 4 and m // 2 * (n2 - 4) > 2 * n2
            rhs = lambda delta, v: Q(2 * n2, n2 - 4) * (2 * m - 2 - delta - v) + m // 2 * v
            low = m - 6 if m >= 11 else {10: 3, 9: 2, 8: 1}[m]; delta = 0 if m >= 17 else 1 if m >= 9 else 2
            assert rhs(delta, low - 1) < n2 or (m == 8 and rhs(2, 0) == n2)
            for k in range(6, 60):                      # Step 4: more than 2k pairs in the larger part
                if delta or k >= 11: a = -(-(3 * k + 2 + delta) // 4); assert a * (a - 1) // 2 > 2 * k
        if m >= 14: assert 2 + (1 - Q(8, comb(m, 3))) * Q(m * (m - 3), 6) > 2 * m - 2 and Q(m, 6) * (1 - Q(8, comb(m, 3))) > 1    # h = 5
    for j in range(4, 80):                              # Section 7, h >= 6
        for m in range(4 * j + 3, 4 * j + 200): assert (1 - Q(2 ** j, comb(m, j))) * Q(m * (m - 1), 2 * j) > 2 * m - 2
    for j in range(1, 9):                               # Lemma 4: phi(e) = probability that a random j-set meets e given disjoint pairs
        for m in range(max(2 * j, 3), 36):
            phi = [Q(sum((-1) ** i * comb(e, i) * comb(m - 2 * i, j) for i in range(e + 1)), comb(m, j)) for e in range(m // 2 + 1)]
            assert phi[0] == 1 and phi[j] == Q(2 ** j, comb(m, j)) and not any(phi[j + 1:])
            assert all(phi[e] - phi[e + 1] >= phi[e + 1] - phi[e + 2] for e in range(len(phi) - 2))
            assert all(1 - phi[e] >= Q(e, j) * (1 - phi[j]) for e in range(j + 1))

def section8():
    for m in range(8, 11):                              # Section 6, Step 6, for m = 8, 9, 10: all possible (u, f, k, tau, pi)
        v = {8: 1, 9: 2, 10: 3}[m]; S = 2 * m - 2 - (2 if m == 8 else 1); left = []
        for k in range(2, S + 1):
            for f in range(1, S + 1):
                for u in range(1, m + 1):
                    if not (u + 2 * f <= m <= u + f * k): continue
                    for tau in range(max(u + f, 2 * f) + 1, S + 1):
                        for pi in range(1, S + 1):
                            if pi * k >= v and (tau + pi - 1) * k <= S: left.append((u, f, k, tau))
        assert set(left) == ({(3, 3, 2, 7)} if m == 9 else set()), (m, left)
    for m in range(11, 2000):                           # Section 8, Step 3
        assert Q(36, 2 * m - 9) < 3
        for i in range(3): assert Q((2 * m - 3 - i) ** 2, 2 * m - 9 + i) <= Q((2 * m - 3) ** 2, 2 * m - 9)
        if m <= 14: assert (2 * m - 3) ** 2 // (2 * m - 9) <= 32
    for m in range(15, 400):                            # Section 8, Steps 4, 5 and 6
        assert 6 + Q(36, 2 * m - 9) < 8 and all(14 * (c - 3) > c * (c - 1) for c in range(4, 8)) and 2 * m < 4 * (m - 6)
        for t in range(1, 7):
            assert all(3 <= m // 2 - i <= m - t - 3 for i in range(t == 6, 4)) and 2 * (m - t) - 3 >= m and 2 * (m - 6) > m
        for h in range(6, m // 2 + 1):
            N = Q(180 * (h - 3), (m - 2) * (m - 3)) + Q(20 * (h - 2), (m - 4) * (m - 5)); assert N < (5 if h == 6 else 6)
            assert m - 6 >= h + 1 and (15 + 2 * (m - 6) - 2 if h >= 7 else 16 + 2 * (m - 6) - 3) > 2 * m

def examples():
    for h, p in ((3, 7), (3, 101), (4, 11), (4, 53), (5, 17), (6, 19), (7, 23), (8, 29)):      # subgroup of order p and a point in Z_3p
        Z = Group((3 * p,)); S = sums(Z, [3 * i for i in range(p)] + [1], h); m = p + 1
        assert m >= 4 * h - 5 and len(S) == 2 * m - 2 < 3 * p
    G = Group((2, 2, 34)); K = [G.el.index((a, b, 17 * c)) for a in (0, 1) for b in (0, 1) for c in (0, 1)]; x = G.el.index((0, 0, 2))
    S = sums(G, K + [x], 3); assert len(K) == 8 and len(S) == 15 == 2 * 9 - 3 < 16 < 17        # Z_2^3 x Z_17, m = 9, D = 17
    G = Group((4, 4)); A = [G.el.index((a, b)) for a in range(4) for b in (0, 1)]; assert len(sums(G, A, 4)) == 13
    Z9 = Group((9,)); assert len(sums(Z9, [0, 1, 3, 4, 6, 7], 3)) == 8 < 9

def lemma1(top):
    c = 0
    for n in range(3, top + 1):
        for f in types(n):
            G = Group(f)
            for m in range(3, n + 1):
                for A in combinations(range(n), m):
                    if A[0]: break
                    e = [0] * n
                    for a, b in combinations(A, 2): e[G.add[a][b]] += 1
                    for j in range(1, m - 1):
                        S = sums(G, A, j + 2); J = sums(G, A, j); c += 1
                        assert {G.add[z][y] for z in range(n) if e[z] > j for y in J} <= S
                        for X in combinations(A, j): assert len({G.add[a][b] for a, b in combinations([a for a in A if a not in X], 2)}) <= len(S)
    return c

def lemma3():
    c = 0
    for n in range(8, 17):
        for f in types(n):
            G = Group(f)
            for k in (0, 1, 2):
                for Y in combinations(range(n), k):
                    B = [x for x in range(n) if x not in Y]; c += 1
                    if k == 0: assert len(sums(G, B, 4)) == n
                    if n >= 11: assert len(sums(G, B, 3)) == n and (k == 2 or len(sums(G, B, 2)) >= n - 1)
    return c

def allsets(top):
    cnt = dict.fromkeys(('sets', 'lemma 2', 'U', 'U equality', 'v', 'large', 'equality'), 0); exc = set()
    for n in range(5, top + 1):
        for f in types(n):
            G = Group(f); add = G.add; pair = [[1 << add[x][y] for y in range(n)] for x in range(n)]
            tab = [[[sum(pair[x][8 * b + i] for i in range(8) if v >> i & 1 and 8 * b + i < n) for v in range(256)] for b in range(2)] for x in range(n)]
            def shift(v, x): return tab[x][0][v & 255] | tab[x][1][v >> 8]
            def group(A):                               # order of the subgroup generated by A (0 is in A)
                L = 1
                while True:
                    M = L
                    for a in A: M |= shift(M, a)
                    if M == L: return bin(L).count('1')
                    L = M
            def point(A, two):                          # A = (c+K) and one more point?
                for x in A:
                    B = [a for a in A if a != x]; mask = sum(1 << b for b in B); D = [add[b][G.neg[B[0]]] for b in B]
                    if all(shift(mask, d) == mask for d in D) and not (two and any(add[d][d] for d in D)): return True
                return False
            def go(d, A, e):
                m = len(A); cnt['sets'] += 1; c = [bin(x).count('1') for x in d]
                if m >= 3:
                    assert c[2] >= m - 1
                    if c[2] == m - 1: cnt['lemma 2'] += 1; assert group(A) == m and not any(add[a][a] for a in A)
                if m >= 7:
                    U = sum(x >= 2 for x in e); want = m - 3 if m % 2 == 0 else m - 2
                    if c[3] <= 2 * m - 4: cnt['U'] += 1; assert U >= want
                    if c[3] == 2 * m - 3 and m >= 9: cnt['U equality'] += 1; assert U >= want
                if m >= 8 and c[4] <= 2 * m - (3 if m >= 9 else 4): cnt['v'] += 1; assert sum(x >= 3 for x in e) >= (m - 6 if m >= 11 else {10: 3, 9: 2, 8: 1}[m])
                for h in range(3, m - 3):
                    b = 2 * m - (3 if h == 3 else 2)
                    if c[h] <= b and c[h] != group(A):
                        if c[h] == b and point(A, h == 3): cnt['equality'] += 1
                        else: exc.add((n, m, h)); assert c[h] >= 13
                    else: cnt['large'] += 1
                for x in range(A[-1] + 1, n):
                    k = [1]
                    for j in range(1, m + 2): k.append(shift(d[j - 1], x) | (d[j] if j <= m else 0))
                    g = e[:]
                    for a in A: g[add[a][x]] += 1
                    go(k, A + [x], g)
            go([1, 1], [0], [0] * n)
    assert exc == {(16, 8, 4)}, exc
    return cnt

if __name__ == '__main__':
    for title, fn in (('numbers', numbers), ('Section 8', section8), ('examples', examples), ('Lemma 1, pairs (A, j)', lambda: lemma1(9)), ('Lemma 3, sets', lemma3), ('all sets in the groups of order 5 to 16', lambda: allsets(16))):
        t = time.time(); r = fn(); print('%s ok%s (%.0f s)' % (title, '' if r is None else ': %s' % (r,), time.time() - t), flush=True)
    print('BOUND PASSED')
