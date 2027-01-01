"""Checks for the note "One in h": the largest A in a finite abelian group G such that no sum of h elements of A (repetition allowed) equals t.

W_t(G,h) = max over subgroups L of |L| * ceil(([G:L] - N)/h), where N is the number of x in G/L with hx = t + L.
Python 3.9+, standard library only. Every part recomputes what the note states; nothing is read from files."""
import sys, time
from itertools import product, combinations
from math import gcd, prod

def groups(n, low=1):
    """invariant factors d1 | d2 | ... | dr of all abelian groups of order n"""
    if n == 1: yield ()
    for d in range(2, n + 1):
        if n % d == 0 and d % low == 0:
            if d == n: yield (n,)
            elif (n // d) % d == 0:
                for r in groups(n // d, d): yield (d,) + r

class Group:
    def __init__(self, T):
        self.T = T; self.E = list(product(*map(range, T))); self.n = len(self.E); self.ix = {e: i for i, e in enumerate(self.E)}
        self.add = [[self.ix[tuple((a + b) % m for a, b, m in zip(x, y, T))] for y in self.E] for x in self.E]
        self.full = (1 << self.n) - 1; self._s = {}
    def shift(self, S, x):
        r = 0; a = self.add[x]
        while S: l = S & -S; r |= 1 << a[l.bit_length() - 1]; S ^= l
        return r
    def mul(self, h, x): return self.ix[tuple(h * a % m for a, m in zip(self.E[x], self.T))]
    def hfold(self, S, h):
        cur = 1
        for _ in range(h):
            r = 0; T = S
            while T: l = T & -T; r |= self.shift(cur, l.bit_length() - 1); T ^= l
            cur = r
        return cur
    def subgroups(self):
        S = {1}; q = [1]
        for H in q:
            for x in range(1, self.n):
                if H >> x & 1: continue
                K = H; y = x
                while not H >> y & 1: K |= self.shift(H, y); y = self.add[y][x]
                if K not in S: S.add(K); q.append(K)
        return q

def W(G, h, t, subs):
    """the bound, straight from the definition"""
    hx = [G.mul(h, x) for x in range(G.n)]; best = 0
    neg = [next(y for y in range(G.n) if G.add[x][y] == 0) for x in range(G.n)]
    for L in subs:
        l = bin(L).count('1'); d = G.n // l
        N = sum(L >> G.add[hx[x]][neg[t]] & 1 for x in range(G.n)) // l
        best = max(best, -(-(d - N) // h) * l)
    return best

def largest(G, h, t, cap):
    """max |A| with t not in hA, exhaustive; stops early only if cap is exceeded"""
    best = 0
    def go(i, a, L):
        nonlocal best
        best = max(best, a)
        if best > cap: return
        for x in range(i, G.n):
            if a + G.n - x <= best or best > cap: return
            M = [L[0]]
            for j in range(1, h + 1): M.append(L[j] | G.shift(M[j - 1], x))
            if not M[h] >> t & 1: go(x + 1, a + 1, M)
    go(0, 0, [1] + [0] * h); return best

def part_small(N, H):
    """every abelian group of order <= N, 2 <= h <= H, every t: the maximum equals W_t"""
    c = 0
    for n in range(2, N + 1):
        for T in groups(n):
            G = Group(T); subs = G.subgroups()
            for h in range(2, H + 1):
                seen = {}
                for t in range(n):
                    w = W(G, h, t, subs); v = largest(G, h, t, w); assert v == w, (T, h, G.E[t], v, w); c += 1
    print(f'small groups: {c} triples (G,h,t), order <= {N}, 2 <= h <= {H}: the maximum equals the bound in every case')

def cyc(n, h, t=0):
    return max(-(-(d - (gcd(d, h) if t % gcd(d, h) == 0 else 0)) // h) * (n // d) for d in range(1, n + 1) if n % d == 0)

def part_cyclic(N):
    """cyclic groups: the interval construction, all n <= N, h <= N, all t; and agreement with Bajnok's v_h(n,h) at t = 0"""
    c = 0
    for n in range(1, N + 1):
        for h in range(1, N + 1):
            v = max(((d - 1 - gcd(d, h)) // h + 1) * (n // d) for d in range(1, n + 1) if n % d == 0); assert v == cyc(n, h)
            for t in range(n):
                best = 0
                for d in (d for d in range(1, n + 1) if n % d == 0):
                    g = gcd(d, h); r = (-t) % g or g; l = -(-(d - r) // h)
                    if l <= 0: continue
                    a = next(a for a in range(d) if (h * a - t - r) % d == 0)
                    lo, hi = h * a, h * (a + l - 1)          # the h-fold sums of {a,...,a+l-1} fill this interval
                    assert (t - lo) % d > hi - lo            # t is not met modulo d
                    best = max(best, l * (n // d))
                assert best == cyc(n, h, t); c += 1
    print(f'cyclic groups: {c} triples (n,h,t) with n, h <= {N}: the interval construction reaches the formula; at t = 0 it is v_h(n,h) of the book')

def part_three(N):
    """h = 3, t = 0: the short form of the formula"""
    for n in range(1, N + 1):
        p = next((p for p in range(2, n + 1) if p % 3 == 2 and n % p == 0), None)     # the smallest divisor that is 2 mod 3 is a prime
        assert cyc(n, 3) == ((p + 1) * n // (3 * p) if p else (n - 1) // 3)
    print(f'h = 3: the short form of the formula agrees with Corollary 3 for n <= {N}')

def part_signed(N):
    """Conjecture F.22: the largest A in Z_n with no zero among +-a+-b+-c (no element with both signs) has v_3(n,3) elements; exhaustive"""
    for n in range(1, N + 1):
        best = 0
        def go(i, A, two, three):                 # two, three: signed sums of 2 and 3 terms of A
            nonlocal best
            best = max(best, len(A))
            for x in range(i, n):
                if len(A) + n - x <= best: return
                one = {y for a in A for y in (a, -a % n)}; t3 = three | {(s + e * x) % n for s in two for e in (1, -1)} | {(s + 2 * e * x) % n for s in one for e in (1, -1)} | {3 * x % n, -3 * x % n}
                if 0 not in t3: go(x + 1, A + [x], two | {(s + e * x) % n for s in one for e in (1, -1)} | {2 * x % n, -2 * x % n}, t3)
        go(0, [], set(), set()); assert best == cyc(n, 3), (n, best, cyc(n, 3))
    print(f'signed sums of three terms: the maximum is v_3(n,3) for all n <= {N} (exhaustive search)')

def quotients(T):
    """isomorphism types of quotients (the same as of subgroups)"""
    return {q for q in product(*[[d for d in range(1, m + 1) if m % d == 0] for m in T]) if all(q[i + 1] % q[i] == 0 for i in range(len(q) - 1))}

def ppow(m, p):
    r = 1
    while m % p == 0: m //= p; r *= p
    return r

def sylow_ok(q, h):
    """for every prime p | h the Sylow p-subgroup of hQ is cyclic"""
    return all(sum(ppow(m, p) > ppow(h, p) for m in q) <= 1 for p in range(2, h + 1) if h % p == 0 and all(p % r for r in range(2, int(p ** .5) + 1)))

def part_exceptions(N):
    """order <= N, t = 0: where is the bound not reached by a quotient to which Theorem 2 applies"""
    bad = []; c = 0
    for n in range(2, N + 1):
        for T in groups(n):
            Q = [(q, prod(q)) for q in quotients(T)]
            for h in range(3, n + 2):
                c += 1; best = good = 0
                for q, o in Q:
                    f = -(-(o - prod(gcd(m, h) for m in q)) // h) * (n // o); best = max(best, f)
                    if f > good and sylow_ok(q, h): good = f
                if good < best: bad.append((T, h, best))
    print(f'orders <= {N}: {c} pairs (G,h), h >= 3; not covered by Theorem 2:', bad)
    assert bad == [((8, 8), 4, 12), ((9, 9), 3, 24), ((9, 9), 6, 12), ((2, 8, 8), 4, 24), ((8, 16), 4, 28), ((9, 18), 6, 24)]

def part_construction(N, H):
    """Theorem 2 as an algorithm: for every G with the Sylow condition build a set and test it by definition"""
    def zero_set(q, h):
        """Q = direct sum of Z_m, m in q (invariant factors), Sylow condition; returns a set of ceil((|Q|-|Q[h]|)/h) or more tuples with 0 not in hA"""
        # split each Z_m into prime power parts
        parts = []
        for i, m in enumerate(q):
            p = 2
            while m > 1:
                if m % p == 0: w = ppow(m, p); parts.append((p, w, i)); m //= w
                p += 1
        kill = [x for x in parts if h % x[1] == 0]; rest = [x for x in parts if h % x[1]]
        C = [x for x in rest if h % x[0] == 0]; R = [x for x in rest if h % x[0]]
        # cyclic layers of R: one prime power for each prime at a time
        layers = []
        while R:
            used = {}; keep = []
            for x in R:
                if x[0] in used: keep.append(x)
                else: used[x[0]] = x
            layers.append(list(used.values())); R = keep
        base = C                       # a cyclic group, then layers of order prime to h; the first layer is glued to C only if C is trivial
        def crt(block, val): return {x: val % x[1] for x in block}
        d = prod(x[1] for x in base); g = gcd(d, h); l = -(-(d - g) // h)
        A = []
        if l > 0:
            a = next(a for a in range(d) if (h * a - g) % d == 0); A = [crt(base, a + i) for i in range(l)]
        size = d; known = list(base)
        for lay in layers:
            d = prod(x[1] for x in lay); l = -(-(d - 1) // h)
            full = [dict(zip(known, v)) for v in product(*[range(x[1]) for x in known])]
            if (d - 1) % h: a = next(a for a in range(d) if (h * a - 1) % d == 0); I = range(a, a + l); B = []
            else: I = range(1, l + 1); B = [{**crt(lay, 0), **y} for y in A]
            A = B + [{**crt(lay, i), **y} for i in I for y in full]; known += lay; size *= d
        full = list(product(*[range(x[1]) for x in kill])); out = []
        for y in A:
            for z in full:
                v = {**y, **dict(zip(kill, z))}; e = []
                for i, m in enumerate(q):
                    e.append(next(r for r in range(m) if all(r % x[1] == v[x] for x in parts if x[2] == i)))
                out.append(tuple(e))
        return out
    c = 0
    for n in range(2, N + 1):
        for T in groups(n):
            if len(T) == 1: continue
            G = Group(T)
            for h in range(2, H + 1):
                if not sylow_ok(T, h): continue
                best = 0
                for q in quotients(T):
                    S = zero_set(tuple(m for m in q if m > 1), h); o = prod(q); N_ = prod(gcd(m, h) for m in q)
                    assert len(set(S)) == len(S) >= -(-(o - N_) // h), (T, h, q, len(S))
                    Q = Group(tuple(m for m in q if m > 1)); mask = sum(1 << Q.ix[s] for s in S); assert not Q.hfold(mask, h) & 1 or not S, (T, h, q)
                    best = max(best, len(S) * (n // o))
                w = max(-(-(prod(q) - prod(gcd(m, h) for m in q)) // h) * (n // prod(q)) for q in quotients(T)); assert best == w, (T, h, best, w); c += 1
    print(f'construction: {c} pairs (G,h), G noncyclic of order <= {N}, h <= {H}, Sylow condition: the set built in the proof misses 0 and has W_0 elements')

if __name__ == '__main__':
    t0 = time.time()
    part_cyclic(36); print(' ', round(time.time() - t0, 1), 's', flush=True)
    part_three(3000); part_signed(24); part_exceptions(200); print(' ', round(time.time() - t0, 1), 's', flush=True)
    part_construction(48, 12); print(' ', round(time.time() - t0, 1), 's', flush=True)
    part_small(20, 10); print('MISSING PASSED', round(time.time() - t0, 1), 's')
