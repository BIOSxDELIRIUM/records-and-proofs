"""Checks for the note "Four out of fourteen" (signed sums of distinct residues). Python 3.9+, standard library only, about a minute.
A set of k residues is dissociated if its 2^k subset sums are different; dim(Z_n,m) is the smallest dimension (size of a largest dissociated subset) of an m-set."""
import time
from itertools import combinations, product
from math import gcd

def rot(S, k, n):
    k %= n; return (S << k | S >> (n - k)) & ((1 << n) - 1) if k else S

def dimensions(n):
    """[dim(Z_n,m) for m = 1..n], exhaustive over all subsets"""
    f = bytearray(1 << n); dis = []
    def go(i, mask, sums, k):
        f[mask] = k
        for x in range(i, n):
            r = rot(sums, x, n)
            if not r & sums: go(x + 1, mask | 1 << x, r | sums, k + 1)
    go(1, 0, 1, 0)
    for b in range(n):                                   # f[mask] = largest dissociated subset of mask
        for m in range(1 << b, 1 << n, 1 << (b + 1)):
            lo = f[m - (1 << b):m]; hi = f[m:m + (1 << b)]; f[m:m + (1 << b)] = bytes(map(max, lo, hi))
    best = [99] * (n + 1)
    for m in range(1 << n):
        c = bin(m).count('1')
        if f[m] < best[c]: best[c] = f[m]
    return best[1:]

def part_dimension():
    for n in range(2, 20):
        d = dimensions(n); bad = [m for m in range(1, n + 1) if d[m - 1] != m.bit_length() - 1]
        assert bad == ([14, 15] if n in (17, 19) else []), (n, bad)
        if n == 17: assert d == [0] + [1] * 2 + [2] * 4 + [3] * 6 + [4] * 4, d
    print('Theorem 1: table for n = 17; dim(Z_n,m) = [log2 m] for all n <= 19 and m <= n except n = 17, 19 and m = 14, 15 (all subsets)')

def order2(N):
    i, x = 1, 2 % N
    while x not in (1, N - 1): x = 2 * x % N; i += 1
    return i

def phi(N): return sum(gcd(a, N) == 1 for a in range(1, N))

def part_families():
    for k in range(2, 6):                                # the cited theorem, independently for small k
        for N in (2 ** k + 1, 2 ** k + 3):
            found = set()
            def go(i, A, sums):
                if len(A) == k: found.add(frozenset(A)); return
                for x in range(i, N):
                    r = rot(sums, x, N)
                    if not r & sums: go(x + 1, A + [x], r | sums)
            go(1, [], 1)
            fam = {frozenset(e * l * 2 ** i % N for i, e in enumerate(s)) for l in range(1, N) if gcd(l, N) == 1 for s in product((1, -1), repeat=k)}
            assert found == fam, (k, N)
    for k in range(4, 17):                               # the threshold: the conjecture fails at m = 2^k - 1
        for N in (2 ** k + 1, 2 ** k + 3):
            d = order2(N); f = phi(N); assert f % (2 * d) == 0; b = f // (2 * d) * -(-d // k)
            assert 2 ** k - 1 > N - 2 * b and (d == k if N == 2 ** k + 1 else d > 2 * k)
    for N, k in ((17, 4), (19, 4), (9, 3), (11, 3), (5, 2), (7, 2)):
        d = order2(N); b = phi(N) // (2 * d) * -(-d // k); dm = dimensions(N)
        assert all((dm[m - 1] == k) == (m > N - 2 * b) for m in range(1, N + 1)), (N, dm)
    print('Theorem 2: dissociated k-sets for k <= 5 are the listed ones; threshold exact for N = 5, 7, 9, 11, 17, 19; d, b and m = 2^k - 1 for 4 <= k <= 16')

def part_three():
    """Theorem 3: no zero among +-a+-b+-c with three different elements of A, A in Z_p"""
    def ok(A, p): return all((a + e * b + f * c) % p for a, b, c in combinations(A, 3) for e in (1, -1) for f in (1, -1))
    def largest(p):
        best = 0
        def go(A, forb, cand):
            nonlocal best
            best = max(best, len(A))
            for i, x in enumerate(cand):
                if len(A) + len(cand) - i <= best: return
                F = forb | {s % p for a in A for s in (a + x, a - x, x - a, -a - x)}
                go(A + [x], F, [y for y in cand[i + 1:] if y not in F])
        go([], set(), list(range(p))); return best
    primes = [p for p in range(2, 400) if all(p % q for q in range(2, int(p ** .5) + 1))]
    for p in primes:
        if p <= 31: assert largest(p) == (2 if p < 5 else 3 if p == 5 else -(-p // 3)), p
        if p >= 7:
            k = (p + 1) // 6; A = list(range(2 * k, 4 * k)) if p % 6 == 5 else list(range(2 * k, 4 * k + 1))
            assert len(A) == -(-p // 3) and ok(A, p), p
    print('Theorem 3: exhaustive for primes p <= 31, the sets of the proof tested for all primes 7 <= p < 400')

def part_four(M):
    """Theorem 4 for n = 2N, N <= M (this is part of the proof): every set of max(N,h)+1 residues has a zero signed sum of h different elements"""
    c = 0
    for N in range(1, M + 1):
        n = 2 * N; rots = [[(x, n - x) for x in range(n)]]
        for h in range(1, n):
            if h % 2 == 0 or h < N - 1: continue
            t = n - 1 if h == 1 else max(N, h); full = (1 << n) - 1
            low = list(range(1, n, 2)) if h <= N else next(list(range(h - 1)) + [y] for y in (h - 1, h) if (h * (h - 1) // 2 + y - h + 1) % 2)
            if h > 1: assert len(set(low)) == t and (h > t or sum(low) % 2 == 1 or h <= N)
            # exhaustive: depth-first over increasing sets; S[j] = signed sums of j different chosen elements
            size = t + 1; cnt = 0
            def go(i, a, S):
                nonlocal cnt
                if S[h] & 1: return True                 # a zero sum: all larger sets have it too
                if a == size: return False
                for x in range(i, n - (size - a) + 1):
                    R = S[:]; up = min(a + 1, h)
                    for j in range(up, 0, -1):
                        s = S[j - 1]
                        if x: R[j] |= ((s << x | s >> (n - x)) | (s << (n - x) | s >> x)) & full
                        else: R[j] |= s
                    cnt += 1
                    if not go(x + 1, a + 1, R): return False
                return True
            assert size > n or go(0, 0, [1] + [0] * h), (n, h); c += 1
    print(f'Theorem 4: exhaustive proof for n = 2N, N <= {M} ({c} pairs (n,h))')

if __name__ == '__main__':
    t0 = time.time()
    for f, a in ((part_dimension, ()), (part_families, ()), (part_three, ()), (part_four, (11,))): f(*a); print('  ', round(time.time() - t0, 1), 's', flush=True)
    print('DISTINCT PASSED')
