"""The six pairs (G,h) with |G| <= 200 where the bound of Theorem 1 is not reached: exact values for t = 0.

  Z_8 x Z_8,  h=4: 10 (bound 12)     Z_2 x Z_8 x Z_8, h=4: 20 (bound 24)     Z_8 x Z_16, h=4: 26 (bound 28)
  Z_9 x Z_9,  h=3: 22 (bound 24)     Z_9 x Z_9,       h=6: 10 (bound 12)     Z_9 x Z_18, h=6: 20 (bound 24)

If hE = 0, the maximum for E x G is |E| times the maximum for G, so Z_2 x Z_8 x Z_8 and Z_9 x Z_18 = Z_2 x Z_9 x Z_9 follow from the others.
Z_8 x Z_16 also follows from Z_8 x Z_8 by Proposition 5; here it is searched independently.
Python 3.9+, standard library only, exhaustive, about half a minute."""
import sys, time
from itertools import combinations, product

def misses_zero(A, T, h):
    """0 is not a sum of h elements of A, by definition"""
    S = {tuple(0 for _ in T)}
    for _ in range(h): S = {tuple((x + y) % m for x, y, m in zip(s, a, T)) for s in S for a in A}
    return tuple(0 for _ in T) not in S

def lower():
    E = {((8, 8), 4, 10): [(1, y) for y in range(8)] + [(0, 1), (2, 1)],
         ((8, 16), 4, 26): [(x, y) for x in range(8) for y in (1, 2, 3)] + [(1, 0), (1, 4)],
         ((9, 9), 3, 22): [(x, y) for x in (1, 2) for y in range(9)] + [(x, y) for x in (0, 3) for y in (1, 2)],
         ((9, 9), 6, 10): [(2, y) for y in range(9)] + [(3, 1)]}
    for (T, h, k), A in E.items(): assert len(set(A)) == k and misses_zero(A, T, h), (T, h)
    for (T, h, k) in (((8, 8), 4, 10), ((9, 9), 6, 10)):
        B = [(e,) + a for e in (0, 1) for a in E[T, h, k]]; assert len(set(B)) == 2 * k and misses_zero(B, (2,) + T, h)
    print('examples of 10, 26, 22, 10 and, with the extra factor Z_2, 20 and 20 elements: no sum is zero')
    for a in range(2, 5):                                      # Corollary 6
        k = 3 ** (a - 1); A = [(x, y) for x in range(9) for y in range(1, k)] + [(x, y) for x in (1, 2) for y in (0, k)]
        assert len(set(A)) == 3 ** (a + 1) - 5 and misses_zero(A, (9, 3 * k), 3)
    for a in range(3, 7):
        k = 2 ** (a - 2); A = [(x, y) for x in range(8) for y in range(1, k)] + [(1, 0), (1, k)]
        assert len(set(A)) == 2 ** (a + 1) - 6 and misses_zero(A, (8, 4 * k), 4)
    print('Corollary 6: the sets in Z_9 x Z_(3^a), a = 2..4, and Z_8 x Z_(2^a), a = 3..6, have 3^(a+1)-5 and 2^(a+1)-6 elements, no sum is zero')

def two_group(m, M, top):
    """G = Z_m x Z_M with 8 | m, M and h = 4: no A with more than top elements.
    a = v + 2b, v in {0,1}^2, b in H = Z_{m/2} x Z_{M/2}. A sum of four elements is zero iff the v add up to an even vector 2w and w + (sum of b) = 0 in H.
    Theorem 1 bounds the layers: with e the maximum for 0 in H, the layer v = 0 has at most e elements and the other three at most |H|/4."""
    H = list(product(range(m // 2), range(M // 2))); ix = {b: i for i, b in enumerate(H)}; n = len(H); cap = n // 4
    add = [[ix[(x[0] + y[0]) % (m // 2), (x[1] + y[1]) % (M // 2)] for y in H] for x in H]
    def sh(S, x):
        r = 0
        while S: l = S & -S; r |= 1 << add[l.bit_length() - 1][x]; S ^= l
        return r
    def plus(S, R):
        r = 0
        while R: l = R & -R; r |= sh(S, l.bit_length() - 1); R ^= l
        return r
    def target(*vs): return ix[-(sum(v[0] for v in vs) // 2) % (m // 2), -(sum(v[1] for v in vs) // 2) % (M // 2)]
    def layer(v, k):
        """all doubles 2B of k-sets B with no zero sum of type (v,v,v,v)"""
        t = target(v, v, v, v); out = set(); cnt = 0
        def go(i, a, L):
            nonlocal cnt
            if a == k: out.add(L[2]); cnt += 1; return
            for x in range(i, n):
                if a + n - x < k: return
                N = [1]
                for j in range(1, 5): N.append(L[j] | sh(N[j - 1], x))
                if not N[4] >> t & 1: go(x + 1, a + 1, N)
        go(0, 0, [1, 0, 0, 0, 0]); return out, cnt
    # the largest layer for v = 0, exhaustively
    e = 0
    while layer((0, 0), e + 1)[1]: e += 1
    V = [(0, 1), (1, 0), (1, 1)]; D = {}
    for v in V:
        assert layer(v, cap + 1)[1] == 0
        for k in range(cap + 1): D[v, k] = None
    need = top + 1 - e; cases = [s for s in product(range(cap + 1), repeat=3) if sum(s) == need]
    for s in cases:                                            # removing elements shows that total = need is enough
        L = [layer(v, k)[0] if D[v, k] is None else D[v, k] for v, k in zip(V, s)]
        for v, k, l in zip(V, s, L): D[v, k] = l
        ok = lambda i, j, x, y: not plus(x, y) >> target(V[i], V[i], V[j], V[j]) & 1
        for x in L[0]:
            Y = [y for y in L[1] if ok(0, 1, x, y)]; Z = [z for z in L[2] if ok(0, 2, x, z)] if Y else []
            assert not any(ok(1, 2, y, z) for y in Y for z in Z), (m, M, s)
    print(f'Z_{m} x Z_{M}, h=4: layers of sizes at most {e}, {cap}, {cap}, {cap}; the cases {cases} are impossible, so the maximum is {top}')

def nine_three():
    """Z_9 x Z_9, h = 3: no A with 23 elements. 3a = 0 on 3G, so A avoids 3G; a = v + 3g, v in {0,1,2}^2 nonzero, g in Z_3^2.
    Three elements add up to zero iff their v add up to 3w and w + (sum of g) = 0 in Z_3^2; this needs equal v or three different v on a line.
    By Theorem 1 each of the eight layers has at most 3 elements, so 23 elements mean seven layers of 3 and one of 2 (or 24, then drop one);
    GL_2(Z_9) moves the exceptional layer to v = (0,1)."""
    Z = [(a, b) for a in range(3) for b in range(3)]; V = [v for v in Z if v != (0, 0)]
    def good(vs, Ss):
        s = (sum(v[0] for v in vs) // 3, sum(v[1] for v in vs) // 3)
        return all((s[0] + a[0] + b[0] + c[0]) % 3 or (s[1] + a[1] + b[1] + c[1]) % 3 for a in Ss[0] for b in Ss[1] for c in Ss[2])
    size = {v: 3 for v in V}; size[0, 1] = 2
    for v in V: assert not any(good((v, v, v), (S, S, S)) for S in combinations(Z, 4))
    C = {v: [S for S in combinations(Z, size[v]) if good((v, v, v), (S, S, S))] for v in V}
    lines = [l for l in combinations(V, 3) if sum(v[0] for v in l) % 3 == 0 and sum(v[1] for v in l) % 3 == 0]
    order = [v for v in V if size[v] == 3] + [(0, 1)]; memo = {}
    def g(l, Ss):
        k = (l, Ss)
        if k not in memo: memo[k] = good(l, Ss)
        return memo[k]
    nodes = 0
    def go(i, cur):
        nonlocal nodes
        nodes += 1
        if i == len(order): return True
        v = order[i]; ls = [l for l in lines if v in l and all(x in cur or x == v for x in l)]
        for S in C[v]:
            cur[v] = S
            if all(g(l, tuple(cur[x] for x in l)) for l in ls) and go(i + 1, cur): return True
            del cur[v]
        return False
    assert not go(0, {}); print(f'Z_9 x Z_9, h=3: 23 elements are impossible ({nodes} nodes), so the maximum is 22')

def nine_six():
    """Z_9 x Z_9, h = 6: no A with 11 elements. 6a = 0 on 3G, so all elements of A have order 9 and GL_2(Z_9) moves one of them to (1,0)."""
    n = 81; add = [[((a // 9 + b // 9) % 9) * 9 + (a % 9 + b % 9) % 9 for b in range(n)] for a in range(n)]; memo = {}
    def sh(S, x):
        k = (S, x)
        if k in memo: return memo[k]
        r = 0; a = add[x]
        while S: l = S & -S; r |= 1 << a[l.bit_length() - 1]; S ^= l
        if len(memo) < 500000: memo[k] = r
        return r
    def ext(L, x):
        N = [1]
        for j in range(1, 7): N.append(L[j] | sh(N[j - 1], x))
        return N
    nodes = 0
    def go(a, L, C):
        nonlocal nodes
        nodes += 1
        if a >= 11: return True
        for k, x in enumerate(C):
            if a + len(C) - k < 11: return False
            N = ext(L, x); C2 = [y for y in C[k + 1:] if not ext(N, y)[6] & 1]
            if go(a + 1, N, C2): return True
        return False
    L = ext([1, 0, 0, 0, 0, 0, 0], 9); C = [y for y in range(n) if y != 9 and not ext(L, y)[6] & 1]
    assert not go(1, L, C); print(f'Z_9 x Z_9, h=6: 11 elements are impossible ({nodes} nodes), so the maximum is 10')

if __name__ == '__main__':
    t0 = time.time(); lower()
    for f, a in ((two_group, (8, 8, 10)), (two_group, (8, 16, 26)), (nine_six, ()), (nine_three, ())): f(*a); print(' ', round(time.time() - t0, 1), 's', flush=True)
    print('EXCEPTIONS PASSED')
