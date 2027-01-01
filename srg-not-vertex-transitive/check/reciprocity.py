"""Checks for the note "A reciprocity law for automorphisms of strongly regular graphs".
Exact integer arithmetic, standard library only.  python3 reciprocity.py"""
from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, gcd
import os, sys, time

# ---------------------------------------------------------------- arithmetic
def primes(n):
    n = abs(n); out = []; p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    return out + ([n] if n > 1 else [])

def val(n, p):
    c = 0
    while n % p == 0: n //= p; c += 1
    return c

def order(q, p):
    x = q % p; n = 1
    while x != 1: x = x * q % p; n += 1
    return n

def legendre(a, p):
    a %= p
    return 0 if a == 0 else (1 if pow(a, (p - 1) // 2, p) == 1 else -1)

def eigen(v, k, l, m):
    """(r, s, f, g) for integral eigenvalues, else None"""
    D = (l - m) ** 2 + 4 * (k - m); q = isqrt(D)
    if q * q != D or q == 0: return None
    r, s = ((l - m) + q) // 2, ((l - m) - q) // 2
    num = -k - s * (v - 1)
    if num % (r - s): return None
    f = num // (r - s); g = v - 1 - f
    return (r, s, f, g) if f > 0 and g > 0 else None

# ---------------------------------------------------------------- Theorem 1 on parameters
def v_theta(par, th, p):
    v, k, l, m = par; r, s, f, g = eigen(*par); x = 1
    for q in primes(v):
        if q != p and (r - s) % q and (k - th) % q == 0: x *= q ** val(v, q)
    return x

def theorem1(par, p):
    """None: says nothing.  True: condition holds.  False: no fixed-point-free automorphism of order p."""
    v, k, l, m = par; r, s, f, g = eigen(*par); d = r - s
    if p == 2 or v % p or d % p == 0: return None
    assert ((k - r) % p == 0) != ((k - s) % p == 0)
    th = s if (k - r) % p == 0 else r
    assert (g if th == s else f) % p == 0
    if any(order(q, p) % 2 == 0 for q in primes(d)): return None
    return legendre(v_theta(par, th, p), p) == 1

def forced_free(par, p):
    """p > max(lambda, mu), mu >= 2, and no regular graph with the same lambda, mu can be the fixed graph (Corollary 3)"""
    v, k, l, m = par
    if m < 2 or p <= max(l, m): return False
    for h in range(k % p, k, p):
        if h and h < l + 1: continue
        if h * (h - l - 1) % m == 0:
            n = 1 + h + h * (h - l - 1) // m
            if n < v and (v - n) % p == 0: return False
    return True

# ---------------------------------------------------------------- linear algebra over Q and F_p
def det(M):
    """fraction-free determinant of an integer matrix"""
    M = [list(r) for r in M]; n = len(M); sign = 1; prev = 1
    for i in range(n - 1):
        if M[i][i] == 0:
            t = next((t for t in range(i + 1, n) if M[t][i]), None)
            if t is None: return 0
            M[i], M[t] = M[t], M[i]; sign = -sign
        a = M[i][i]; R = M[i]
        for t in range(i + 1, n):
            b = M[t][i]; T = M[t]
            M[t] = [0] * (i + 1) + [(a * T[c] - b * R[c]) // prev for c in range(i + 1, n)]
        prev = a
    return sign * M[-1][-1] if n else 1

def det_mod(M, p):
    M = [[x % p for x in r] for r in M]; n = len(M); d = 1
    for i in range(n):
        t = next((t for t in range(i, n) if M[t][i]), None)
        if t is None: return 0
        if t != i: M[i], M[t] = M[t], M[i]; d = -d
        d = d * M[i][i] % p; x = pow(M[i][i], -1, p)
        for t in range(i + 1, n):
            f = M[t][i] * x % p
            if f: M[t] = [(a - f * b) % p for a, b in zip(M[t], M[i])]
    return d % p

def basis_mod(rows, p):
    """a subset of the rows that is a basis of their span over F_p"""
    E = []; out = []
    for row in rows:
        x = [a % p for a in row]
        for c, e in E:
            if x[c]: f = x[c]; x = [(a - f * b) % p for a, b in zip(x, e)]
        c = next((i for i, a in enumerate(x) if a), None)
        if c is not None:
            y = pow(x[c], -1, p); E.append((c, [a * y % p for a in x])); out.append(row)
    return out

# ---------------------------------------------------------------- the law on a real graph with a real automorphism
def check_graph(name, adj, sigma, p):
    """adj: list of neighbour sets; sigma: list. Tests every step of Theorem 2 for each admissible eigenvalue."""
    v = len(adj); k = len(adj[0])
    assert all(len(a) == k for a in adj)
    x, y = next((x, y) for x in range(v) for y in adj[x]); l = len(adj[x] & adj[y])
    x, y = next((x, y) for x in range(v) for y in range(v) if y != x and y not in adj[x]); m = len(adj[x] & adj[y])
    for a in range(v):
        for b in range(a): assert len(adj[a] & adj[b]) == (l if b in adj[a] else m)
    assert all({sigma[b] for b in adj[a]} == adj[sigma[a]] for a in range(v))
    par = (v, k, l, m); r, s, f, g = eigen(*par); d = r - s
    if d % p == 0: return []
    orb = []; seen = set()
    for a in range(v):
        if a not in seen:
            o = [a]; b = sigma[a]
            while b != a: o.append(b); b = sigma[b]
            assert len(o) in (1, p); seen |= set(o); orb.append(o)
    fix = [o[0] for o in orb if len(o) == 1]; long_ = [o for o in orb if len(o) == p]; n = len(orb); out = []
    for th in (r, s):
        ot = r + s - th
        if v % p == 0 and (k - th) % p == 0: continue            # projection not integral at p
        # columns of (A - ot)(vector) + multiple of j: integral multiples of the projections to V_theta
        def proj(x):                                              # v*(A-ot)x - (k-ot)(x.j)j , x a dict
            y = [0] * v; t = sum(x.values())
            for a, c in x.items():
                for b in adj[a]: y[b] += c
                y[a] -= ot * c
            return [v * c - (k - ot) * t for c in y]
        # fixed lattice
        F = [proj({a: 1 for a in o}) for o in orb]
        ch = []                                                   # choose independent ones among F
        R = []
        for w in F:
            z = [Q(w[o[0]]) for o in orb]
            for c, e in R:
                if z[c]: q = z[c]; z = [a - q * b for a, b in zip(z, e)]
            c = next((i for i, a in enumerate(z) if a), None)
            if c is not None: R.append((c, [a / z[c] for a in z])); ch.append(w)
        u0 = len(ch)
        DG = det([[sum(a * b for a, b in zip(x, y)) for y in ch] for x in ch]); assert DG > 0
        # fixed graph over F_p
        c0 = (k - ot) * pow(v, -1, p) if v % p else ((k - ot) // v if (k - ot) % v == 0 else Q(k - ot, v))
        if isinstance(c0, Q): c0 = c0.numerator * pow(c0.denominator, -1, p)
        P = [[((1 if b in adj[a] else 0) - (ot if a == b else 0) - c0) % p for b in fix] for a in fix]
        Fb = basis_mod(P, p) if fix else []; e = len(Fb)
        alpha = legendre(det_mod([[sum(a * b for a, b in zip(x, y)) for y in Fb] for x in Fb], p), p) if e else 1
        assert alpha != 0
        mult = f if th == r else g; u = u0 - e; assert mult == u0 + (p - 1) * u, (name, mult, u0, e, u)
        assert val(DG, p) % 2 == u % 2
        for q in primes(DG):
            if q != p and d % q: assert val(DG, q) % 2 == (val(v, q) if (k - th) % q == 0 else 0) % 2, (name, q)
        for q in primes(v):
            if q != p and d % q and (k - th) % q == 0: assert val(DG, q) % 2 == val(v, q) % 2
        beta = legendre(DG // p ** val(DG, p), p) * alpha
        # the part on which sigma has no fixed vectors: a basis x_i, sigma x_i, ..., sigma^(p-2) x_i
        pinv = [0] * v
        for a in range(v): pinv[sigma[a]] = a
        ap = lambda w: [w[pinv[a]] for a in range(v)]
        X = []; E = []
        for o in long_:
            if len(X) == u: break
            w = proj({o[0]: 1, o[1]: -1}); W = [w]
            for _ in range(p - 2): W.append(ap(W[-1]))
            t = gcd(*w); W = [[a // t for a in z] for z in W]
            M = 2 ** 61 - 1; E1 = list(E); ok = True              # independence modulo a large prime
            for z in W:
                z = [a % M for a in z]
                for c, e1 in E1:
                    if z[c]: q = z[c]; z = [(a - q * b) % M for a, b in zip(z, e1)]
                c = next((i for i, a in enumerate(z) if a), None)
                if c is None: ok = False; break
                y = pow(z[c], -1, M); E1.append((c, [a * y % M for a in z]))
            if ok: E = E1; X += [W]
        assert len(X) == u, (name, len(X), u)
        B = [z for W in X for z in W]
        DH = det([[sum(a * b for a, b in zip(x, y)) for y in B] for x in B]) if B else 1
        sign = 1
        for q in primes(d):
            n_ = order(q, p)
            if n_ % 2 == 0:                                       # the places over q do not split; residue degree n_/2
                w = val(DH, q); assert w % 2 == 0 and (w // 2) % (n_ // 2) == 0
                if (w // 2) // (n_ // 2) % 2: sign = -sign
        for q in (2, 3, 5, 7, 11, 13):
            if q != p and d % q and order(q, p) % 2 == 0: assert val(DH, q) // 2 // (order(q, p) // 2) % 2 == 0
        assert sign == beta, ('reciprocity fails', name, th, sign, beta)
        rigid = all(order(q, p) % 2 for q in primes(d))
        if rigid: assert legendre(v_theta(par, th, p), p) == alpha
        out.append((th, rigid, alpha))
    return out

def graph(V, rel):
    V = list(V); return V, [{j for j in range(len(V)) if j != i and rel(V[i], V[j])} for i in range(len(V))]

def perm(V, f):
    ix = {x: i for i, x in enumerate(V)}; return [ix[f(x)] for x in V]

def graphs():
    for n in range(5, 12):                                        # triangular graphs, cycles on the n points
        V, A = graph(combinations(range(n), 2), lambda a, b: len(set(a) & set(b)) == 1)
        for p in (3, 5, 7, 11):
            for c in range(1, n // p + 1):
                s = lambda x, p=p, c=c: x if x >= p * c else (x // p) * p + (x + 1) % p
                yield f'T({n}), order {p}, {c} cycles', A, perm(V, lambda e: tuple(sorted(map(s, e)))), p
    for n in (3, 4, 5, 6, 7, 8):                                  # n x n rook graphs
        V, A = graph(product(range(n), repeat=2), lambda a, b: (a[0] == b[0]) != (a[1] == b[1]))
        for p in (3, 5, 7):
            if p <= n and n % p:
                s = lambda x, p=p: x if x >= p else (x + 1) % p
                yield f'L2({n}), order {p} on rows', A, perm(V, lambda e: (s(e[0]), e[1])), p
                yield f'L2({n}), order {p} on both', A, perm(V, lambda e: (s(e[0]), s(e[1]))), p
    # cyclic Steiner triple systems from difference triples: block graphs
    for n, base in ((7, [(0, 1, 3)]), (13, [(0, 1, 4), (0, 2, 7)]), (19, [(0, 1, 8), (0, 2, 5), (0, 4, 13)])):
        D = {(a - b) % n for t in base for a in t for b in t if a != b}; assert len(D) == n - 1
        V, A = graph({tuple(sorted((x + i) % n for x in t)) for t in base for i in range(n)}, lambda a, b: len(set(a) & set(b)) == 1)
        if n > 7: yield f'cyclic STS({n}), order {n}', A, perm(V, lambda e: tuple(sorted((x + 1) % n for x in e))), n
    # Hoffman-Singleton graph: 15 Fano planes and 35 triples, a 7-cycle and a 5-cycle and a 3-cycle
    F0 = frozenset(frozenset((a + i) % 7 for a in (0, 1, 3)) for i in range(7))
    gen = [lambda x: (x + 1) % 7, lambda x: {0: 1, 1: 2, 2: 0}.get(x, x)]
    orb = {F0}; todo = [F0]
    while todo:
        F = todo.pop()
        for g in gen:
            G = frozenset(frozenset(map(g, t)) for t in F)
            if G not in orb: orb.add(G); todo.append(G)
    assert len(orb) == 15
    T = [frozenset(t) for t in combinations(range(7), 3)]; V = sorted(orb, key=lambda F: sorted(map(sorted, F))) + T
    def rel(a, b):
        if len(a) == 7 and len(b) == 7: return False
        if len(a) == 3 and len(b) == 3: return not a & b
        return (b in a) if len(a) == 7 else (a in b)
    _, A = graph(V, rel); act = lambda g: (lambda x: frozenset(map(g, x)) if len(x) == 3 else frozenset(frozenset(map(g, t)) for t in x))
    yield 'Hoffman-Singleton, order 7', A, perm(V, act(gen[0])), 7
    yield 'Hoffman-Singleton, order 3', A, perm(V, act(gen[1])), 3
    yield 'Hoffman-Singleton, order 3, two cycles', A, perm(V, act(lambda x: {0: 1, 1: 2, 2: 0, 3: 4, 4: 5, 5: 3}.get(x, x))), 3
    # symplectic graph on the 63 points of GF(8)^2 over GF(2), order 7 without fixed points
    def mul(a, b):
        r = 0
        for i in range(3):
            if b >> i & 1: r ^= a << i
        for i in (4, 3):
            if r >> i & 1: r ^= 0b1011 << (i - 3)
        return r
    def tr(a):
        b = mul(a, a); c = mul(b, b); return (a ^ b ^ c) & 1
    w = 2; wi = next(x for x in range(1, 8) if mul(w, x) == 1)
    V, A = graph([x for x in product(range(8), repeat=2) if x != (0, 0)], lambda a, b: tr(mul(a[0], b[1]) ^ mul(a[1], b[0])) == 0)
    yield 'Sp(6,2) on 63 points, order 7', A, perm(V, lambda x: (mul(w, x[0]), mul(wi, x[1]))), 7
    # lines of PG(3,2): order 7 and order 5; lines of PG(4,2): order 31
    def singer(n, poly, e):
        N = 2 ** n - 1; pw = [1]
        for _ in range(N - 1):
            x = pw[-1] << 1; pw.append(x ^ poly if x >> n else x)
        lg = {x: i for i, x in enumerate(pw)}
        V, A = graph({frozenset((a, b, a ^ b)) for a in pw for b in pw if a != b}, lambda a, b: len(a & b) == 1)
        return V, A, (lambda t: frozenset(pw[(lg[x] + e) % N] for x in t))
    V, A, s = singer(4, 0b10011, 3); yield 'lines of PG(3,2), order 5', A, perm(V, s), 5
    V, A, s = singer(5, 0b100101, 1); yield 'lines of PG(4,2), order 31', A, perm(V, s), 31
    # 77 blocks of the Witt design S(3,6,22): the multiplier 2 of the quadratic residue code of length 23
    G = sum(1 << i for i in {x * x % 23 for x in range(1, 23)})
    rows = [sum(1 << ((i + t) % 23) for i in range(23) if G >> i & 1) for t in range(23)]; span = []; red = {}
    for x in rows:
        y = x
        while y and y.bit_length() in red: y ^= red[y.bit_length()]
        if y: red[y.bit_length()] = y; span.append(y)
    words = [0]
    for x in span: words += [y ^ x for y in words]
    wt = lambda x: bin(x).count('1')
    if min(wt(x) for x in words if x) != 7: raise AssertionError('not the Golay code')
    ext = [x | (wt(x) % 2) << 23 for x in words]; oct_ = [x for x in ext if wt(x) == 8]; assert len(oct_) == 759
    V, A = graph([frozenset(i for i in range(1, 23) if x >> i & 1) for x in oct_ if x & 1 and x >> 23 & 1], lambda a, b: not a & b)
    yield 'M22 graph on 77 points, order 11', A, perm(V, lambda t: frozenset(2 * i % 23 for i in t)), 11

def main():
    t0 = time.time(); here = os.path.dirname(os.path.abspath(__file__)); cnt = rig = 0
    for name, A, s, p in graphs():
        res = check_graph(name, A, s, p); cnt += len(res); rig += sum(1 for x in res if x[1])
    print(f'ok   both sides of the reciprocity law agree for {cnt} triples (graph, automorphism, eigenvalue), {rig} of them rigid')
    # families that have a fixed-point-free automorphism of order n for every prime n
    def steiner(K, n):
        v = n * (n - 1) // (K * (K - 1)); R = (n - 1) // (K - 1)
        return (v, K * (R - 1), R - 2 + (K - 1) ** 2, K * K)
    N = 30000; sv = bytearray([1]) * (N + 1)
    for i in range(2, isqrt(N) + 1):
        if sv[i]: sv[i * i::i] = bytearray(len(sv[i * i::i]))
    for K, nm in ((2, 'triangular graphs T(n)'), (3, 'cyclic Steiner triple systems')):
        R = [theorem1(steiner(K, n), n) for n in range(11, N) if sv[n] and (K == 2 or n % 6 == 1)]
        assert not R.count(False); print(f'ok   {nm}, n < {N} prime: {R.count(True)} rigid cases, no violation')
    # open parameter sets
    rows = [tuple(map(int, x.split()[:4])) for x in open(os.path.join(here, '..', 'data', 'open_sets.txt')) if x[0].isdigit()]
    hit = [(par, p) for par in rows for p in primes(par[0]) if theorem1(par, p) is False]
    want = [tuple(map(int, x.split()[:5])) for x in open(os.path.join(here, '..', 'data', 'excluded.txt')) if x[0].isdigit()]
    assert sorted(a + (p,) for a, p in hit) == sorted(want)
    vt = [x for x in hit if x[1] ** 2 > x[0][0]]
    fr = [x for x in hit if forced_free(*x)]
    print(f'ok   {len(rows)} open sets: {len(hit)} pairs (set, prime) excluded, {len({a for a, p in hit})} sets;')
    print(f'     in {len(vt)} cases p^2 > v (no vertex-transitive graph), in {len(fr)} cases no automorphism of order p at all')
    marks = {tuple(map(int, x.split()[:5])): x.split()[5] if len(x.split()) > 5 else '-' for x in open(os.path.join(here, '..', 'data', 'excluded.txt')) if x[0].isdigit()}
    for a, p in hit:
        t = ('T' if p * p > a[0] else '') + ('A' if forced_free(a, p) else ''); assert marks[a + (p,)].replace('K', '').replace('D', '').replace('M', '').strip('-') == t
    print('RECIPROCITY PASSED (%.0f s)' % (time.time() - t0))

if __name__ == '__main__': main()
