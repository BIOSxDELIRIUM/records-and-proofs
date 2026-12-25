#!/usr/bin/env python3
"""Verification of every computed claim on the page README.md next to this file.

One of two separately written programs (the other is not included):
  * the Singer set is built from the TRACE: L = F_{p^m}, m = 3e, q = p^e, omega primitive,
    D = { i in [0,v) : Tr_{L/F_q}(omega^i) = 0 }, the trace computed as I + Fr + Fr^2
    with Fr the F_p-matrix of y -> y^q;
  * sumsets are computed with Python sets of residues.

Part A  planar difference set check for each q.
Part B  claims about 3D*, 4D* over all translates D-p (p in D), and the triple counts
        N3(g) = #{(a,b,c) in D^3 : a+b+c = g}; the Hasse test is exact: (N3-q-1)^2 <= 4q.
Part C  the reduction used in the proof, for small q, directly in the field:
        C1  the (2,2)-form Phi_g has coefficients in F_q and its number of zeros on
            P^1(F_q) x P^1(F_q) equals N3(g), for every g;
        C2  polynomial identities of the proof (expansion of F, change of variables);
        C3  brute force over small fields: a (1,1)x(1,1) factorisation of
            F = t^2s^2+t^2s+ts^2+(1+A+B)ts+At+As+A exists only for A = B = 1, and no
            fibre t = const or s = const lies on the curve.
Part E  the witness certificate points/cert_4fold.json for q = 5, 7, 8, 9, 11.
Usage: python3 verify.py [QMAX]   (default 64; a few seconds to a minute)
"""
import sys, math, itertools

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

# ---------------------------------------------------------------- polynomials over F_p
def pmulmod(a, b, P, p):
    """a, b: coefficient lists (low->high) of degree < m; P monic degree m."""
    m = len(P) - 1
    r = [0] * (2 * m)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] = (r[i + j] + x * y) % p
    for k in range(2 * m - 1, m - 1, -1):
        c = r[k]
        if c:
            for i in range(m + 1):
                r[k - m + i] = (r[k - m + i] - c * P[i]) % p
    return r[:m]

def ppowmod(a, n, P, p):
    m = len(P) - 1
    r = [1] + [0] * (m - 1)
    while n:
        if n & 1: r = pmulmod(r, a, P, p)
        a = pmulmod(a, a, P, p); n >>= 1
    return r

def pgcd(a, b, p):
    def trim(x):
        x = x[:]
        while x and x[-1] == 0: x.pop()
        return x
    a, b = trim(a), trim(b)
    while b:
        inv = pow(b[-1], p - 2, p)
        while len(a) >= len(b) and a:
            c = a[-1] * inv % p
            sh = len(a) - len(b)
            for i in range(len(b)):
                a[sh + i] = (a[sh + i] - c * b[i]) % p
            a = trim(a)
        a, b = b, a
    return a

def prime_factors(n):
    f, d = [], 2
    while d * d <= n:
        if n % d == 0:
            f.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: f.append(n)
    return f

def rabin_irreducible(P, p):
    m = len(P) - 1
    x = [0, 1] + [0] * (m - 2) if m >= 2 else [0]
    def xpow_pk(k):  # x^(p^k) mod P
        r = x[:]
        for _ in range(k):
            r = ppowmod(r, p, P, p)
        return r
    if xpow_pk(m) != (x + [0] * m)[:m]:
        return False
    for r in prime_factors(m):
        h = xpow_pk(m // r)
        h = h[:] + [0] * (m - len(h))
        h[1] = (h[1] - 1) % p
        g = pgcd(P[:], h, p)
        if len(g) > 1:
            return False
    return True

def find_field(p, m):
    """monic irreducible P of degree m over F_p and a primitive element omega (as list)."""
    N = p ** m - 1
    pf = prime_factors(N)
    one = [1] + [0] * (m - 1)
    for tail in itertools.product(range(p), repeat=m):
        if tail[0] == 0: continue
        P = list(tail) + [1]
        if not rabin_irreducible(P, p): continue
        for n in range(p, p ** m):          # non-constant elements, base-p digits
            om, t = [], n
            for _ in range(m):
                om.append(t % p); t //= p
            if all(ppowmod(om, N // r, P, p) != one for r in pf):
                return P, om
    raise RuntimeError('no field found')

def prime_power(q):
    for p in range(2, q + 1):
        if q % p == 0:
            e, t = 0, q
            while t % p == 0: t //= p; e += 1
            return (p, e) if t == 1 else None
    return None

# ---------------------------------------------------------------- Part A: Singer set via trace
def singer_by_trace(q):
    p, e = prime_power(q)
    m = 3 * e
    P, om = find_field(p, m)
    # Frobenius y -> y^q as an F_p-matrix: column j = (x^j)^q
    cols = []
    for j in range(m):
        xj = [0] * m; xj[j] = 1
        cols.append(ppowmod(xj, q, P, p))
    def frob(y):
        r = [0] * m
        for j, c in enumerate(y):
            if c:
                col = cols[j]
                for i in range(m):
                    r[i] = (r[i] + c * col[i]) % p
        return r
    v = q * q + q + 1
    D = []
    y = [1] + [0] * (m - 1)
    for i in range(v):
        y1 = frob(y); y2 = frob(y1)
        tr = [(a + b + c) % p for a, b, c in zip(y, y1, y2)]
        if not any(tr): D.append(i)
        y = pmulmod(y, om, P, p)
    return v, D, (p, e, m, P, om, frob)

def is_planar(v, D):
    seen = set()
    for a in D:
        for b in D:
            if a != b:
                d = (a - b) % v
                if d in seen: return False
                seen.add(d)
    return len(seen) == v - 1

# ---------------------------------------------------------------- Part B: sumset claims
def h_fold(S, h, v):
    cur = {0}
    for _ in range(h):
        cur = {(x + s) % v for x in cur for s in S}
    return cur

def claims_for_q(q):
    v, D, _ = singer_by_trace(q)
    assert len(D) == q + 1 and is_planar(v, D), q
    full = set(range(v))
    out = {'q': q, 'v': v, 'D': D, 'all3': True, 'all4': True, 'zero3': True,
           'miss3': {}, 'miss4': {}}
    for p0 in D:
        Ds = [(d - p0) % v for d in D if d != p0]
        S2 = {(a + b) % v for a in Ds for b in Ds}
        S3 = {(x + a) % v for x in S2 for a in Ds}
        S4 = S3 if len(S3) == v else {(x + a) % v for x in S3 for a in Ds}
        if 0 not in S3: out['zero3'] = False
        # punctured triple counts N_p(g), for the inequality (1) of README.md
        cnt2 = {}
        for a_ in Ds:
            for b_ in Ds:
                cnt2[(a_ + b_) % v] = cnt2.get((a_ + b_) % v, 0) + 1
        cnt3 = [0] * v
        for x_, c_ in cnt2.items():
            for a_ in Ds:
                cnt3[(x_ + a_) % v] += c_
        out['minNp'] = min(out.get('minNp', 10 ** 9), min(cnt3))
        if S3 != full:
            out['all3'] = False; out['miss3'][p0] = sorted(full - S3)
        if S4 != full:
            out['all4'] = False; out['miss4'][p0] = sorted(full - S4)
    # triple counts on the full line
    r2 = {}
    for a in D:
        for b in D:
            r2[(a + b) % v] = r2.get((a + b) % v, 0) + 1
    N3 = [0] * v
    for x, c in r2.items():
        for d in D:
            N3[(x + d) % v] += c
    out['N3'] = N3
    out['outside'] = [(g, N3[g]) for g in range(v) if (N3[g] - q - 1) ** 2 > 4 * q]
    return out

# ---------------------------------------------------------------- Part C1: the curve, in the field
def curve_check(q):
    """For every g in L^*/K^*: coefficients of Phi_g lie in K, and #zeros on P^1(K)^2 = N3(g)."""
    v, D, (p, e, m, P, om, frob) = singer_by_trace(q)
    N = p ** m - 1
    # exp / log tables of L
    def key(y): return tuple(y)
    exp = []
    y = [1] + [0] * (m - 1)
    for i in range(N):
        exp.append(tuple(y)); y = pmulmod(y, om, P, p)
    log = {t: i for i, t in enumerate(exp)}
    zero = tuple([0] * m)
    def mul(a, b):
        if a == zero or b == zero: return zero
        return exp[(log[a] + log[b]) % N]
    def add(a, b): return tuple((x + z) % p for x, z in zip(a, b))
    def powq(a, j):  # a^(q^j)
        if a == zero: return zero
        return exp[(log[a] * pow(q, j, N)) % N]
    # K = F_q inside L: 0 and omega^(v*t)
    K = [zero] + [exp[(v * t) % N] for t in range(q - 1)]
    assert all(powq(c, 1) == c for c in K)
    # W = ker Tr: elements y with y + y^q + y^q^2 = 0
    def tr(a): return add(add(a, powq(a, 1)), powq(a, 2))
    W = [exp[i] for i in range(N) if tr(exp[i]) == zero]
    assert len(W) == q * q - 1, (q, len(W))
    w1 = W[0]
    Kw1 = {mul(c, w1) for c in K}
    w2 = next(w for w in W if w not in Kw1)
    # points of P^1(K) and the corresponding points of the line
    P1 = [(K[1], c) for c in K] + [(zero, K[1])]          # (1:c) and (0:1)
    def lin(u): return add(mul(u[0], w1), mul(u[1], w2))
    # log map to Z_v for the triple count
    Dset = set(D)
    assert {log[lin(u)] % v for u in P1} == Dset
    # Phi_g coefficients: Phi_g = sum_j g^{q^j} X_{j+1}X_{j+2}(U) X_{j+1}X_{j+2}(S)
    W1 = [powq(w1, j) for j in range(3)]
    W2 = [powq(w2, j) for j in range(3)]
    def quad(a, b):  # X_a X_b as (coef U0^2, coef U0U1, coef U1^2)
        return (mul(W1[a], W1[b]), add(mul(W1[a], W2[b]), mul(W2[a], W1[b])), mul(W2[a], W2[b]))
    Q = [quad((j + 1) % 3, (j + 2) % 3) for j in range(3)]
    monos = [lambda u: mul(u[0], u[0]), lambda u: mul(u[0], u[1]), lambda u: mul(u[1], u[1])]
    mval = [[f(u) for f in monos] for u in P1]
    # additive triple counts
    r2 = {}
    for a in D:
        for b in D:
            r2[(a + b) % v] = r2.get((a + b) % v, 0) + 1
    N3 = [0] * v
    for x, c in r2.items():
        for d in D:
            N3[(x + d) % v] += c
    bad = 0
    for gl in range(v):
        g = exp[gl]
        gq = [powq(g, j) for j in range(3)]
        C = [[zero] * 3 for _ in range(3)]
        for j in range(3):
            for i1 in range(3):
                for i2 in range(3):
                    C[i1][i2] = add(C[i1][i2], mul(gq[j], mul(Q[j][i1], Q[j][i2])))
        assert all(powq(C[i1][i2], 1) == C[i1][i2] for i1 in range(3) for i2 in range(3)), 'coeff not in K'
        zeros = 0
        for a in range(len(P1)):
            ma = mval[a]
            for b in range(len(P1)):
                mb = mval[b]
                s = zero
                for i1 in range(3):
                    if ma[i1] == zero: continue
                    for i2 in range(3):
                        s = add(s, mul(C[i1][i2], mul(ma[i1], mb[i2])))
                if s == zero: zeros += 1
        if zeros != N3[gl]: bad += 1
    return v, bad

# ---------------------------------------------------------------- Part C2: polynomial identities
def poly_mul(A, B):
    R = {}
    for ka, va in A.items():
        for kb, vb in B.items():
            k = tuple(x + y for x, y in zip(ka, kb))
            R[k] = R.get(k, 0) + va * vb
    return {k: c for k, c in R.items() if c}

def poly_add(*Ps):
    R = {}
    for Pp in Ps:
        for k, c in Pp.items():
            R[k] = R.get(k, 0) + c
    return {k: c for k, c in R.items() if c}

def var(i, n, c=1):
    k = [0] * n; k[i] = 1
    return {tuple(k): c}

def const(c, n): return {tuple([0] * n): c} if c else {}

def identities():
    ok = True
    # variables: t, s, A, B
    n = 4
    t, s, A, B = (var(i, n) for i in range(4))
    one = const(1, n)
    lhs = poly_add(poly_mul(poly_mul(poly_add(one, t), poly_add(one, s)), poly_add(poly_mul(t, s), A)),
                   poly_mul(B, poly_mul(t, s)))
    tt, ss = poly_mul(t, t), poly_mul(s, s)
    rhs = poly_add(poly_mul(tt, ss), poly_mul(tt, s), poly_mul(t, ss),
                   poly_mul(poly_add(one, A, B), poly_mul(t, s)), poly_mul(A, t), poly_mul(A, s), A)
    ok &= (lhs == rhs)
    # change of variables: X0=T0, X1=T1, X2=-(T0+T1); Y likewise; g, gq, gqq symbols
    n = 7
    T0, T1, R0, R1, g, gq, gqq = (var(i, n) for i in range(7))
    m1 = const(-1, n)
    X = [T0, T1, poly_mul(m1, poly_add(T0, T1))]
    Y = [R0, R1, poly_mul(m1, poly_add(R0, R1))]
    def pm(*a):
        r = const(1, n)
        for x in a: r = poly_mul(r, x)
        return r
    lhs = poly_add(pm(g, X[1], X[2], Y[1], Y[2]), pm(gq, X[2], X[0], Y[2], Y[0]), pm(gqq, X[0], X[1], Y[0], Y[1]))
    rhs = poly_add(pm(g, T1, poly_add(T0, T1), R1, poly_add(R0, R1)),
                   pm(gq, T0, poly_add(T0, T1), R0, poly_add(R0, R1)),
                   pm(gqq, T0, T1, R0, R1))
    ok &= (lhs == rhs)
    return ok

# ---------------------------------------------------------------- Part C3: small-field brute force
def small_fields():
    """Yield (name, elements, add, mul, zero, one) for F_2, F_3, F_4, F_5, F_7."""
    for p in (2, 3, 5, 7):
        els = list(range(p))
        yield ('F_%d' % p, els, (lambda a, b, p=p: (a + b) % p), (lambda a, b, p=p: a * b % p), 0, 1)
    # F_4 = F_2[w]/(w^2+w+1): ints 0..3, bit0 = 1, bit1 = w
    def m4(a, b):
        r = 0
        for i in range(2):
            if (b >> i) & 1: r ^= a << i
        if r & 4: r ^= 0b111
        return r
    yield ('F_4', [0, 1, 2, 3], (lambda a, b: a ^ b), m4, 0, 1)

def brute_force_factorisation():
    report = []
    for name, F, ad, mu, z, o in small_fields():
        neg = {a: next(b for b in F if ad(a, b) == z) for a in F}
        def coeffs(A, B):
            # F = t^2s^2 + t^2 s + t s^2 + (1+A+B) ts + A t + A s + A  as dict (i,j)->c
            return {(2, 2): o, (2, 1): o, (1, 2): o, (1, 1): ad(ad(o, A), B),
                    (1, 0): A, (0, 1): A, (0, 0): A, (2, 0): z, (0, 2): z}
        sols = set()
        lin = list(itertools.product(F, repeat=3))
        for A in F:
            if A == z: continue
            for B in F:
                if B == z: continue
                target = coeffs(A, B)
                # (ts + a t + b s + c)(ts + a' t + b' s + c'), all coefficients brute-forced;
                # the cheap coefficient tests come first only to save time
                T = target
                for (a, b, c) in lin:
                    for (a2, b2, c2) in lin:
                        if ad(a, a2) != T[(2, 1)] or mu(a, a2) != T[(2, 0)]: continue
                        if ad(b, b2) != T[(1, 2)] or mu(b, b2) != T[(0, 2)]: continue
                        if mu(c, c2) != T[(0, 0)]: continue
                        if ad(mu(a, c2), mu(a2, c)) != T[(1, 0)]: continue
                        if ad(mu(b, c2), mu(b2, c)) != T[(0, 1)]: continue
                        if ad(ad(c, c2), ad(mu(a, b2), mu(a2, b))) != T[(1, 1)]: continue
                        sols.add((A, B))
                # fibres: F(t0, s) == 0 identically, t0 in F, or t = infinity (coefficient of t^2)
                for t0 in F:
                    c2 = ad(mu(t0, t0), t0)                       # s^2
                    c1 = ad(ad(mu(t0, t0), mu(ad(ad(o, A), B), t0)), A)  # s^1
                    c0 = ad(mu(A, t0), A)                          # s^0
                    if c2 == z and c1 == z and c0 == z:
                        sols.add(('fibre', A, B, t0))
        report.append((name, sorted(sols, key=str)))
    return report

# ---------------------------------------------------------------- main
def main():
    QMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 64
    qs = [q for q in range(2, QMAX + 1) if prime_power(q)]
    fails = []
    def claim(cond, text):
        print(('  PASS  ' if cond else '  FAIL  ') + text)
        if not cond: fails.append(text)

    print('Part A/B: Singer sets from the trace, sumsets with Python sets')
    res = {}
    for q in qs:
        r = claims_for_q(q); res[q] = r
        print(f"  q={q:3d} v={r['v']:5d} planar=ok  3D*=Z_v all p: {r['all3']!s:5}  "
              f"4D*=Z_v all p: {r['all4']!s:5}  0 in 3D* all p: {r['zero3']!s:5}  "
              f"#p with 3D* != Z_v: {len(r['miss3'])}  #p with 4D* != Z_v: {len(r['miss4'])}  "
              f"N3 outside Hasse: {r['outside']}")
        if q <= 11:
            print(f"        D = {r['D']} (mod {r['v']})")
    # the example from the task statement
    S = [1, 3, 9]
    for (vv, DD) in [(7, [0, 1, 3]), (13, [0, 1, 3, 9]), (21, [0, 1, 4, 14, 16])]:
        claim(is_planar(vv, DD) and 0 not in h_fold(DD[1:], 4, vv),
              f'D={DD} mod {vv} is planar and 0 is not in 4D*')
    for q in qs:
        r = res[q]
        if q <= 4:
            claim(not r['all4'], f'q={q}: 4D* != Z_v for some translate (examples {dict(list(r["miss4"].items())[:2])})')
        else:
            claim(r['all4'], f'q={q}: 4D* = Z_v for every translate D-p, p in D')
        if q <= 11:
            claim(not r['all3'], f'q={q}: 3D* != Z_v for some translate ({len(r["miss3"])} of {q+1})')
        else:
            claim(r['all3'], f'q={q}: 3D* = Z_v for every translate')
        claim(r['zero3'], f'q={q}: 0 in 3D* for every translate (Lindstrom 2002)')
        # Hasse: exactly one exceptional g, with N3 = 2q+2, 2q, 2q+1 for q = 2,1,0 mod 3
        special = {0: 2 * q + 1, 1: 2 * q, 2: 2 * q + 2}[q % 3]
        N3 = r['N3']
        exc = [g for g in range(r['v']) if N3[g] == special]
        others_ok = all((N3[g] - q - 1) ** 2 <= 4 * q for g in range(r['v']) if g not in exc[:1])
        claim(len(exc) >= 1 and others_ok,
              f'q={q}: some g has N3(g) = {special}, all other g satisfy (N3-q-1)^2 <= 4q')
        claim(min(N3) >= q + 1 - 2 * math.sqrt(q), f'q={q}: min N3 = {min(N3)} >= q+1-2sqrt(q)')
        mn = r['minNp']   # exact test of  mn >= q - 5 - 2 sqrt(q)
        claim(mn - q + 5 >= 0 or (q - 5 - mn) ** 2 <= 4 * q,
              f'q={q}: min over p, g of N_p(g) = {mn} >= q-5-2sqrt(q) = {q - 5 - 2 * math.sqrt(q):.3f}')

    print('Part D: reformulation  g not in 4D*  <=>  B cap (g-B) = {g/2},  B = Z_v minus 2D*')
    for q in [q for q in qs if q <= 11]:
        v, D = res[q]['v'], res[q]['D']
        inv2 = pow(2, -1, v)
        ok = True
        for p0 in D:
            Ds = [(d - p0) % v for d in D if d != p0]
            S2 = {(a + b) % v for a in Ds for b in Ds}
            S4 = {(x + y) % v for x in S2 for y in S2}
            Bset = set(range(v)) - S2
            for g in range(v):
                inter = {x for x in Bset if (g - x) % v in Bset}
                if (g not in S4) != (inter == {g * inv2 % v}):
                    ok = False
        claim(ok, f'q={q}: reformulation holds for every translate and every g')

    print('Part E: witness certificate points/cert_4fold.json')
    import json, os
    cf = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'points', 'cert_4fold.json')
    if os.path.exists(cf):
        cert = json.load(open(cf))
        for qs_, c in sorted(cert.items(), key=lambda t: int(t[0])):
            qq, vv, DD, W = int(qs_), c['v'], c['D'], c['witnesses']
            ok = (vv == qq * qq + qq + 1 and len(DD) == qq + 1 and is_planar(vv, DD)
                  and sorted(int(x) for x in W) == sorted(DD))
            for p0 in DD:
                rows = W[str(p0)]
                ok = ok and len(rows) == vv
                for g, quad in enumerate(rows):
                    ok = ok and len(quad) == 4 and all(x in DD and x != p0 for x in quad) \
                         and sum(quad) % vv == g
            claim(ok, f'q={qq}: certificate D planar, and every g = sum of 4 elements of D minus p, every p')
    else:
        claim(False, 'cert_4fold.json missing')

    print('Part C1: Phi_g has F_q-coefficients and #zeros on P^1(F_q)^2 = N3(g), all g')
    for q in [q for q in qs if q <= 11]:
        v, bad = curve_check(q)
        claim(bad == 0, f'q={q}: curve count = triple count for all {v} values of g')

    print('Part C2: polynomial identities')
    claim(identities(), 'expansion of F and the change of variables X2 = -(X0+X1)')

    print('Part C3: brute force over F_2, F_3, F_4, F_5, F_7')
    for name, sols in brute_force_factorisation():
        claim(sols == [(1, 1)], f'{name}: (1,1)x(1,1) factorisations / fibres occur only at (A,B)=(1,1): found {sols}')

    print()
    print('ALL PASS' if not fails else f'{len(fails)} FAILURES')
    return 0 if not fails else 1

if __name__ == '__main__':
    sys.exit(main())
