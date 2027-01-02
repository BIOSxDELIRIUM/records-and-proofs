#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Exact decision: does a scheme lattice exist for a distance-regular intersection array with integral eigenvalues?

Key facts (proof in TEOREMA_OBSHCHAYA.md). Fix p and the spaces V_t over Q_p.
 (1) If M is a stable lattice with the right parities in W (the sum of the V_t of one block), then a unimodular stable
     lattice L with the right parities exists in W iff one exists between M and its dual: L' = (L cap M#) + M.
 (2) So M may be enlarged greedily by one vector v, p v in M, (A_i - chi_i) v in M, with the right parity of v.
     If no such v is left and M is not unimodular, there is no L at all. No search over gluings is needed.
 (3) In the block of 0 start with M = Lambda x + ..., where x.j = 1 and x.A_i x = delta_i0 mod 2 (p = 2), integral (p odd).
The global step: square-free D_t and Hasse symbols with product formula (local-global principle).

python3 exact.py FILE   FILE: lines "TYPE b0..b_{d-1} c1..cd" (data/bcn.txt); or import decide().
"""
import sys, os, time, json
from fractions import Fraction as Fr
from itertools import product
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from padic import code, hil, add, vp, primes_of, hilbert, inv_det, mul, hasse, local_square, legendre, nonres

# ------------------------------------------------------------------ parameters
def drg(b, c):
    """P[t][i], multiplicities m, None if something is not an integer."""
    d = len(b)
    k = [Fr(1)]
    for i in range(d):
        k.append(k[i] * b[i] / c[i])
    if any(x.denominator != 1 for x in k):
        return None
    k = [int(x) for x in k]
    a = [b[0] - (b[i] if i < d else 0) - (c[i - 1] if i else 0) for i in range(d + 1)]
    if min(a) < 0:
        return None
    N, rows = sum(k), []
    for th in range(b[0], -b[0] - 1, -1):
        v = [Fr(1), Fr(th)]
        for i in range(1, d):
            v.append(((th - a[i]) * v[i] - b[i - 1] * v[i - 1]) / c[i])
        if (th - a[d]) * v[d] == b[d - 1] * v[d - 1]:
            rows.append(v)
    if len(rows) != d + 1:
        return None
    m = [Fr(N) / sum(v[i] ** 2 / k[i] for i in range(d + 1)) for v in rows]
    if any(x.denominator != 1 for x in m) or any(x.denominator != 1 for v in rows for x in v):
        return None
    return [[int(x) for x in v] for v in rows], [int(x) for x in m]


def handshake(P, m):
    N, k, R = sum(m), P[0], range(len(m))
    if any(N * x % 2 for x in k[1:]):                           # N k_i even for i >= 1
        return False
    for h in R[1:]:
        for l in R[1:]:
            s = sum(m[t] * P[t][h] ** 2 * P[t][l] for t in R)       # N * k_h * p^h_{hl}
            if s % N or s < 0 or (s // N) % 2:
                return False
    return True

# ------------------------------------------------------------------ local part
def val(x, p):
    x = Fr(x)
    return 10 ** 6 if x == 0 else vp(x.numerator, p) - vp(x.denominator, p)


def red(x, p):
    x = Fr(x)
    return x.numerator * pow(x.denominator, -1, p) % p


def nullspace(cols, r, p):
    """All z in F_p^r with sum z_k cols[.][k] = 0, as a basis."""
    M = [list(c) for c in cols]
    piv, row = [], 0
    for j in range(r):
        s = next((i for i in range(row, len(M)) if M[i][j]), None)
        if s is None:
            continue
        M[row], M[s] = M[s], M[row]
        iv = pow(M[row][j], -1, p)
        M[row] = [x * iv % p for x in M[row]]
        for i in range(len(M)):
            if i != row and M[i][j]:
                f = M[i][j]
                M[i] = [(x - f * y) % p for x, y in zip(M[i], M[row])]
        piv.append(j)
        row += 1
    out = []
    for j in range(r):
        if j not in piv:
            z = [0] * r
            z[j] = 1
            for i, q in enumerate(piv):
                z[q] = -M[i][j] % p
            out.append(z)
    return out


def enlarge(p, P, tags, norms, B, j):
    """Greedy enlargement. tags[y]: eigenspace of coordinate y, norms[y]: its norm, B: rows = basis, j: vector or None.
    Returns a basis of a unimodular lattice or None (then there is none at all, see (1), (2))."""
    r, n = len(tags), len(P)
    chi = [P[tags[0]][i] % p for i in range(n)]
    while True:
        G = [[sum(x * y * g for x, y, g in zip(u, v, norms) if x and y) for v in B] for u in B]
        Bi, _ = inv_det(B)
        T = [mul([[row[y] * P[tags[y]][i] for y in range(r)] for row in B], Bi) for i in range(1, n)]
        if inv_det(G)[1].numerator % p:
            return B
        cols = [[red(G[k][l], p) for k in range(r)] for l in range(r)]
        for i in range(1, n):
            cols += [[red(T[i - 1][k][l] - (chi[i] if k == l else 0), p) for k in range(r)] for l in range(r)]
        Z = nullspace(cols, r, p)
        for co in product(range(p), repeat=len(Z)) if p == 2 or len(Z) <= 2 else isotropic_combos(Z, B, norms, p):
            if not any(co):
                continue
            z = [sum(c * zz[k] for c, zz in zip(co, Z)) % p for k in range(r)]
            v = [sum(z[k] * B[k][y] for k in range(r) if z[k]) / Fr(p) for y in range(r)]
            vv = sum(x * x * g for x, g in zip(v, norms))
            if p == 2:
                vj = sum(x * y * g for x, y, g in zip(v, j, norms)) if j else 0
                if val(vv - vj, 2) < 1:
                    continue
                if any(val(sum(x * x * g * P[t][i] for x, g, t in zip(v, norms, tags)), 2) < 1 for i in range(1, n)):
                    continue
            elif val(vv, p) < 0:
                continue
            k = next(k for k in range(r) if z[k])
            B = B[:k] + [v] + B[k + 1:]
            break
        else:
            return None


def isotropic_combos(Z, B, norms, p):
    """For odd p and large socles: two or three basis vectors of the socle always contain an isotropic combination."""
    for i in range(len(Z) - 2):
        for co in product(range(p), repeat=3):
            if any(co):
                full = [0] * len(Z)
                full[i:i + 3] = co
                yield tuple(full)


def aniso(p, dim, cl):
    """Diagonal anisotropic (or smallest possible) form of the class cl with the parity of dim, entries of valuation 0 or 1."""
    units = (1, 3, 5, 7) if p == 2 else (1, nonres(p))
    gens = [u for u in units] + [p * u for u in units]
    minus = code(-1, p)
    for k in range(dim % 2, min(dim, 4) + 1, 2):
        h = 0
        for _ in range((dim - k) // 2 % 8):
            h = add(h, minus, p)                                    # one hyperbolic plane: class of <1,-1>
        for e in product(range(len(gens)), repeat=k):
            if list(e) != sorted(e):
                continue
            c = h
            for x in e:
                c = add(c, code(gens[x], p), p)
            if c == cl:
                return [gens[x] for x in e]
    return None


class Local:
    def __init__(self, p, P, m):
        self.p, self.P, self.m, self.N = p, P, m, sum(m)
        self.d = len(m) - 1
        bl = {}
        for t in range(self.d + 1):
            bl.setdefault(tuple(x % p for x in P[t]), []).append(t)
        self.blocks = sorted(bl.values(), key=lambda B: 0 not in B)
        self.memo = {}
        self.qs = None

    def starts(self):
        """Generator over y in Y / sZ_p^T (exactly the group, via a Smith form) of candidate lists for q_t in the balls
        (q0 + y)_t + sZ_p. Y = s * dual of the span R of the rows restricted to T (Lemma 3 b); Y contains sZ_p^T,
        so each q_t moves freely by sZ_p and only the ball matters. A ball containing 0 gives q_t = 0, otherwise it has
        one valuation and at most four square classes. y = 0 (that is q = q0) comes first."""
        T, p, P, N = self.blocks[0][1:], self.p, self.P, self.N
        s = Fr(2 if p == 2 else 1)
        q0 = [Fr(self.m[t], N) for t in T]
        if not T:
            yield []
            return
        if all(self.m[t] >= 4 for t in T):                          # q0 is realizable (Lemma 3 b), and one start is enough
            yield [[x] for x in q0]
            return
        base = echelon([[Fr(P[t][i]) for t in T] for i in range(self.d + 1)], p)
        e, C = smith_dual(base, p)
        for count, z in enumerate(product(*[range(p ** x) for x in e])):
            if count >= 10 ** 6:
                raise Undecided('no realizable start among 10^6 of %d' % p ** sum(e))
            a = [q0[y] + s * sum(Fr(zk, p ** e[k]) * C[y][k] for k, zk in enumerate(z)) for y in range(len(T))]
            cand = []
            for x in a:
                v = val(x, p)
                if v >= val(s, p):
                    cand.append([Fr(0)])
                elif p != 2 or v <= -2:
                    cand.append([x])
                elif v == -1:
                    cand.append([x, x + 2])
                else:
                    cand.append([x, x + 2, x + 4, x + 6])
            yield cand

    def test(self, bi, cls):
        """cls: classes of V_t for t in the block (without 0). Returns data of an explicit lattice or None."""
        key = (bi, cls)
        if key not in self.memo:
            self.memo[key] = self._test(bi, cls)
        return self.memo[key]

    def _test(self, bi, cls):
        p, P, N, B = self.p, self.P, self.N, self.blocks[bi]
        T = [t for t in B if t]
        if 0 not in B:
            tags, norms = [], []
            for t, cl in zip(T, cls):
                e = aniso(p, self.m[t], cl)
                if e is None:
                    return None
                for x in e:
                    tags.append(t)
                    norms.append(Fr(4 * x if p == 2 and x % 2 else x))
            if not tags:
                return [], [], [], None
            r = len(tags)
            M = [[Fr(i == k) for i in range(r)] for k in range(r)]
            assert is_good(p, P, tags, norms, M, None), 'start lattice is not good'
            L = enlarge(p, P, tags, norms, M, None)
            return None if L is None else (tags, norms, L, None)
        for cand in self.starts():
            tags, norms, rest, good = [0], [Fr(1, N)], [], True
            for t, cl0, options in zip(T, cls, cand):
                for qt in options:                                   # the first realizable q_t of the ball
                    mt, cl = self.m[t], cl0
                    if qt:
                        cq = code(qt, p)
                        D = (cl & 7) ^ cq
                        cl = D | ((cl >> 3) ^ hil(cq, D, p)) << 3
                        mt -= 1
                    e = aniso(p, mt, cl)
                    if e is not None:
                        break
                else:
                    good = False
                    break
                if qt:
                    tags.append(t)
                    norms.append(qt)
                rest += [(t, Fr(4 * x if p == 2 and x % 2 else x)) for x in e]
            if not good:
                continue
            s = len(tags)
            rows = echelon([[Fr(P[t][i]) for t in tags] for i in range(self.d + 1)], p)
            j = [Fr(N)] + [Fr(0)] * (s - 1 + len(rest))
            M = [row + [Fr(0)] * len(rest) for row in rows]
            for k in range(len(rest)):
                M.append([Fr(0)] * (s + k) + [Fr(1)] + [Fr(0)] * (len(rest) - k - 1))
            tags += [t for t, _ in rest]
            norms += [x for _, x in rest]
            assert is_good(p, P, tags, norms, M, j), 'start lattice is not good'
            L = enlarge(p, P, tags, norms, M, j)
            return None if L is None else (tags, norms, L, j)
        return None                                                  # no good lattice at all: Lemma 3 (b)


class Undecided(Exception):
    pass


def smith_dual(base, p):
    """base: n x n matrix over Z_(p), rows span R. Returns exponents e_k and a matrix C (n x n, entries in Z_(p), invertible
    over Z_(p)) with R^* = { C w : w_k in p^(-e_k) Z_p }. Column operations only are recorded."""
    M = [list(map(Fr, row)) for row in base]
    n = len(M)
    Cop = [[Fr(i == k) for k in range(n)] for i in range(n)]
    e = []
    for s in range(n):
        best = min(((val(M[i][k], p), i, k) for i in range(s, n) for k in range(s, n) if M[i][k] != 0))
        _, i, k = best
        M[s], M[i] = M[i], M[s]
        for row in M:
            row[s], row[k] = row[k], row[s]
        for row in Cop:
            row[s], row[k] = row[k], row[s]
        piv = M[s][s]
        for i in range(n):                                             # rows: clear column s below (row ops: ignored)
            if i != s and M[i][s] != 0:
                f = M[i][s] / piv
                M[i] = [x - f * y for x, y in zip(M[i], M[s])]
        for k in range(n):                                             # columns: clear row s (recorded in Cop)
            if k != s and M[s][k] != 0:
                f = M[s][k] / piv
                for row in M:
                    row[k] -= f * row[s]
                for row in Cop:
                    row[k] -= f * row[s]
        e.append(val(piv, p))
    return e, Cop


def canon(x, s, p):
    """Representative of x in Q_p / s Z_p."""
    x, k = Fr(x) / s, 0
    while x.denominator % p == 0:
        x *= p
        k += 1
    if k == 0:
        return Fr(0)
    d = x.denominator
    return Fr(x.numerator * pow(d, -1, p ** k) % p ** k, p ** k) * s


def is_good(p, P, tags, norms, B, j):
    """Integral, stable, parities on the basis (they are additive on an integral stable lattice), j in B if given."""
    r = len(tags)
    G = [[sum(x * y * g for x, y, g in zip(u, v, norms)) for v in B] for u in B]
    if any(val(x, p) < 0 for row in G for x in row):
        return False
    Bi, _ = inv_det(B)
    for i in range(len(P)):
        T = mul([[row[y] * P[tags[y]][i] for y in range(r)] for row in B], Bi)
        if any(val(x, p) < 0 for row in T for x in row):
            return False
    if j:
        co = mul([j], Bi)[0]
        if any(val(x, p) < 0 for x in co):
            return False
    if p == 2:
        for u in B:
            uj = sum(x * y * g for x, y, g in zip(u, j, norms)) if j else 0
            if val(sum(x * x * g for x, g in zip(u, norms)) - uj, 2) < 1:
                return False
            if any(val(sum(x * x * g * P[t][i] for x, g, t in zip(u, norms, tags)), 2) < 1 for i in range(1, len(P))):
                return False
    return True


def echelon(rows, p):
    """Basis over Z_(p) of the span of the rows (full column rank)."""
    rows = [list(r) for r in rows]
    n, out = len(rows[0]), []
    for y in range(n):
        k = min(range(len(rows)), key=lambda i: val(rows[i][y], p))
        piv = rows.pop(k)
        assert piv[y] != 0
        rows = [[a - r[y] / piv[y] * b for a, b in zip(r, piv)] for r in rows]
        out.append(piv)
    return out

# ------------------------------------------------------------------ global part
def decide(P, m, limit=10 ** 7):
    """(1, certificate), (0, None) or (None, reason)."""
    N, d = sum(m), len(m) - 1
    det = abs(int(inv_det(P)[1]))
    ps = primes_of(2 * det)
    cod = [[code(q, p) for p in ps] for q in ps]
    loc = [Local(p, P, m) for p in ps]
    cN = [code(N, p) for p in ps]
    eps = []
    for p, L in zip(ps, loc):
        ok = []
        for e in product((0, 1), repeat=d):
            if all((sum(e[t - 1] for t in B if t) + (vp(N, p) if 0 in B else 0)) % 2 == 0 for B in L.blocks):
                ok.append(e)
        eps.append(ok)
    count = 0
    seen2 = {}
    for ch in product(*eps):
        count += 1
        if count > limit:
            return None, 'limit'
        cl = []
        for i in range(len(ps)):
            v = [0] * d
            for jj in range(len(ps)):
                for t in range(d):
                    if ch[jj][t]:
                        v[t] ^= cod[jj][i]
            cl.append(v)
        # odd primes: allowed Hasse vectors
        reach, ways, dead = {0: ()}, None, False
        for i, p in enumerate(ps):
            if p == 2:
                continue
            good = []
            for h in range(2 ** d):
                hs = [(h >> t) & 1 for t in range(d)]
                fine = True
                for bi, B in enumerate(loc[i].blocks):
                    c = cN[i] if 0 in B else 0
                    for t in B:
                        if t:
                            c = add(c, cl[i][t - 1] | hs[t - 1] << 3, p)
                    if c & 1 or c >> 3:
                        fine = False
                        break
                if fine and small_ok(loc[i], cl[i], hs):
                    good.append(h)
            new = {}
            for h0, path in reach.items():
                for h in good:
                    new.setdefault(h0 ^ h, path + ((i, h),))
            reach = new
            if not reach:
                dead = True
                break
        if dead:
            continue
        i2 = ps.index(2)
        key2 = tuple(cl[i2])
        for h, path in reach.items():
            k2 = (key2, h)
            if k2 not in seen2:
                good2, parts = True, []
                for bi, B in enumerate(loc[i2].blocks):
                    res = loc[i2].test(bi, tuple(cl[i2][t - 1] | ((h >> (t - 1)) & 1) << 3 for t in B if t))
                    if res is None:
                        good2 = False
                        break
                    parts.append(res)
                seen2[k2] = parts if good2 else None
            if seen2[k2] is None:
                continue
            D = [1] * d
            for jj, p in enumerate(ps):
                for t in range(d):
                    if ch[jj][t]:
                        D[t] *= p
            cert = {'D': D, 2: seen2[k2]}
            for i, hh in path:
                L = loc[i]
                cert[ps[i]] = [L.test(bi, tuple(cl[i][t - 1] | ((hh >> (t - 1)) & 1) << 3 for t in B if t)) for bi, B in enumerate(L.blocks)]
                if any(x is None for x in cert[ps[i]]):
                    raise AssertionError('odd prime %d: criterion and greedy disagree' % ps[i])
            return 1, cert
    return 0, None


def small_ok(L, cl, hs):
    """Extra conditions for multiplicities 1, 2, 3 at odd p: V_t has to exist, and the vector x has to exist."""
    if min(L.m[1:]) > 3:
        return True
    for bi, B in enumerate(L.blocks):
        T = [t for t in B if t]
        if all(L.m[t] > 3 for t in T):
            continue
        if L.test(bi, tuple(cl[t - 1] | hs[t - 1] << 3 for t in T)) is None:
            return False
    return True

# ------------------------------------------------------------------ verification of a certificate from scratch
def verify(P, m, cert):
    N, d, k = sum(m), len(m) - 1, P[0]
    R = range(d + 1)
    for t in R:
        assert sum(P[t]) == (N if t == 0 else 0)
    pn = [[[Fr(sum(m[t] * P[t][i] * P[t][j] * P[t][h] for t in R), N * k[h]) for h in R] for j in R] for i in R]
    assert all(x.denominator == 1 for a in pn for b in a for x in b)
    assert all(P[t][i] * P[t][j] == sum(pn[i][j][h] * P[t][h] for h in R) for t in R for i in R for j in R)
    ps = primes_of(2 * abs(int(inv_det(P)[1])))
    D = cert['D']
    w = N
    for x in D:
        assert x > 0 and all(q in ps for q in primes_of(x)) and all(x % (q * q) for q in ps)
        w *= x
    from math import isqrt
    assert isqrt(w) ** 2 == w
    sign = [1] * (d + 1)
    assert sorted(x for x in cert if x != 'D') == ps
    for p in ps:
        diag = [[] for _ in R]
        for tags, norms, B, j in cert[p]:
            if not tags:
                continue
            r = len(tags)
            Bi, _ = inv_det(B)
            G = [[sum(x * y * g for x, y, g in zip(u, v, norms)) for v in B] for u in B]
            assert all(val(x, p) >= 0 for row in G for x in row) and val(inv_det(G)[1], p) == 0, 'unimodular'
            bj = [sum(x * y * g for x, y, g in zip(u, j, norms)) for u in B] if j else [0] * r
            for i in R:
                T = mul([[row[y] * P[tags[y]][i] for y in range(r)] for row in B], Bi)
                assert all(val(x, p) >= 0 for row in T for x in row), 'stable'
                TG = mul(T, G)
                assert all(TG[x][y] == TG[y][x] for x in range(r) for y in range(r)), 'self-adjoint'
                if p == 2:
                    assert all(val(TG[x][x] - (bj[x] if i == 0 else 0), 2) >= 1 for x in range(r)), 'parity'
            if j:
                assert tags[0] == 0 and not any(j[1:]) and j[0] ** 2 * norms[0] == N
                co = mul([j], Bi)[0]
                assert all(val(x, p) >= 0 for x in co) and min(val(x, p) for x in co) == 0, 'j primitive'
            assert (0 in tags) == bool(j)
            for t, g in zip(tags, norms):
                diag[t].append(g)
        assert len(diag[0]) == 1
        for t in R[1:]:
            left = m[t] - len(diag[t])
            assert left >= 0 and left % 2 == 0, 'rank'
            hyp = left // 2                                          # hyperbolic planes
            s1, d1 = hasse(diag[t], p)
            s2, d2 = (hilbert(-1, -1, p) if hyp * (hyp - 1) // 2 % 2 else 1), Fr(-1) ** hyp
            sign[t] *= s1 * s2 * hilbert(d1, d2, p)
            assert local_square(d1 * d2 * D[t - 1], p), 'determinant'
    assert sign == [1] * (d + 1), 'product formula'
    return True


def main():
    t0, cnt, lines = time.time(), {}, []
    for line in open(sys.argv[1]):
        z = line.split()
        if len(z) < 7:
            continue
        x = list(map(int, z[1:]))
        d = len(x) // 2
        g = drg(x[:d], x[d:])
        if g is None:
            continue
        P, m = g
        hs = handshake(P, m)
        try:
            ans, cert = decide(P, m) if hs else (-1, None)
        except Undecided as ex:
            ans, cert = None, str(ex)
        if ans == 1:
            verify(P, m, cert)
        cnt[ans] = cnt.get(ans, 0) + 1
        nm = '{%s;%s}' % (','.join(map(str, x[:d])), ','.join(map(str, x[d:])))
        lines.append((sum(m), nm, ans))
        if ans in (0, None):
            print(sum(m), nm, m, 'EXCLUDED' if ans == 0 else cert, flush=True)
    print('arrays with integral eigenvalues:', len(lines), '; 1 = lattice built and verified, 0 = none exists, -1 = handshake fails:', cnt, '; %.0f s' % (time.time() - t0))
    if len(sys.argv) > 2:
        with open(sys.argv[2], 'w') as f:
            for n, nm, a in lines:
                f.write('%d\t%s\t%s\n' % (n, nm, a))


if __name__ == '__main__':
    main()
