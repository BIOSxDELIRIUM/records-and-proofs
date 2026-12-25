#!/usr/bin/env python3
"""Checks, in exact arithmetic, a certificate for

    THEOREM.  There are 35 subspaces of dimension 3 of R^9 with tr(P_i P_j) = 16/17 for all i != j,
    that is, all squared chordal distances equal 35/17, the simplex bound n(m-n)/m * N/(N-1).

Standard library only; every number that enters a decision is an integer or a Fraction.
Usage: python3 verify35.py cert35.json          The last line is THEOREM VERIFIED or FAILED.

THE MODEL.  The group G = <x, y> of order 21 (x^7 = y^3 = 1, y x y^-1 = x^2) permutes the 10 coordinates of
R^7 + R^3:  x: i -> i+1 on Z/7, trivial on Z/3;  y: i -> 2i on Z/7, j -> j+1 on Z/3.
R^9 is the orthogonal complement of u = (0,0,0,0,0,0,0,1,1,1), which G fixes.

THE 35 SUBSPACES.  One orbit of 21: the images of the row space of a 3 x 10 matrix with orthonormal rows.
Two orbits of 7: subspaces invariant under y.  Each is spanned by v (with y v = v) and w, Dw where
w + yw + y^2 w = 0 and D = y - y^2.  Then v, w, Dw/sqrt(3) are orthonormal as soon as |v| = |w| = 1:
v.w = v.(w+yw+y^2w)/3 = 0, w.Dw = w.yw - w.y^2w = 0, w.yw = -1/2 and |Dw|^2 = 2 - 2 w.yw = 3.
So in all cases 3P = sum of k_r r^T r over "rows" r with integer weights k_r (3, 3, 3 or 3, 3, 1).

THE EQUATIONS in the unknown vectors.  (1) linear: every vector is orthogonal to u, y v = v, w + yw + y^2w = 0;
(2) orthonormality; (3) S = t I on R^9 for the sum S of all 35 projections, t = 35*3/9; S commutes with G, so its
entries are constant on the orbits of G on pairs of coordinates, and a few entries are enough: the program
checks by exact elimination that they force S = t I;  (4) tr(P_i P_j) = c for one pair of every orbit of G on
pairs of subspaces, except one class inside each of the three orbits of subspaces.  The omitted classes follow:
sum over j != i of tr(P_i P_j) = tr(P_i t I) - 3 = 34 c, and the omitted class is the only unknown term.

EXISTENCE (Newton-Kantorovich, underdetermined).  z0 = the integers of the certificate / 2^60, J = F'(z0),
A = J^T M rounded to a rational matrix, M an approximate inverse of J J^T (nothing is assumed about its accuracy: the
program measures |I - J A| exactly).  Let d >= |I - J A|, a >= |A| (Frobenius norms) and L a Lipschitz constant of F' on the ball
|z - z0| <= 1/8.  If |F(z0)| + d r + L a^2 r^2 / 2 <= r, d + L a^2 r < 1 and a r <= 1/8, then
w -> w - F(z0 + A w) maps |w| <= r into itself and contracts, so F has an exact zero within a r of z0.

L = 96 sqrt(#equations):  write P = R^T R with the scaled rows R; |dR|^2 <= 2 |dz|^2 because |D| = sqrt(3).
On the ball |R|_F <= 2 (checked at z0 with room to spare), so |P| <= 4, |dP|_F <= 4 |dR|, |d2P| <= 2 |dR|^2 and
|d2 tr(P Q)| <= 8 (|dR|^2 + |dR'|^2) + 32 |dR| |dR'| <= 24 (|dR|^2 + |dR'|^2) <= 96 |dz|^2.
Equations (1) are linear, those of (2) have second derivative <= 2 |dz|^2, and an entry of S has at most
2 (21 |dR_1|^2 + 7 |dR_2|^2 + 7 |dR_3|^2) <= 84 |dz|^2.
"""
import json, sys
from fractions import Fraction as Q
from itertools import combinations
M, N3, COUNT, D = 9, 3, 35, 10
C = Q(16, 17); T = Q(COUNT*N3, M); BITS = 60
class Reject(Exception): pass
def need(ok, why):
    if not ok: raise Reject(why)
X = tuple((i+1) % 7 for i in range(7)) + (7, 8, 9)
Y = tuple(2*i % 7 for i in range(7)) + (8, 9, 7)
ID = tuple(range(D)); U = [0]*7 + [1]*3
mul = lambda p, q: tuple(p[i] for i in q)                 # (p q)(i) = p(q(i))
def act(p, v):                                            # (p v)_{p(i)} = v_i
    w = [0]*D
    for i, a in enumerate(v): w[p[i]] = a
    return w
def group():
    G = [ID]
    for g in G:
        for s in (X, Y):
            h = mul(s, g)
            if h not in G: G.append(h)
    need(len(G) == 21 and act(X, U) == U and act(Y, U) == U, "group"); return G
G = group(); Y2 = mul(Y, Y); INV = {g: next(h for h in G if mul(g, h) == ID) for g in G}
Dm = lambda w: [a-b for a, b in zip(act(Y, w), act(Y2, w))]     # D = y - y^2, transposed: -D
dot = lambda a, b: sum(x*y for x, y in zip(a, b))
STAB = [[ID], [ID, Y, Y2], [ID, Y, Y2]]                   # stabilizers of the three seeds
VEC = [(0, 'f'), (0, 'f'), (0, 'f'), (1, 'v'), (1, 'w'), (2, 'v'), (2, 'w')]   # unknown vectors: (orbit, kind)
NV = len(VEC)*D
def rows(z):
    """for each orbit the list (weight, row, index of the unknown vector, row is D of it)"""
    out = [[], [], []]
    for k, (a, kind) in enumerate(VEC):
        v = z[k*D:(k+1)*D]; out[a].append((3, v, k, False))
        if kind == 'w': out[a].append((1, Dm(v), k, True))
    return out
def rank(R):
    R = [[Q(a) for a in r] for r in R]; k = 0
    for j in range(len(R[0]) if R else 0):
        p = next((i for i in range(k, len(R)) if R[i][j]), None)
        if p is None: continue
        R[k], R[p] = R[p], R[k]
        for i in range(k+1, len(R)):
            if R[i][j]: f = R[i][j]/R[k][j]; R[i] = [a-f*b for a, b in zip(R[i], R[k])]
        k += 1
    return k
def linear():
    """independent linear conditions on each unknown vector"""
    out = []
    for k, (a, kind) in enumerate(VEC):
        cand = [U]
        for i in range(D):
            e = [int(j == i) for j in range(D)]
            if kind == 'v': cand.append([p-q for p, q in zip(act(Y, e), e)])
            if kind == 'w': cand.append([p+q+r for p, q, r in zip(e, act(Y, e), act(Y2, e))])
        got = []
        for c in cand:
            if rank(got+[c]) > len(got): got.append(c)
        out += [(k, c) for c in got]
    return out
def pair_classes():
    """planes = cosets; returns the classes of unordered pairs as (a, b, g) meaning (seed a, g seed b)"""
    planes = [(a, frozenset(mul(g, h) for h in STAB[a])) for a in range(3) for g in G]
    planes = sorted(set(planes), key=lambda p: (p[0], sorted(p[1]))); need([sum(p[0] == a for p in planes) for a in range(3)] == [21, 7, 7], "orbits")
    move = lambda g, p: (p[0], frozenset(mul(g, h) for h in p[1])); left = {frozenset(q) for q in combinations(planes, 2)}; need(len(left) == COUNT*(COUNT-1)//2, "pairs"); cls = []
    seed = [(a, frozenset(STAB[a])) for a in range(3)]
    while left:
        q = next(p for p in sorted(left, key=lambda s: sorted((x[0], sorted(x[1])) for x in s)) if seed[min(x[0] for x in p)] in p)
        orb = {frozenset(move(g, x) for x in q) for g in G}; need(orb <= left, "orbit"); left -= orb
        a = min(x[0] for x in q); other = next(iter(q-{seed[a]})); cls.append((a, other[0], min(other[1]), orb))
    drop = []
    for a in range(3):                                     # one class inside each orbit is recovered from the row sum
        k = next(i for i, c in enumerate(cls) if c[0] == c[1] == a); need(sum(seed[a] in p for p in cls[k][3]) > 0, "row sum"); drop.append(k)
    need(N3+(COUNT-1)*C == T*N3, "row sum value"); return [c[:3] for i, c in enumerate(cls) if i not in drop], len(cls)
ENT = [(0, 1), (7, 7)]                                     # entries of S that are used
def tight_enough():
    """S' = S - t(I - uu^T/3) is symmetric, G-invariant, S'u = 0, tr S' = 0 and S' = 0 at ENT: must force S' = 0"""
    orb = {}
    for i in range(D):
        for j in range(D): orb[i, j] = min(min((g[i], g[j]), (g[j], g[i])) for g in G)
    names = sorted(set(orb.values())); ix = {o: k for k, o in enumerate(names)}; R = []
    for i in range(D):
        r = [0]*len(names)
        for j in range(D): r[ix[orb[i, j]]] += U[j]
        R.append(r)
    r = [0]*len(names)
    for i in range(D): r[ix[orb[i, i]]] += 1
    R.append(r)
    for e in ENT: R.append([int(k == ix[orb[e]]) for k in range(len(names))])
    need(rank(R) == len(names), "entries of S do not force tightness")
def system(z, classes, lin):
    """values and gradients of all equations at the rational point z"""
    F, J = [], []; E = rows(z); zero = [Q(0)]*NV
    def addgrad(g, k, isD, v):
        if isD: v = [-a for a in Dm(v)]                    # D^T = -D
        for i in range(D): g[k*D+i] += v[i]
    for k, c in lin: g = zero[:]; g[k*D:(k+1)*D] = [Q(a) for a in c]; F.append(dot(c, z[k*D:(k+1)*D])); J.append(g)
    for i, j in [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2), (3, 3), (4, 4), (5, 5), (6, 6)]:
        p, q = z[i*D:(i+1)*D], z[j*D:(j+1)*D]; g = zero[:]; F.append(dot(p, q)-int(i == j)); addgrad(g, i, False, q); addgrad(g, j, False, p); J.append(g)
    for i, j in ENT:
        val = Q(0); g = zero[:]
        for a in range(3):
            w = Q(1, len(STAB[a]))
            for h in G:
                ii, jj = INV[h][i], INV[h][j]              # (h r)_i = r_{h^-1 i}
                for k_, r, k, isD in E[a]:
                    val += w*k_*r[ii]*r[jj]/3; v = [0]*D; v[ii] += w*k_*r[jj]/3; v[jj] += w*k_*r[ii]/3; addgrad(g, k, isD, v)
        F.append(val-T*(int(i == j)-Q(U[i]*U[j], 3))); J.append(g)
    for a, b, h in classes:
        val = Q(0); g = zero[:]; hi = INV[h]
        for k1, r, i1, d1 in E[a]:
            for k2, s, i2, d2 in E[b]:
                hs = act(h, s); w = dot(r, hs); f = Q(k1*k2, 9); val += f*w*w; addgrad(g, i1, d1, [2*f*w*x for x in hs]); addgrad(g, i2, d2, [2*f*w*x for x in act(hi, r)])
        F.append(val-C); J.append(g)
    return F, J
def right_inverse(Ji, sc, ab):
    """integers A with J A close to I after division by 2^ab; J = Ji / sc.  Fixed-point Gauss-Jordan, accuracy is checked later"""
    P = 1 << 100; n = len(Ji); s2 = sc*sc
    R = [[dot(p, q)*P//s2 for q in Ji]+[P*int(i == j) for j in range(n)] for i, p in enumerate(Ji)]
    for i in range(n):
        p = R[i][i]; need(p > 0, "pivot"); v = [a*P//p for a in R[i]]; R[i] = v
        for j in range(n):
            if j != i and R[j][i]: h = R[j][i]; R[j] = [a-(h*b >> 100) for a, b in zip(R[j], v)]
    Mi = [r[n:] for r in R]; cols = list(zip(*Ji)); mc = list(zip(*Mi)); d = sc << (100-ab)
    return [[dot(c, m)//d for m in mc] for c in cols]
def isqrt_up(q, bits=80):
    from math import isqrt
    return Q(isqrt(int(q*4**bits))+1, 2**bits)
def main(path):
    d = json.load(open(path)); need(d["bits"] == BITS and len(d["z"]) == NV and all(type(a) is int for a in d["z"]), "format")
    z = [Q(a, 2**BITS) for a in d["z"]]; tight_enough(); classes, ncl = pair_classes(); lin = linear(); F, J = system(z, classes, lin); m = len(F)
    print("unknowns", NV, " equations", m, " classes of pairs", ncl, " used", len(classes))
    for a in range(3): need(sum(Q(k, 3)*dot(r, r) for k, r, _, _ in rows(z)[a]) <= Q(31, 10), "frame size")   # sqrt(3.1) + sqrt(2)/8 < 2
    sc = 2**(3*BITS)*153; Ji = [[int(a*sc) for a in g] for g in J]; ab = 40
    need(all(Q(b, sc) == a for g, h in zip(J, Ji) for a, b in zip(g, h)), "scaling")
    A = right_inverse(Ji, sc, ab); cols = list(zip(*A)); e2 = 0; den = sc*2**ab
    for i in range(m):
        for j in range(m): e2 += (int(i == j)*den-dot(Ji[i], cols[j]))**2
    dd = isqrt_up(Q(e2, den*den)); a2 = Q(sum(x*x for r in A for x in r), 4**ab); f = isqrt_up(sum(x*x for x in F)); L = 96*isqrt_up(Q(m)); r = Q(1, 2**44)
    print("|F(z0)| <= %.2e   |I - JA| <= %.2e   |A|^2 = %.2e   L = %.0f   r = %.2e" % (f, dd, a2, L, r)); print("contraction factor <= %.2e, distance of the exact solution <= %.2e" % (dd+L*a2*r, isqrt_up(a2)*r))
    need(f+dd*r+L*a2*r*r/2 <= r, "self-map"); need(dd+L*a2*r < 1, "contraction"); need(a2*r*r <= Q(1, 64), "ball")
    print("35 subspaces of dimension 3 in R^9, tr(P_i P_j) = 16/17, squared distance 35/17 = simplex bound")
if __name__ == "__main__":
    try: need(Q(N3)-C == Q(N3*(M-N3), M)*Q(COUNT, COUNT-1) == Q(35, 17), "bound"); main(sys.argv[1] if len(sys.argv) > 1 else "cert35.json"); print("THEOREM VERIFIED")
    except (Reject, KeyError, ValueError, IndexError, ZeroDivisionError) as ex: print("FAILED:", ex); sys.exit(1)
