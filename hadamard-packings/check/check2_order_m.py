"""Second, independently written exact check of the construction in the paper (Theorem 1):
a Hadamard matrix of order m = 4u gives an orthogonal basis of Sym_m consisting of I and
D = (m-1)(m+2)/2 symmetric orthogonal matrices of trace 0.

Arithmetic: exact, in Z[x]/(x^N - 1), N = 4u, with entries doubled so that all coefficients are integers;
an element is zero in the cyclotomic field Q(zeta_N) iff its polynomial is divisible by Phi_N.
Only the Python standard library is used.

usage: python3 check2_order_m.py [m ...]      (default: 4 8 12 16 20 24 28)
"""
import sys
from fractions import Fraction
from itertools import product

# ---------- cyclotomic polynomials over Z ----------
def poly_divexact(a, b):
    """exact division of integer polynomials (coefficient lists, low degree first)"""
    a = a[:]; q = [0]*(len(a)-len(b)+1)
    for i in range(len(q)-1, -1, -1):
        c = a[i+len(b)-1] // b[-1]
        assert c * b[-1] == a[i+len(b)-1]
        q[i] = c
        for j, bj in enumerate(b):
            a[i+j] -= c*bj
    assert all(x == 0 for x in a[:len(b)-1])
    return q

def cyclotomic(N, cache={}):
    if N in cache: return cache[N]
    p = [-1] + [0]*(N-1) + [1]          # x^N - 1
    for d in range(1, N):
        if N % d == 0:
            p = poly_divexact(p, cyclotomic(d))
    cache[N] = p
    return p

class Field:
    """Elements are stored doubled: the tuple-free dict {e: c} stands for (1/2) * sum c * zeta^e, zeta = exp(2 pi i/N).
    Products of two stored elements therefore stand for (1/4) sum ...; all identities below are checked after
    multiplying by the appropriate power of 2, exactly, in Z[x]/(x^N - 1), and an element is zero in Q(zeta_N)
    iff its polynomial is divisible by the cyclotomic polynomial Phi_N."""
    def __init__(self, N):
        self.N = N
        self.phi = cyclotomic(N)
        self.deg = len(self.phi) - 1
    def const(self, c):            # the number c (integer), stored doubled
        return {0: 2*c} if c else {}
    def cos(self, s):              # 2cos(2 pi s/N) = z^s + z^-s
        d = {}
        for e in (s % self.N, (-s) % self.N): d[e] = d.get(e, 0) + 1
        return {e: c for e, c in d.items() if c}
    def sin(self, s):              # 2sin(2 pi s/N) = (z^s - z^-s) * z^(3N/4)
        q = 3*self.N//4; d = {}
        d[(s+q) % self.N] = d.get((s+q) % self.N, 0) + 1
        d[(-s+q) % self.N] = d.get((-s+q) % self.N, 0) - 1
        return {e: c for e, c in d.items() if c}
    def neg(self, a): return {e: -c for e, c in a.items()}
    def scal(self, k, a): return {e: k*c for e, c in a.items() if k*c}
    def mul_into(self, acc, a, b):  # acc (list of N ints) += a*b
        N = self.N
        for e1, c1 in a.items():
            for e2, c2 in b.items():
                acc[(e1+e2) % N] += c1*c2
    def add_into(self, acc, a, k=1):
        for e, c in a.items(): acc[e] += k*c
    def is_zero(self, acc):
        """acc: coefficient list of a polynomial of degree < N; zero in Q(zeta_N) iff Phi_N | acc."""
        v = list(acc); d = self.deg
        for i in range(len(v)-1, d-1, -1):
            c = v[i]
            if c:
                for j in range(d+1):
                    v[i-d+j] -= c*self.phi[j]
        return all(x == 0 for x in v[:d])

# ---------- Hadamard matrices ----------
def sylvester(k):
    H = [[1]]
    for _ in range(k):
        H = [r + r for r in H] + [r + [-x for x in r] for r in H]
    return H

def is_prime(q):
    return q > 1 and all(q % p for p in range(2, int(q**0.5)+1))

def paley1(q):  # q prime, q = 3 mod 4 -> order q+1
    chi = lambda a: 0 if a % q == 0 else (1 if pow(a, (q-1)//2, q) == 1 else -1)
    n = q + 1
    H = [[1]*n]
    for i in range(q):
        row = [-1]  # first column
        for j in range(q):
            row.append(chi(j - i) + (1 if i == j else 0))
        H.append(row)
    # H = I + [[0, 1^T], [-1, Q]], Q the (skew) Jacobsthal matrix
    return H

def paley2(q):  # q prime, q = 1 mod 4 -> order 2(q+1)
    chi = lambda a: 0 if a % q == 0 else (1 if pow(a, (q-1)//2, q) == 1 else -1)
    n = q + 1
    C = [[0]*n for _ in range(n)]
    for j in range(1, n): C[0][j] = C[j][0] = 1
    for i in range(q):
        for j in range(q):
            C[i+1][j+1] = chi(j - i)
    H = [[0]*(2*n) for _ in range(2*n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                blk = [[1, -1], [-1, -1]]
            elif C[i][j] == 1:
                blk = [[1, 1], [1, -1]]
            else:
                blk = [[-1, -1], [-1, 1]]
            for a in range(2):
                for b in range(2):
                    H[2*i+a][2*j+b] = blk[a][b]
    return H

def kron(A, B):
    return [[a*b for a in ra for b in rb] for ra in A for rb in B]

def hadamard(m):
    if m & (m-1) == 0: return sylvester(m.bit_length()-1)
    if is_prime(m-1) and (m-1) % 4 == 3: return paley1(m-1)
    if m % 2 == 0 and is_prime(m//2-1) and (m//2-1) % 4 == 1: return paley2(m//2-1)
    for a in (2, 4, 8, 16):
        if m % a == 0 and m//a >= 4:
            try:
                return kron(sylvester(a.bit_length()-1), hadamard(m//a))
            except ValueError:
                pass
    raise ValueError(f"no Hadamard construction here for m={m}")

def check_hadamard(H):
    m = len(H)
    for i in range(m):
        for j in range(m):
            s = sum(H[i][k]*H[j][k] for k in range(m))
            if s != (m if i == j else 0): return False
    return all(abs(x) == 1 for r in H for x in r)

# ---------- the construction (as described in the paper) ----------
def one_factorization(n):
    """perfect matchings F_0..F_{n-2} of the complete graph on {0..n-1}, n even (round robin)."""
    F = []
    for r in range(n-1):
        M = [(r, n-1)] if True else []
        M = [tuple(sorted((r % (n-1), n-1)))]
        for s in range(1, n//2):
            a = (r + s) % (n-1); b = (r - s) % (n-1)
            M.append(tuple(sorted((a, b))))
        F.append(M)
    # sanity: each F_r is a perfect matching, together every pair exactly once
    allp = [p for M in F for p in M]
    assert len(allp) == len(set(allp)) == n*(n-1)//2
    for M in F:
        assert sorted(x for p in M for x in p) == list(range(n))
    return F

def build(m, fld):
    """returns list of sparse symmetric matrices {(i,j): value} (both (i,j) and (j,i) stored)"""
    assert m % 4 == 0
    u = m // 4; N = 4*u
    H = hadamard(m); assert check_hadamard(H)
    # normalise: make first row all ones by multiplying columns
    for j in range(m):
        if H[0][j] == -1:
            for i in range(m): H[i][j] = -H[i][j]
    mats = []
    # Part 1: diagonal matrices from rows 1..m-1
    for i in range(1, m):
        mats.append(('diag', {(k, k): fld.const(H[i][k]) for k in range(m)}))
    # planes: plane p has coordinates 2p, 2p+1, p = 0..2u-1
    F = one_factorization(2*u)
    # t_j = 2 pi j k / u + b pi/2  = 2 pi (4 j k + b u) / N
    def ang(j, k, b): return 4*j*k + b*u
    # Part 2: matchings F_1..F_{2u-2}; block R(t) diag(1,d) at (p,q), transpose at (q,p)
    for r in range(1, 2*u-1):
        for k in range(u):
            for b in range(2):
                for d in (1, -1):
                    S = {}
                    for j, (p, q) in enumerate(F[r]):
                        s = ang(j, k, b)
                        c, sn = fld.cos(s), fld.sin(s)
                        # R(t) = [[c, -sn],[sn, c]];  R(t) diag(1,d) = [[c, -d sn],[sn, d c]]
                        blk = [[c, fld.scal(-d, sn)], [sn, fld.scal(d, c)]]
                        for a in range(2):
                            for bb in range(2):
                                S[(2*p+a, 2*q+bb)] = blk[a][bb]
                                S[(2*q+bb, 2*p+a)] = blk[a][bb]
                    mats.append((f'between r={r}', S))
    # Part 3: blocks of four given by F_0: coordinates of pair (p,q): x1=2p, x2=2p+1, x3=2q, x4=2q+1
    # matchings of {1,2,3,4}: M0={12,34}, M1={13,24}, M2={14,23}
    Mch = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    for r in range(3):
        for k in range(u):
            for b in range(2):
                S = {}
                for j, (p, q) in enumerate(F[0]):
                    X = [2*p, 2*p+1, 2*q, 2*q+1]
                    s = ang(j, k, b)
                    c, sn = fld.cos(s), fld.sin(s)
                    (a1, a2), (a3, a4) = Mch[r]            # P_r: +1 on both pairs
                    for (x, y) in ((a1, a2), (a3, a4)):
                        S[(X[x], X[y])] = c; S[(X[y], X[x])] = c
                    (b1, b2), (b3, b4) = Mch[(r+1) % 3]    # Q_{r+1}: +1 on first pair, -1 on second
                    S[(X[b1], X[b2])] = sn; S[(X[b2], X[b1])] = sn
                    msn = fld.neg(sn)
                    S[(X[b3], X[b4])] = msn; S[(X[b4], X[b3])] = msn
                mats.append((f'block r={r}', S))
    return mats

def verify(m):
    u = m // 4; fld = Field(4*u); N = 4*u
    mats = build(m, fld)
    D = (m-1)*(m+2)//2
    assert len(mats) == D, (len(mats), D)
    # symmetry and trace 0   (stored entries are doubled)
    for name, S in mats:
        for (i, j), v in S.items():
            assert (j, i) in S and S[(j, i)] == v, name
        acc = [0]*N
        for i in range(m):
            if (i, i) in S: fld.add_into(acc, S[(i, i)])
        assert fld.is_zero(acc), name
    # S^2 = I, i.e. (2S)^2 = 4I
    for name, S in mats:
        rows = {}
        for (i, j), v in S.items(): rows.setdefault(i, []).append((j, v))
        for i in range(m):
            accs = {}
            for (j, v) in rows.get(i, []):
                for (k, w) in rows.get(j, []):
                    acc = accs.setdefault(k, [0]*N)
                    fld.mul_into(acc, v, w)
            accs.setdefault(i, [0]*N)
            for k, acc in accs.items():
                if k == i: acc[0] -= 4
                assert fld.is_zero(acc), (name, i, k)
    # pairwise orthogonality: tr((2S)(2S')) = 0
    sup = [frozenset(S.keys()) for _, S in mats]
    cnt_arith = 0
    for a in range(D):
        Sa = mats[a][1]
        for b in range(a+1, D):
            common = sup[a] & sup[b]
            if not common: continue
            cnt_arith += 1
            acc = [0]*N
            Sb = mats[b][1]
            for key in common:
                fld.mul_into(acc, Sa[key], Sb[key])
            assert fld.is_zero(acc), (mats[a][0], mats[b][0])
    print(f"m = {m}: I and {D} symmetric orthogonal matrices of trace 0, pairwise orthogonal "
          f"(exact in Q(zeta_{4*u}); {cnt_arith} pairs with common support computed) -> "
          f"{(m-1)*(m+2)} subspaces of dimension {m//2}, pairwise d^2 >= {Fraction(m, 4)}", flush=True)
    return True

if __name__ == '__main__':
    ms = [int(x) for x in sys.argv[1:]] or [4, 8, 12, 16, 20, 24, 28]
    for m in ms:
        verify(m)
    print("ALL PASSED")
