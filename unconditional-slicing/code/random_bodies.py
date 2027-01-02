"""Numerical tests of the theorems of paper.tex on random bodies (floating point; evidence only,
nothing here is used in the proofs).

Notation as in the paper: for a down-closed convex body K in the positive orthant of R^n,
    F(K) = sum_i log(3 int_K x_i^2) - (n+2) log |K|,
and the sharp slicing inequality for the unconditional body with positive part K is F(K) <= 0.

Tests
 A  n = 3: random down-closed polytopes (the convex hull of random points and of all their
    coordinate projections), and perturbations of the box, of segment x triangle and of the
    simplex.  Reports max F.  Also checks, on the same bodies, the section identity
    F(K) - F(K_j) = log(p_j^2) - sum_i log(y_ij)  (normal position) and Lemma 6.1 for m = 2.
 P  planar lemma: 3 int x^2 + 3 int y^2 <= 2 eta^2 - 2 (1-eta)(eta-1/2)^2 and
    E x^4 <= (12/5)(E x^2)^2 on random planar bodies with intercepts 1.
 B  n = 4, 5, 6: random bodies invariant under permutations of the first n-1 coordinates.
 C  closed form for the balls sum x_i^{p_i} <= 1 (random exponents, n up to 12), and bodies
    with box sections {x_i <= lambda_i(z)} for random concave decreasing lambda_i (quadrature).
Usage: python random_bodies.py [--quick]
"""
import itertools
import math
import sys

import numpy as np
from scipy.spatial import ConvexHull
from scipy.special import gammaln

rng = np.random.default_rng(20270102)
QUICK = "--quick" in sys.argv


def down_closure(P):
    """All coordinate projections of the points P (rows)."""
    n = P.shape[1]
    out = []
    for mask in itertools.product((0, 1), repeat=n):
        out.append(P * np.array(mask))
    return np.unique(np.vstack(out), axis=0)


def moments(V):
    """Volume, first and second coordinate moments of the convex hull of V (contains 0)."""
    n = V.shape[1]
    hull = ConvexHull(V)
    vol = 0.0
    m1 = np.zeros(n)
    m2 = np.zeros(n)
    fact = math.factorial(n)
    o = np.zeros(n)
    for simp in hull.simplices:
        S = V[simp]                                    # n vertices of a facet; cone from 0
        vs = abs(np.linalg.det(S)) / fact
        if vs == 0:
            continue
        W = np.vstack([o, S])                          # n+1 vertices
        s = W.sum(axis=0)
        vol += vs
        m1 += vs * s / (n + 1)
        m2 += vs * ((W**2).sum(axis=0) + s**2) / ((n + 1) * (n + 2))
    return vol, m1, m2


def F_of(V):
    vol, m1, m2 = moments(V)
    n = V.shape[1]
    return float(np.sum(np.log(3 * m2)) - (n + 2) * np.log(vol))


def section(V, j):
    """Vertices of K_j = K cap {x_j = 0} (equal to the projection along e_j)."""
    W = np.delete(V, j, axis=1)
    return W[ConvexHull(W).vertices]


def random_body(n, npts):
    P = rng.random((npts, n)) ** rng.uniform(0.3, 3.0, size=n)
    return down_closure(P)


def test_A(N):
    worst = -np.inf
    worst_ident = 0.0
    worst_law = -np.inf
    for t in range(N):
        kind = t % 4
        if kind == 0:
            V = random_body(3, rng.integers(2, 9))
        elif kind == 1:                                # near the box
            V = down_closure(np.vstack([np.ones(3) - 0.05 * rng.random((4, 3)), np.eye(3)]))
        elif kind == 2:                                # near segment x triangle
            base = np.array([[1, 0, 1], [0, 1, 1], [1, 0, 0], [0, 1, 0]], float)
            V = down_closure(np.vstack([base, base + 0.05 * rng.standard_normal(base.shape)]).clip(0, None))
        else:                                          # near the simplex
            V = down_closure(np.vstack([np.eye(3), rng.random((3, 3)) * 0.4]))
        V = V * rng.uniform(0.5, 2.0, size=3)
        F = F_of(V)
        worst = max(worst, F)
        # section identity and Lemma 6.1 in normal position
        vol, m1, m2 = moments(V)
        scale = 1.0 / np.sqrt(3 * m2 / vol)            # 3 E x_i^2 = 1 after scaling
        W = V * scale
        vol, m1, m2 = moments(W)
        for j in range(3):
            A = section(W, j)
            areaA = ConvexHull(A).volume if len(A) >= 3 else 0.0
            if areaA <= 0:
                continue
            Vj, m1j, m2j = moments(np.vstack([A, np.zeros(2)]))
            El, El2, El3 = vol / Vj, 2 * m1[j] / Vj, 3 * m2[j] / Vj
            rho2, rho3 = El2 / El**2, El3 / El**3
            p2 = (Vj / vol) ** 2
            y = 3 * m2j / Vj                             # the two numbers y_ij
            lhs = F_of(W) - F_of(np.vstack([A, np.zeros(2)]))
            rhs = np.log(p2) - np.sum(np.log(y))
            worst_ident = max(worst_ident, abs(lhs - rhs))
            S = 3 * (1 - rho2 / rho3)
            worst_law = max(worst_law, np.log(rho3) - 2 * np.log(1 + S / 2))
    print(f"A  n=3: {N} bodies, max F = {worst:.3e} (theorem: <= 0)")
    print(f"   section identity: max error {worst_ident:.1e}; "
          f"Lemma 6.1 (m=2): max of log rho3 - 2 log(1+S/2) = {worst_law:.3e} (<= 0)")
    return worst <= 1e-9 and worst_ident < 1e-8 and worst_law <= 1e-9


def test_planar(N):
    worst_sum = -np.inf
    worst_x4 = -np.inf
    for t in range(N):
        P = rng.random((rng.integers(1, 7), 2)) ** rng.uniform(0.3, 3.0, size=2)
        P = np.vstack([P, [[1, 0], [0, 1]]])
        P = P / P.max(axis=0)                          # intercepts 1
        V = down_closure(P)
        area, m1, m2 = moments(V)
        mu, tau = 3 * m2
        eta = area
        bound = 2 * eta**2 - 2 * (1 - eta) * (eta - 0.5) ** 2
        worst_sum = max(worst_sum, mu + tau - bound)
        # E x^4 via the marginal density: height of the body above x (hull facets a x + b y + c <= 0)
        hull = ConvexHull(V)
        xs = np.linspace(0, 1, 20001)
        xs_mid = (xs[1:] + xs[:-1]) / 2
        E = hull.equations[hull.equations[:, 1] > 1e-12]
        f = np.min((-E[:, 2][:, None] - E[:, 0][:, None] * xs_mid[None, :]) / E[:, 1][:, None], axis=0)
        f = np.clip(f, 0, None)
        Ex2 = np.sum(xs_mid**2 * f) / np.sum(f)
        Ex4 = np.sum(xs_mid**4 * f) / np.sum(f)
        worst_x4 = max(worst_x4, Ex4 / Ex2**2 - 12 / 5)
    print(f"P  planar: {N} bodies, max of (mu+tau) - (2eta^2 - 2(1-eta)(eta-1/2)^2) = {worst_sum:.2e} (<= 0); "
          f"max of E x^4/(E x^2)^2 - 12/5 = {worst_x4:.2e} (<= 0 up to quadrature)")
    return worst_sum <= 1e-9 and worst_x4 <= 1e-3


def test_B(N):
    ok = True
    for n in (4, 5, 6):
        worst = -np.inf
        perms = list(itertools.permutations(range(n - 1)))
        for t in range(N if n < 6 else max(N // 4, 3)):
            P = rng.random((1 if n == 6 else int(rng.integers(1, 3)), n)) ** rng.uniform(0.3, 3.0)
            orbit = []
            for x in P:
                for s in perms:
                    orbit.append(np.r_[x[list(s)], x[n - 1]])
            V = down_closure(np.array(orbit))
            V = V[ConvexHull(V).vertices]
            F = F_of(V * np.r_[np.ones(n - 1), rng.uniform(0.5, 2)])
            worst = max(worst, F)
        print(f"B  n={n}: random bodies invariant under S_{n-1}: max F = {worst:.3e} (<= 0)")
        ok = ok and worst <= 1e-9
    return ok


def F_pball(p):
    """F for {x >= 0 : sum x_i^{p_i} <= 1} by Dirichlet's formula."""
    p = np.asarray(p, float)
    s = np.sum(1 / p)
    logvol = np.sum(gammaln(1 + 1 / p)) - gammaln(1 + s)
    tot = 0.0
    for j in range(len(p)):
        # int x_j^2 = Gamma(3/p_j)/p_j * prod_{i != j} Gamma(1/p_i)/p_i / Gamma(1 + s + 2/p_j)
        lg = gammaln(3 / p[j]) - np.log(p[j]) + np.sum(gammaln(1 / np.delete(p, j)) - np.log(np.delete(p, j)))
        lg -= gammaln(1 + s + 2 / p[j])
        tot += np.log(3) + lg
    return tot - (len(p) + 2) * logvol


def test_C(N):
    worst = -np.inf
    for t in range(N):
        n = int(rng.integers(2, 13))
        p = 1 + rng.exponential(2.0, size=n)
        worst = max(worst, F_pball(p))
    ok = worst <= 1e-12
    tri = F_pball([1, 1])
    print(f"C  balls sum x_i^p_i <= 1: {N} random exponent vectors, n <= 12, max F = {worst:.3e} (<= 0); "
          f"p = (1,1): F = {tri:.1e}")
    # box sections: K = {(x,z): 0 <= z <= 1, 0 <= x_i <= lambda_i(z)} with lambda_i concave
    worst2 = -np.inf
    z = (np.arange(200000) + 0.5) / 200000
    for t in range(max(N // 10, 20)):
        m = int(rng.integers(1, 6))
        lam = []
        for i in range(m):
            k = int(rng.integers(1, 4))
            # concave, decreasing: minimum of affine functions with negative slopes
            a = rng.uniform(0.5, 2, size=k)
            b = rng.uniform(0, 3, size=k)
            L = np.min(a[:, None] - b[:, None] * (z[None, :] - rng.uniform(0, 1, size=k)[:, None]), axis=0)
            L = np.minimum(L, L[0])                    # keep it nonincreasing
            L = np.clip(L, 0, None)
            lam.append(L)
        lam = np.array(lam)
        f = np.prod(lam, axis=0)
        if f.sum() <= 0:
            continue
        V = f.mean()
        Fv = sum(np.log((lam[i] ** 2 * f).mean()) for i in range(m)) + np.log(3 * (z**2 * f).mean()) \
            - (m + 3) * np.log(V)
        worst2 = max(worst2, Fv)
    print(f"   box sections with random concave profiles: max F = {worst2:.3e} (<= 0 up to quadrature)")
    return ok and worst2 <= 1e-6


if __name__ == "__main__":
    nA, nP, nB, nC = (400, 40, 20, 2000) if QUICK else (4000, 200, 100, 20000)
    res = [test_A(nA), test_planar(nP), test_B(nB), test_C(nC)]
    print("ALL NUMERICAL TESTS PASSED" if all(res) else "SOME TEST FAILED")
    sys.exit(0 if all(res) else 1)
