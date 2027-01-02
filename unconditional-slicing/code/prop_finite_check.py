"""Rigorous check of the finite statement behind the three-dimensional theorem
(Proposition 5.3 of paper.tex).

Statement.  For (th, c) in [0,1]^2 put y = 1 - th*c, w = 1 - c and
    g1 = c - th c^2 + th^2 c^3/3 + y^2 w/3
    g2 = c^2 - 4 th c^3/3 + th^2 c^4/2 + 2 y^2 w (1/3 - w/4)
    g3 = c^3 - 3 th c^4/2 + 3 th^2 c^5/5 + 3 y^2 w (1/3 - w/2 + w^2/5)
    alpha = g1/g3,  p = sqrt(g3/g1^3),  z = 3 g1 g2/g3,
    Phi(a, b; e) = min(a,b) (1 - 2e + 2e^2) + max(a,b) (3 - 1/e)/2.
There are no three points (th_j, c_j), j = 1, 2, 3, such that for every j, with {i, k} the
other two indices,
    p_j^2 >= 1.08,   p_j >= sqrt(alpha_i alpha_k)/2,
    Phi(alpha_i, alpha_k; min(1, p_j/sqrt(alpha_i alpha_k))) + z_j >= 5.

Method (written independently of the laboratory's programs cert3.c and cert3_independent.py).
  * Exact dyadic grid th = i/M, c = k/M, M = 2^11.  g1, g2, g3 are nonincreasing in th and
    nondecreasing in c (Section 3.1 of the paper), so on a grid rectangle each g lies between its
    values at the two opposite corners.  Corner values are enclosed by interval arithmetic in
    IEEE double precision with outward rounding (numpy.nextafter after every operation).
  * From the enclosures: an interval for alpha, upper bounds for p and z.  Rectangles with
    p^2 < 1.08 everywhere are dropped.  For every alpha-cell (4096 cells of [1, 10/3]) and every
    p-bin the largest upper bound of z is stored; coarser dyadic cells take the maximum.
  * Branch and bound over triples of alpha-cells alpha_1 <= alpha_2 <= alpha_3 (the statement
    is symmetric in j).  A triple is discarded if for some j every stored pair (P, Z) of the
    alpha_j cell violates the conditions, with Phi bounded above using only that Phi increases
    in e on [1/2, 1] and in its two coefficients.  No floating-point result is trusted unless it
    is a one-sided bound obtained with outward rounding.  What is trusted: IEEE rounding of
    + - * / and sqrt, and from the paper 1 <= alpha <= 10/3 (Section 3.2) and p^2 <= 27/10
    (Lemma 3.1).
  * If alpha_j lies on an edge of two cells, the rectangle of its point is entered in both, so
    an ordered triple of cells always exists and alpha_1 <= alpha_2 <= alpha_3 loses nothing.
Output: CERTIFIED if no triple of finest cells survives.

Usage: python prop_finite_check.py [--threshold 5] [--x0 0.08]   (other values: controls only)
The controls in check_all.sh run it with threshold 4.99 and with x0 = 0 (the conditions are then
satisfied by the data of segment x triangle), where it must answer NOT CERTIFIED.
"""
import sys
import time
import numpy as np

NEG, POS = -np.inf, np.inf


def dn(x):
    return np.nextafter(x, NEG)


def up(x):
    return np.nextafter(x, POS)


class Iv:
    """Interval [lo, hi] of numpy arrays, every operation rounded outward."""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo
        self.hi = lo if hi is None else hi

    def __add__(self, o):
        o = _iv(o)
        return Iv(dn(self.lo + o.lo), up(self.hi + o.hi))

    __radd__ = __add__

    def __sub__(self, o):
        o = _iv(o)
        return Iv(dn(self.lo - o.hi), up(self.hi - o.lo))

    def __rsub__(self, o):
        return _iv(o) - self

    def __mul__(self, o):
        o = _iv(o)
        a, b, c, d = self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi
        lo = np.minimum(np.minimum(a, b), np.minimum(c, d))
        hi = np.maximum(np.maximum(a, b), np.maximum(c, d))
        return Iv(dn(lo), up(hi))

    __rmul__ = __mul__


def _iv(x):
    return x if isinstance(x, Iv) else Iv(np.float64(x))


def const(num, den):
    """An interval that contains the rational num/den."""
    q = np.float64(num) / np.float64(den)
    return Iv(dn(q), up(q))


THIRD, FOURTH, HALF = const(1, 3), const(1, 4), const(1, 2)
FOUR3, THREE2, THREE5, FIFTH = const(4, 3), const(3, 2), const(3, 5), const(1, 5)


def g_values(th, c):
    """Enclosures of g1, g2, g3 at exact points (th, c) (numpy arrays)."""
    th, c = Iv(th), Iv(c)
    c2 = c * c
    c3 = c2 * c
    c4 = c3 * c
    c5 = c4 * c
    t2 = th * th
    y = 1.0 - th * c
    w = 1.0 - c
    y2w = y * y * w
    g1 = c - th * c2 + t2 * c3 * THIRD + y2w * THIRD
    g2 = c2 - FOUR3 * th * c3 + HALF * t2 * c4 + 2.0 * y2w * (THIRD - w * FOURTH)
    g3 = c3 - THREE2 * th * c4 + THREE5 * t2 * c5 + 3.0 * y2w * (THIRD - HALF * w + FIFTH * w * w)
    return g1, g2, g3


def self_test(M, count=3000, seed=1):
    """The enclosures contain the exact rational values at random grid points."""
    from fractions import Fraction as Fr
    rng = np.random.default_rng(seed)
    i = rng.integers(0, M + 1, count)
    k = rng.integers(0, M + 1, count)
    g = g_values(i / M, k / M)
    for t in range(count):
        th, c = Fr(int(i[t]), M), Fr(int(k[t]), M)
        y, w = 1 - th * c, 1 - c
        ex = (c - th * c**2 + th**2 * c**3 / 3 + y**2 * w / 3,
              c**2 - Fr(4, 3) * th * c**3 + th**2 * c**4 / 2 + 2 * y**2 * w * (Fr(1, 3) - w / 4),
              c**3 - Fr(3, 2) * th * c**4 + Fr(3, 5) * th**2 * c**5
              + 3 * y**2 * w * (Fr(1, 3) - w / 2 + w**2 / 5))
        for e, gg in zip(ex, g):
            if not (Fr(float(gg.lo[t])) <= e <= Fr(float(gg.hi[t]))):
                raise SystemExit("enclosure failed at i=%d k=%d" % (i[t], k[t]))
    width = max(float(np.max(gg.hi - gg.lo)) for gg in g)
    print(f"self-test: {count} random grid points, exact values inside the enclosures "
          f"(largest width {width:.1e})")


def build_table(M, LEV, NP, x0):
    N = 1 << LEV
    top = up(np.float64(10.0) / 3.0)                       # >= 10/3
    aedge = np.linspace(1.0, top, N + 1)
    aedge[0], aedge[-1] = 1.0, top
    p2min = dn(np.float64(1.0) + np.float64(x0)) if x0 > 0 else np.float64(0.0)
    pmin = dn(np.sqrt(p2min))
    pmax = up(up(np.sqrt(up(np.float64(2.7)))) + 1e-9)    # p^2 <= 27/10 (Berwald, m = 2)
    pedge = np.linspace(pmin, pmax, NP + 1)[1:]            # upper edges of the p-bins
    pedge[-1] = max(pedge[-1], pmax)
    Z = np.full((N, NP), -np.inf)
    ths = np.arange(M + 1, dtype=np.float64) / M           # exact dyadic numbers
    prev = g_values(ths, np.zeros(M + 1))
    kept = 0
    thr = dn(np.float64(1.0) + np.float64(x0))
    for k in range(M):
        cur = g_values(ths, np.full(M + 1, (k + 1) / M))
        # rectangle i: [ths[i], ths[i+1]] x [k/M, (k+1)/M]; lower corner (ths[i+1], k/M),
        # upper corner (ths[i], (k+1)/M).
        g1l, g2l, g3l = (g.lo[1:] for g in prev)
        g1h, g2h, g3h = (g.hi[:-1] for g in cur)
        if not (g1l.min() > 0.3 and g2l.min() > 0.1 and g3l.min() > 0.05 and g1h.max() < 1.1
                and g2h.max() < 1.1 and g3h.max() < 1.1):
            raise SystemExit("moment enclosure out of range")
        cube = dn(dn(g1l * g1l) * g1l)
        p2h = up(g3h / cube)
        ok = p2h >= thr
        if ok.any():
            kept += int(ok.sum())
            g1l_, g3l_, g1h_, g2h_, g3h_ = g1l[ok], g3l[ok], g1h[ok], g2h[ok], g3h[ok]
            alo = np.maximum(dn(g1l_ / g3h_), 1.0)
            ahi = np.minimum(up(g1h_ / g3l_), top)
            ph = np.minimum(up(np.sqrt(p2h[ok])), pmax)    # true p^2 <= 27/10 for every (th, c)
            zh = up(up(3.0 * up(g1h_ * g2h_)) / g3l_)
            m0 = np.clip(np.searchsorted(aedge, alo, side="right") - 1, 0, N - 1)
            m1 = np.clip(np.searchsorted(aedge, ahi, side="left") - 1, 0, N - 1)
            if not (m0 <= m1).all():
                raise SystemExit("empty range of alpha-cells")
            b = np.searchsorted(pedge, ph, side="left")
            if (b >= NP).any():
                raise SystemExit("p bound outside the table")
            span = int((m1 - m0).max())
            for s in range(span + 1):
                sel = m0 + s <= m1
                np.maximum.at(Z, (m0[sel] + s, b[sel]), zh[sel])
        prev = cur
    return aedge, pedge, Z, kept


def frontier(row, pedge):
    """Pairs (P, Z): P an upper bound for p, Z an upper bound for z; dominated pairs removed."""
    idx = np.nonzero(row > -np.inf)[0][::-1]               # from large p to small p
    if len(idx) == 0:
        return None
    z = row[idx]
    best = np.maximum.accumulate(z)
    keep = np.r_[True, z[1:] > best[:-1]]
    return pedge[idx[keep]], z[keep]


def main():
    args = sys.argv[1:]
    thr5 = float(args[args.index("--threshold") + 1]) if "--threshold" in args else 5.0
    x0 = float(args[args.index("--x0") + 1]) if "--x0" in args else 0.08
    M, LEV, NP = 2048, 12, 2000
    t0 = time.time()
    self_test(M)
    aedge, pedge, Z, kept = build_table(M, LEV, NP, x0)
    N = 1 << LEV
    env = {LEV: Z}
    for l in range(LEV, 0, -1):
        env[l - 1] = np.maximum(env[l][0::2], env[l][1::2])
    F = {l: [frontier(r, pedge) for r in env[l]] for l in env}
    t1 = time.time()

    def cell(l, m):
        st = N >> l
        return aedge[m * st], aedge[(m + 1) * st]

    def dead(l, j, i, k):
        fj = F[l][j]
        if fj is None:
            return True
        P, Zj = fj
        ail, aih = cell(l, i)
        akl, akh = cell(l, k)
        s = dn(np.sqrt(dn(ail * akl)))                      # s <= sqrt(alpha_i alpha_k)
        live = P >= 0.5 * s                                  # else p_j < sqrt(alpha_i alpha_k)/2
        if not live.any():
            return True
        e = np.minimum(1.0, up(P[live] / s))                 # e >= eta, and e >= 1/2 here
        f1 = up(up(up(2.0 * up(e * e)) - dn(2.0 * e)) + 1.0)  # 1 - 2e + 2e^2, increasing
        f2 = up(up(3.0 - dn(1.0 / e)) * 0.5)                 # (3 - 1/e)/2, increasing
        small, big = min(aih, akh), max(aih, akh)
        tot = up(up(up(small * f1) + up(big * f2)) + Zj[live])
        return bool((tot < thr5).all())

    stack = [(0, 0, 0, 0)]
    nodes = 0
    bad = 0
    levels = [0] * (LEV + 1)
    while stack:
        l, a, b, c = stack.pop()
        nodes += 1
        levels[l] += 1
        if dead(l, a, b, c) or dead(l, b, a, c) or dead(l, c, a, b):
            continue
        if l == LEV:
            bad += 1
            if bad > 1000:
                break
            continue
        for x in (0, 1):
            for y in (0, 1):
                for w in (0, 1):
                    p, q, r = 2 * a + x, 2 * b + y, 2 * c + w
                    if p <= q <= r:
                        stack.append((l + 1, p, q, r))
    t2 = time.time()
    print(f"grid M={M}: rectangles kept {kept}; table {N} x {NP}; built in {t1 - t0:.1f} s")
    print(f"branch and bound: {nodes} boxes, per level {levels}; {t2 - t1:.1f} s")
    print(f"threshold {thr5}, x0 {x0}: unresolved finest boxes {bad}")
    print("CERTIFIED" if bad == 0 else "NOT CERTIFIED")
    return 0 if bad == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
