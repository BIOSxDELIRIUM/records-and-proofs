"""Rigorous planar certificate. Requires only python-flint and certificate.txt.
Run python verify.py. A failed check raises an exception, even under -O.
"""

from math import comb, factorial
from pathlib import Path

from flint import arb, arb_mat, ctx

ctx.prec = 128
SCALE = 10**12
N = 16
SUB = 128
ONE = arb(1)
ZERO = arb(0)
MARGIN = ONE / 2500


def check(condition, *why):
    if not condition:
        raise ArithmeticError(*why)


def up(x):
    # The enclosure endpoints from Arb are exact dyadics.
    return x.upper()


def down(x):
    return x.lower()


def rows():
    prev = 0
    with Path(__file__).with_name("certificate.txt").open() as handle:
        for i, line in enumerate(handle):
            t, *v = map(int, line.split())
            check(len(v) == 36 and prev < t <= 14 * SCALE and min(v) >= 0)
            if i == 0:
                check(max(v) == 0 and t < SCALE // 10)
            check(all(v[j] >= v[j + 6] for j in range(30)))
            check(all(v[j] <= v[j + 1] for j in range(35) if j % 6 != 5))
            prev = t
            yield arb(t) / SCALE, arb_mat(6, 6, [arb(k) / SCALE for k in v])
    check(prev == 14 * SCALE and min(v) == max(v) == 32 * SCALE // 100)


# Multiply the i-th degree-m Bernstein basis function by x^j (1-x)^k
# and write the result in degree N.
def basis(m, j=0, k=0):
    def entry(r, i):
        n = N - m - j - k
        if 0 <= r - i - j <= n:
            return arb(comb(m, i) * comb(n, r - i - j)) / comb(N, r)
        return ZERO

    return arb_mat([[entry(r, i) for i in range(m + 1)] for r in range(N + 1)])


B = basis(5)
X = basis(4, 1)
U = basis(4)
Y = [basis(4, j, 1) for j in range(3)]
DIFF = arb_mat([[5 * ((j == i + 1) - (j == i)) for j in range(6)] for i in range(5)])
POWER = [basis(0, j) for j in range(6)]


def expand(C):
    d = DIFF * C * B.transpose()
    g = B * C * DIFF.transpose()
    return (
        B * C * B.transpose(),
        U * d,
        X * d,
        g * X.transpose(),
        *(g * mat.transpose() for mat in Y),
    )


def at(t):
    e = (-t).exp()
    g1 = 1 - e
    g2 = g1 - t * e
    g3 = g2 - t**2 * e / 2
    g4 = g3 - t**3 * e / 6
    g5 = g4 - t**4 * e / 24
    D = t * t / (24 * g4).sqrt() - 1
    H = 2 * g3 / g2
    check(g5 > 0 and D > 0 and H > 0 and H < t)
    return t, e, g1, g2, H, D, g5 / g4


def bounds(a, b):
    # Endpoints are enclosed individually. Monotone quantities on a
    # subinterval include H, D, g_j, g5/g4 (a truncated mean).
    first = left = at(a)
    R0, E0, mD = arb(1000), ONE, arb(1000)
    mH = v0 = v1 = v2 = slope = ZERO
    for j in range(1, SUB + 1):
        right = at(a + (b - a) * j / SUB)
        l, e, g1, g2, H, D, w = left
        h, f, k1, _k2, J, E, _ = right
        R0 = min(R0, down(l / J))
        E0 = min(E0, down(f))
        mD = min(mD, down(2 * (1 + 1 / E) * w))
        mH = max(mH, up((h / H - 1) * e * h * h / g2))
        v0 = max(v0, up(2 * k1 / D))
        v1 = max(v1, up(6 * e * E))
        v2 = max(v2, up(2 * e * E * E))
        slope = max(slope, up(E / l))
        left = right
    check(R0 > 1 and E0 > 0 and mD > 0)
    _, e, g1, g2, H, D, _ = first
    u = 1 - g1 / a
    v = (1 - 2 * g1 / a + 2 * g2 / (a * a)) / 4
    # F(p)=1-u*p+v*p^2 is positive on [0,2].
    # The test for u-6v+8v^2 gives convexity of p/F(p).
    check(
        v > 0
        and 4 * v < 1
        and u > 4 * v
        and 1 - 2 * u + 4 * v > 0
        and u - 6 * v + 8 * v * v > 0
    )
    G = [ONE / 2] + [
        (H / 2) ** i * (1 + a / 2 - i) / factorial(i) / a for i in range(1, 5)
    ]
    G.append(-((H / 2) ** 5) / 24 / a)
    gain = [sum(G[k] * POWER[k][i, 0] for k in range(6)) for i in range(N + 1)]
    return R0, E0, mD, mH, v0, v1, v2, slope, u, v, gain


def guesses(q, z, r, u, v):
    # Untrusted choices for the two tangents. No floating-point bound
    # from this search participates in the verification.
    q, z, r, u, v = map(float, (q, z, r, u, v))
    k = max(0.5, 0.5 + z / (4 * max(1.0e-20, q)))
    lo, hi = 0.0, 2.0
    for _ in range(33):
        p = (lo + hi) / 2
        test = (
            2 * q * min(k, 1 / p) ** 2
            + r * (1 - v * p * p) / (1 - p * (u - v * p)) ** 2
        )
        if test > 0:
            lo = p
        else:
            hi = p
    return arb(hi), arb(min(k, 1 / hi))


def control(q, z, r, u, v):
    # q is nonnegative and r is nonpositive by the sign checks on
    # input coefficients. Complete a square, then use the tangent
    # to p/F(p). The upper bound is affine separately in z_control,p.
    w, k = guesses(q, z, r, u, v)
    check(w >= 0 and w <= 2)
    F = 1 - u * w + v * w * w
    d = (1 - v * w * w) / (F * F)
    c = r * (w / F - w * d)
    return (
        c
        + max(ZERO, up(2 * q + z - 4 * q * k))
        + 2 * max(ZERO, up(2 * q * k * k + r * d))
    )


def segment(a, b, left, right, index):
    R0, E0, mD, mH, v0, v1, v2, slope, u, v, gain = bounds(a, b)
    delta = right[0] - left[0]
    for t, (q, qx, xqx, yqy, y0, y1, y2) in [(a, left), (b, right)]:
        drift = delta * (t / (b - a)) + q * (2 - t) - xqx * mH - yqy * mD
        z = yqy * mD + y0 * v0 + y1 * (v1 + v2) + y2 * v2
        r = (qx * R0 - xqx) * E0
        for i in range(N + 1):
            for j in range(N + 1):
                value = drift[i, j] + slope * j / N - gain[i]
                value += control(q[i, j], z[i, j], r[i, j], u, v)
                # Linear interpolation of -t q over a time cell.
                value += (b - a) * abs(delta[i, j]) / 4
                check(value < -MARGIN, "residual", index, t, i, j, value)


def main():
    data = rows()
    a, C = next(data)
    left = expand(C)
    for index, (b, C) in enumerate(data, 1):
        right = expand(C)
        segment(a, b, left, right, index)
        a, left = b, right
    print(
        "PASS",
        index,
        "intervals,",
        index * 2 * (N + 1) ** 2,
        "endpoint coefficients, residual below -1/2500.",
    )


if __name__ == "__main__":
    main()
