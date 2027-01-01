"""A second check of Lemma 5.1 using only integers from the Python standard library.
All unlabelled scaled numbers are integers in units 1/P. Spatial Bernstein
coefficients also carry the positive integer factor den(i,j).
"""

from math import comb, factorial, isqrt
from pathlib import Path

P = 10**36
T = 10**12
N = 16
M = 128
W = 10**12


def require(ok, *why):
    if not ok:
        raise ArithmeticError(*why)


def ceil(n, d):
    require(d > 0)
    return -((-n) // d)


def gamma_data(t):
    # t is exact on the fixed grid. Consecutive odd/even partial sums
    # enclose exp(-t/16) by the alternating series test. Propagate
    # term bounds in units 1/P with floor and ceiling at every step.
    require(0 < t <= 14 * P)
    lo = hi = L = H = P
    for i in range(1, 45):
        lo = (lo * t) // (16 * i * P)
        hi = ceil(hi * t, 16 * i * P)
        if i % 2:
            L -= hi
            H -= lo
        else:
            if i < 44:
                L += lo
            H += hi
    require(L > 0)
    for _ in range(4):
        L = L * L // P
        H = ceil(H * H, P)
    # g_j = 1 - exp(-t) sum_{i=0}^{j-1} t^i/i!
    g = [None]
    num = den = 1
    for i in range(5):
        if i:
            den *= P * i
            num = num * P * i + t**i
        g.append((P - ceil(H * num, den), P - L * num // den))
        require(g[-1][0] > 0)
    hmin = 2 * P * g[3][0] // g[2][1]
    hmax = ceil(2 * P * g[3][1], g[2][0])
    dmin = t * t // (isqrt(24 * P * g[4][1]) + 1) - P
    dmax = ceil(t * t, isqrt(24 * P * g[4][0])) - P
    require(0 < hmin <= hmax < t and 0 < dmin <= dmax)
    return t, L, H, g, hmin, hmax, dmin, dmax


def constants(a, b):
    require((b - a) % M == 0)
    first = old = gamma_data(a)
    R = E = md = 1000 * P
    mh = A = B = C = slope = 0
    for j in range(1, M + 1):
        new = gamma_data(a + (b - a) * j // M)
        l, _, e, g, h, _, d, _ = old
        r, f, _, k, _, J, _, D = new
        R = min(R, P * l // J)
        E = min(E, f)
        md = min(md, 2 * P * (P + D) * g[5][0] // (D * g[4][1]))
        mh = max(mh, ceil((r - h) * e * r * r, h * g[2][0] * P))
        A = max(A, ceil(2 * P * k[1][1], d))
        B = max(B, ceil(6 * e * D, P))
        C = max(C, ceil(2 * e * D * D, P * P))
        slope = max(slope, ceil(P * D, l))
        old = new
    require(R > P and E > 0 and md > 0)
    _, _, _, g, h, _, _, _ = first
    # Use an upper polynomial for F_a, lowering u and raising v.
    u = P - ceil(P * g[1][1], a)
    v = ceil(P * a * a - 2 * P * g[1][0] * a + 2 * P * P * g[2][1], 4 * a * a)
    require(
        0 < 4 * v < P
        and u > 4 * v
        and P - 2 * u + 4 * v > 0
        and (u - 6 * v) * P + 8 * v * v > 0
    )
    # Lower coefficients of (truncated exp(x*h/2)*(1+a/2-x*h/2)-1)/a
    # in degree N. Here h is the LOWER approximation to H(a).
    G = []
    for i in range(N + 1):
        val = P // 2
        for j in range(1, min(i, 5) + 1):
            c = 2 * P + a - 2 * j * P if j <= 4 else -10 * P
            val += (P * comb(i, j) * h**j * c) // (
                comb(N, j) * (2 * P) ** j * 2 * a * factorial(j)
            )
        G.append(val)
    return R, E, md, mh, A, B, C, slope, u, v, G


def choose(m, i):
    return comb(m, i) if 0 <= i <= m else 0


# Form each spatial polynomial directly in homogeneous variables
# (X,Xbar,Y,Ybar) with X+Xbar=Y+Ybar=1. No interval arithmetic
# or approximations are needed for the degree elevations.
def elevate(data, m, n, i, j, dx=0, dy=0, dybar=0):
    return sum(
        data[r][s]
        * comb(m, r)
        * comb(n, s)
        * choose(N - m - dx, i - r - dx)
        * choose(N - n - dy - dybar, j - s - dy)
        for r in range(m + 1)
        for s in range(n + 1)
    )


def expanded(A):
    DX = [[5 * (A[r + 1][s] - A[r][s]) for s in range(6)] for r in range(5)]
    DY = [[5 * (A[r][s + 1] - A[r][s]) for s in range(5)] for r in range(6)]
    require(max(map(max, DX)) <= 0 and min(map(min, DY)) >= 0 and min(map(min, A)) >= 0)
    out = []
    for i in range(N + 1):
        for j in range(N + 1):
            q = elevate(A, 5, 5, i, j)
            x = elevate(DX, 4, 5, i, j)
            xx = elevate(DX, 4, 5, i, j, dx=1)
            yy = elevate(DY, 5, 4, i, j, dy=1)
            y = [elevate(DY, 5, 4, i, j, dy=k, dybar=1) for k in range(3)]
            require(q >= 0 and x <= xx <= 0 and yy >= 0 and min(y) >= 0)
            out.append((q, x, xx, yy, *y))
    return out


def upper(q, z, r, u, v):
    # Upper bound on (2q+z)z_control-2q*z_control^2/p + r*p/F(p).
    # The knots for completing the square and for tangency are guessed
    # by integer bisection. Their quality affects only tightness.
    require(q >= 0 and z >= 0 and r <= 0)
    low = 0
    high = 2 * W
    while high - low > 1:
        j = (high + low) // 2
        F = P * W * W - u * j * W + v * j * j
        B = (P * W * W - v * j * j) * P * W * W
        if q == 0:
            positive = False
        elif (2 * q + z) * j > 4 * q * W:
            positive = 2 * q * W * W * F * F + r * B * j * j > 0
        else:
            positive = (2 * q + z) ** 2 * F * F + 8 * q * r * B > 0
        if positive:
            low = j
        else:
            high = j
    j = high
    k = min(W * W // j, (2 * q + z) * W // (4 * q)) if q else 0
    require(0 <= j <= 2 * W)
    # w=j/W and square parameter k/W. F is the numerator with
    # denominator P*W^2. f'(w)=B/F^2 and f(w)=j*P*W/F.
    F = P * W * W - u * j * W + v * j * j
    B = (P * W * W - v * j * j) * P * W * W
    c = ceil(r * j * (P * W * W * F - B), W * F * F)
    d = max(0, 2 * q + z - (4 * q * k) // W)
    e = max(0, ceil(2 * q * k * k * F * F + r * B * W * W, W * W * F * F))
    return c + d + 2 * e


def run():
    last = None
    a = 0
    worst = -P
    for index, line in enumerate(
        Path(__file__).with_name("certificate.txt").read_text().splitlines()
    ):
        t, *coeff = map(int, line.split())
        b = t * (P // T)
        require(len(coeff) == 36 and 0 < b <= 14 * P)
        curr = expanded([coeff[j : j + 6] for j in range(0, 36, 6)])
        if last is None:
            require(b < P // 10 and min(coeff) == max(coeff) == 0)
        else:
            require(a < b)
            R, E, md, mh, A, B, C, slope, u, v, G = constants(a, b)
            for idx, (low, high) in enumerate(zip(last, curr)):
                i, j = divmod(idx, N + 1)
                den = T * comb(N, i) * comb(N, j)
                delta = high[0] - low[0]
                extra = ceil((b - a) * abs(delta), 4)
                gain = ceil(den * slope * j, N) - den * G[i]
                for time, (q, x, xx, yy, y0, y1, y2) in [(a, low), (b, high)]:
                    c = (
                        ceil(P * time * delta, b - a)
                        + (2 * P - time) * q
                        - mh * xx
                        - md * yy
                    )
                    z = md * yy + A * y0 + (B + C) * y1 + C * y2
                    r = ceil((R * x - P * xx) * E, P)
                    total = c + extra + gain + upper(q * P, z, r, u, v)
                    require(2500 * total < -P * den, index, i, j, total)
                    worst = max(worst, ceil(total, den))
        a, last = b, curr
    require(a == 14 * P and min(coeff) == max(coeff) == 32 * T // 100)
    print(
        "PASS, integer arithmetic,",
        index,
        "intervals. Upper bound in units of 1e-6:",
        ceil(worst, 10**30),
    )


if __name__ == "__main__":
    run()
