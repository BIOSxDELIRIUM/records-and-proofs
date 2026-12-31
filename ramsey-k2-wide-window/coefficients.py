"""Propose coefficients for every r>=3, t>=2, m=r+t<130 with r|(t²+1).
Lean's Sweep module independently checks coverage and every necessary test.
The Python program has no role in soundness.
"""

from collections import Counter
from math import isqrt
from pathlib import Path


def cap(n, d, p):
    def margin(x):
        z = x * (d - 2) // (n - x) if x < n else n * p
        return z, 2 * z * x * (d - 2) - z * (z + 1) * (n - x) - p * x * (x - 1)

    lo, hi = 0, n
    while hi - lo > 1:
        x = (lo + hi) // 2
        if margin(x)[1] > 0:
            hi = x
        else:
            lo = x
    z, v = margin(hi)
    if v <= 0:
        raise ValueError((n, d, p))
    return hi - 1, z


def together(n, d, p, cap):
    best = 0
    for x in range(cap + 1):
        for k in range(x + 1):
            w = d * x - 2 * (x - k)
            z = w // (n - x)
            if 2 * z * w <= p * x * (x - 1) + z * (z + 1) * (n - x):
                best = max(best, x + 2 * k)
    return best


def cell(t, r):
    m = t + r
    s = (t * t + 1) // r
    b = r + 2 * t + s
    n = 4 * m + s + 1
    q = b - r
    E = 4 * m + 5
    e = 1 if (E - 8 + 2 * (s - 1) - 1 + 2 * q + 2) % 8 == 0 else -1
    a, zA = cap(n, m + b + 1, b)
    c, zC = cap(n, m + r + 1, r)

    def check(P, M):
        U = P + M
        W = a + c
        if U <= 2 * m and W + 4 <= m:
            return "narrow"
        if (
            r * U <= (m + 1) * (t - 2)
            and r * (P + c) <= m * (t - 2)
            and r * W < (t - 1) * (t - 2)
        ):
            return "imbalanced"
        if U <= 3 * m + 2 and (
            n % 2 or (isqrt(E) ** 2 != E and W + (P if e == 1 else M) < n)
        ):
            return "trace"

    P, M = 3 * a, 3 * c
    phase = 0
    if not check(P, M):
        P = together(n, m + b + 1, b, a)
        phase = 1
    if not check(P, M):
        M = together(n, m + r + 1, r, c)
        phase = 2
    if not check(P, M):
        raise ValueError((t, r))
    return [a, c, zA, zC, P, M, isqrt(E)], phase, check(P, M)


def cells():
    for t in range(2, 130):
        L = []
        for r in range(3, 130 - t):
            if (t * t + 1) % r:
                continue
            L.append((r, *cell(t, r)))
        if L:
            yield t, L


def source():
    table = [
        "import Linear",
        "",
        "namespace BiRamsey.Adaptive",
        "",
        "/- Proposed integer coefficients for m < 130. Every successful use of",
        "   a table entry is checked by reduction in the Lean kernel. -/",
        "def early (t r : Nat) : Certificate :=",
        "  match t with",
    ]
    cnt = Counter()
    for t, L in cells():
        vals = []
        for r, coeff, depth, route in L:
            cnt[(depth, route)] += 1
            vals.append((r, "⟨" + ",".join(map(str, coeff)) + "⟩"))
        line = f"  | {t} => "
        for r, data in vals[:-1]:
            line += f"if r={r} then {data} else "
        table.append(line + vals[-1][1])
    table += ["  | _ => ⟨0,0,0,0,0,0,0⟩", "", "end BiRamsey.Adaptive"]
    print(sum(cnt.values()), dict(cnt))
    return "\n".join(table) + "\n"


if __name__ == "__main__":
    data = source() + "\n"
    official = Path(__file__).resolve().parent / "Early.lean"
    if data != official.read_text():
        raise ValueError("Coefficient generator disagrees with Early.lean")
    print("Matched Early.lean exactly")
