"""Check the root inequalities independently, enumerating by product variable m."""

import csv
from math import isqrt
from pathlib import Path


def falling(x):
    return x * (x - 1) if x >= 2 else 0


def local(d, k, r, b):
    return (
        d * k <= b * d + r * k
        and d * falling(k - b) + k * falling(k - b - 1) <= r * falling(k)
        and k * falling(d - r) + d * falling(d - r - 1) <= b * falling(d)
    )


def allowed(n, r, b):
    return [d for d in range(n) if local(d, n - 1 - d, r, b)]


def rows():
    for m in range(130):
        for r in range(3, isqrt(m * m + 1) + 1):
            b, rem = divmod(m * m + 1, r)
            if rem or b < r:
                continue
            n = r + b + 2 * m + 1
            h = r + m
            s = r + b - 2 * m
            at = allowed(n, r, b)
            after = allowed(n + 1, r, b)
            if at != [h - 1, h, h + 1] or after:
                raise ValueError((r, b, m, at, after))
            if not (n + s == 2 * (r + b) + 1 and r * s == (m - r) ** 2 + 1 and s >= 1):
                raise ValueError((r, b, m, s))
            yield [
                m,
                r,
                b,
                r + 1,
                b + 1,
                n,
                n + 1,
                n + s,
                s,
                h,
                " ".join(map(str, at)),
                len(after),
                int(isqrt(4 * m + 5) ** 2 == 4 * m + 5),
                int(3 * m <= 4 * r + 2),
            ]


if __name__ == "__main__":
    data = list(rows())
    if len(data) != 169:
        raise ValueError("Parameter count mismatch")
    root = Path(__file__).resolve().parent / "receipts"
    root.mkdir(exist_ok=True)
    fields = [
        "m",
        "r",
        "b",
        "red_part",
        "blue_part",
        "N",
        "scalar_test_upper",
        "linear_bound",
        "linear_gap",
        "red_centre",
        "allowed_red_degrees_N",
        "allowed_count_N_plus_1",
        "square_E",
        "earlier_ratio",
    ]
    with (root / "small-rows.csv").open("w", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(fields)
        w.writerows(data)
    print("Admissible products below m=130", len(data))
    print("Outside the earlier ratio", sum(1 - z[-1] for z in data))
    print("Square E rows", sum(z[-2] for z in data))
    print("Number of degree tests", sum(2 * z[5] + 1 for z in data))
    print("Precisely the three adjacent degrees passed at N and none passed at N+1")
