"""Recompute the two sum colourings from residue lists, using Python sets."""

from collections import Counter
from itertools import combinations
from pathlib import Path

seeds = [
    (5, 10, 7, 143892097, [0, 7, 9, 10, 11, 12, 15, 16, 17, 20, 23, 27]),
    (5, 13, 8, 9314770983, [0, 1, 2, 5, 13, 18, 20, 21, 24, 25, 27, 29, 33]),
]


def build(n, S):
    return [{j for j in range(n) if i != j and (i + j) % n in S} for i in range(n)]


def inspect(red):
    n = len(red)
    V = set(range(n))
    if any(
        i in row or not row <= V or any(i not in red[j] for j in row)
        for i, row in enumerate(red)
    ):
        raise ValueError("The red graph must be simple and undirected")
    blue = [V - row - {i} for i, row in enumerate(red)]
    return [
        (i, j, int(j in red[i]), len(red[i] & red[j]), len(blue[i] & blue[j]))
        for i, j in combinations(range(n), 2)
    ]


def accepts(rows, n, r, b):
    return len(rows) == n * (n - 1) // 2 and all(
        x <= r and y <= b for _, _, _, x, y in rows
    )


def analyse(r, b, m, expected, items):
    n = r + b + 2 * m
    V = set(range(n))
    S = set(items)
    if (
        r * b != m * m + 1
        or len(S) != r + m
        or not S <= V
        or sum(1 << x for x in S) != expected
    ):
        raise ValueError("Wrong parameters or seed")
    overlap = [len(S & {(x + d) % n for x in S}) for d in range(1, n)]
    if max(overlap) > r or sum(r - a for a in overlap) != m + 1:
        raise ValueError("Wrong shift profile")
    red = build(n, S)
    rows = inspect(red)
    if not accepts(rows, n, r, b):
        raise ValueError("A common-neighbour cap failed")
    print(
        "Order",
        n,
        "mask",
        expected,
        "edges",
        sum(map(len, red)) // 2,
        "distinct pairs",
        len(rows),
    )
    print("Red degrees", sorted(Counter(map(len, red)).items()))
    print("Overlaps for shifts 1 through floor(n/2)", overlap[: n // 2])
    print(
        "Maximum red and blue codegrees",
        max(v[3] for v in rows),
        max(v[4] for v in rows),
    )
    out = Path(__file__).resolve().parent / "receipts"
    out.mkdir(exist_ok=True)
    data = "i,j,red_edge,red_common,blue_common\n" + "".join(
        ",".join(map(str, row)) + "\n" for row in rows
    )
    (out / f"pairs{n}.csv").write_text(data)
    lost = 0
    for i, j in combinations(range(n), 2):
        alt = [set(row) for row in red]
        alt[i] ^= {j}
        alt[j] ^= {i}
        if not accepts(inspect(alt), n, r, b):
            lost += 1
    print("Single-edge flips violating a cap", lost, "of", len(rows))
    # Preserve set size and exchange exactly one member with a nonmember.
    bad = 0
    for x in S:
        for y in V - S:
            trial = S - {x} | {y}
            if any(len(trial & {(z + d) % n for z in trial}) > r for d in range(1, n)):
                bad += 1
    print(
        "One-residue substitutions failing the sufficient test",
        bad,
        "of",
        len(S) * (n - len(S)),
    )
    if not lost or not bad:
        raise ValueError("Mutation controls did not detect an error")


if __name__ == "__main__":
    for params in seeds:
        analyse(*params)
