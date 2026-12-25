"""max over pairs of <x,y>/(|x||y|) <= new_cosine < old_cosine, in exact rationals. usage: python3 verify.py"""
import csv, math
from fractions import Fraction
from pathlib import Path

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

here, bad = Path(__file__).resolve().parent, 0
rows = list(csv.DictReader(open(here / "list.csv")))
for row in rows:
    pts = [[Fraction(t) for t in line.split(",")] for line in (here / row["file"]).read_text().split()]
    assert len(pts) == int(row["N"]) and all(len(p) == int(row["d"]) for p in pts)
    den = math.lcm(*(x.denominator for p in pts for x in p))
    ints = [[x.numerator * (den // x.denominator) for x in p] for p in pts]
    norm = [sum(v * v for v in p) for p in ints]
    c, old = Fraction(row["new_cosine"]), Fraction(row["old_cosine"])
    ok = c < old
    for i in range(len(ints)):
        for j in range(i + 1, len(ints)):
            s = sum(a * b for a, b in zip(ints[i], ints[j]))
            if s > 0 and s * s * c.denominator ** 2 > c.numerator ** 2 * norm[i] * norm[j]:
                ok = False
    bad += not ok
    print("OK " if ok else "BAD", row["d"], row["N"], row["new_cosine"])
print(f"checked {len(rows)}, refused {bad}")
raise SystemExit(1 if bad else 0)
