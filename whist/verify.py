#!/usr/bin/env python3
"""python3 verify.py        plays the first five tournaments of tournaments.json out, round by round, and checks the definition directly (about 15 seconds)
   python3 verify.py all    p = 3329 as well (a minute or two)

In tournaments.json a table is [a, b, c, d]: a and c are partners and sit North-South, b and d are partners and sit East-West.
Round 0 consists of the listed tables and of their products with the powers of the multiplier; round j adds j to every player, modulo p."""
import json, os, sys

T = {int(p): w for p, w in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'tournaments.json'))).items()}


def play(p, w):
    first = [[pow(w['multiplier'], h, p) * x % p for x in t] for h in range(w['copies']) for t in w['tables']]
    assert p % 4 == 1 and len(first) == (p - 1) // 4
    partner, first_kind, second_kind, order = (bytearray(p * p) for _ in range(4))
    for j in range(p):
        present = bytearray(p)
        for t in first:
            a, b, c, d = ((x + j) % p for x in t)
            for x in (a, b, c, d): present[x] += 1
            for x, y in ((a, c), (c, a), (b, d), (d, b)): partner[x * p + y] += 1
            for x, y in ((a, b), (b, a), (c, d), (d, c)): first_kind[x * p + y] += 1    # North and East, South and West
            for x, y in ((a, d), (d, a), (b, c), (c, b)): second_kind[x * p + y] += 1   # North and West, South and East
            for x, y in ((a, b), (a, d), (c, b), (c, d)): order[x * p + y] += 1         # x sits North-South against y
        assert present[j] == 0 and all(present[x] == 1 for x in range(p) if x != j), 'a round must seat everybody but player j once'
    for name, seen in (('partners', partner), ('opponents of the first kind', first_kind), ('opponents of the second kind', second_kind), ('North-South against East-West', order)):
        assert all(seen[x * p + y] == (x != y) for x in range(p) for y in range(p)), name
    print(f'p = {p}: {p} rounds of {len(first)} tables; every two players are partners once, opponents of each kind once, and each sits North-South against the other once')


for p, w in T.items():
    if p < 2000 or 'all' in sys.argv: play(p, w)
print('ALL CHECKS PASSED')
