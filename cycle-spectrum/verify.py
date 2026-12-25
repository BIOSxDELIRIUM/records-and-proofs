#!/usr/bin/env python3
"""The last eight cases of the cycle spectrum of 2-factorizations of K_v (Grannell and Rosa, 1999). Standard library, from the definition only."""
import copy, json
from pathlib import Path
if not __debug__: raise SystemExit("run without -O: the checks are assertions")

def cycles(v, factors):       # number of cycles of a 2-factorization of K_v given as lists of cycles, or None if it is not one
    seen = set()
    for f in factors:
        if sorted(x for c in f for x in c) != list(range(v)) or min(map(len, f)) < 3: return None      # disjoint cycles through all points
        for c in f:
            for a, b in zip(c, c[1:] + c[:1]):
                e = (min(a, b), max(a, b))
                if e in seen: return None
                seen.add(e)
    return sum(map(len, factors)) if len(seen) == v * (v - 1) // 2 else None

data = json.load(open(Path(__file__).with_name("factorizations.json")))
assert list(map(int, data)) == [23, 25, 29, 31, 33, 35, 37, 39]
for v, factors in data.items():
    v = int(v); M = (v - 1) // 2 * (v // 3)
    assert len(factors) == (v - 1) // 2 and cycles(v, factors) == M - 1
    bad = copy.deepcopy(factors); c = bad[0][0]; c[0], bad[0][1][0] = bad[0][1][0], c[0]
    assert cycles(v, bad) is None and cycles(v, factors[1:]) is None and cycles(v, factors[1:] + [factors[1]]) is None    # spoiled copies are refused
    short = min(factors, key=len)
    print(f"K_{v}: {len(factors)} 2-factors with {M - 1} = M_{v} - 1 cycles; one factor has the cycle lengths {sorted(map(len, short))}")

# K_33 with 47 cycles of length 8: shifts of a starter over the residues modulo 32 and the point 32 (infinity), two of them replaced
data = json.load(open(Path(__file__).with_name("eight-cycles-33.json"))); start = data["starter"]
shifts = [[[x if x == 32 else (x + t) % 32 for x in c] for c in start] for t in range(16)]
eight = lambda factors: sum(len(c) == 8 for f in factors for c in f)
assert cycles(33, shifts) and len(shifts) == 16 and eight(shifts) == 48
final = [data["instead_of_shift_0"]] + shifts[1:8] + [data["instead_of_shift_8"]] + shifts[9:]
assert cycles(33, final) and len(final) == 16 and eight(final) == 47 and cycles(33, final[:8] + shifts[8:]) is None
print("K_33: a 2-factorization with 48 cycles of length 8 and one with 47")
print("ALL CHECKS PASSED")
