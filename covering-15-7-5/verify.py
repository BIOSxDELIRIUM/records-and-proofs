"""Every 5-subset of 1..15 lies in one of the 186 blocks. usage: python3 verify.py"""
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise SystemExit('run this without -O: its checks are assert statements')

blocks = [tuple(map(int, line.split())) for line in (Path(__file__).resolve().parent / "blocks.txt").read_text().splitlines()]
assert len(blocks) == len(set(blocks)) == 186
assert all(len(b) == 7 and b == tuple(sorted(set(b))) and 1 <= b[0] and b[-1] <= 15 for b in blocks)
covered = {s for b in blocks for s in combinations(b, 5)}
assert covered == set(combinations(range(1, 16), 5))
g = {1: 2, 2: 3, 3: 4, 4: 5, 5: 6, 6: 1, 7: 8, 8: 9, 9: 7, 10: 11, 11: 10, 12: 13, 13: 12, 14: 14, 15: 15}
assert {tuple(sorted(g[x] for x in b)) for b in blocks} == set(blocks)
print(f"OK: 186 blocks cover all {len(covered)} subsets of size 5")
