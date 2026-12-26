#!/usr/bin/env python3
"""python3 check.py     the three numbers from the definitions, by exhaustive search, less than a second, standard library"""
from itertools import combinations


def clique_numbers(n, edges):
    edges = sorted(edges); place = {e: i for i, e in enumerate(edges)}; full = (1 << len(edges)) - 1
    cliques = [c for k in range(2, n + 1) for c in combinations(range(n), k) if all(p in place for p in combinations(c, 2))]
    maximal = [c for c in cliques if not any(set(c) < set(d) for d in cliques)]
    mask = lambda c: sum(1 << place[p] for p in combinations(c, 2))

    def least(family, disjoint, k):
        """the least number, at least k, of members of the family that cover all edges (each once, if disjoint): exhaustive"""
        sets = sorted(map(mask, family), key=lambda s: -s.bit_count() if hasattr(s, 'bit_count') else -bin(s).count('1')); size = max(bin(s).count('1') for s in sets)
        def go(done, k):
            left = full & ~done
            if not left: return []
            if k * size < bin(left).count('1'): return None
            best = min(([s for s in sets if s >> i & 1 and not (disjoint and s & done)] for i in range(len(edges)) if left >> i & 1), key=len)
            for s in best:
                rest = go(done | s, k - 1)
                if rest is not None: return [s] + rest
        while (found := go(0, k)) is None: k += 1
        names = {mask(c): c for c in cliques}; return k, [''.join(map(str, names[s])) for s in found]
    cc = least(maximal, False, 1); cp = least(cliques, True, cc[0]); return cc, cp, least(maximal, True, cp[0])


petersen = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 7), (7, 9), (6, 9), (6, 8), (5, 8)}
missing = petersen - {(0, 1), (3, 8)} | {(0, 3), (1, 8)}
for name, holes in (('complement of the Petersen graph', petersen), ('after the switch', missing)):
    cc, cp, mcp = clique_numbers(10, [e for e in combinations(range(10), 2) if e not in holes]); print(f'{name}: cc = {cc[0]}, cp = {cp[0]}, mcp = {mcp[0]}\n   cliques {" ".join(cp[1])}\n   maximal cliques {" ".join(mcp[1])}')
assert (cc[0], cp[0], mcp[0]) == (9, 9, 10)
print('ALL CHECKS PASSED')
