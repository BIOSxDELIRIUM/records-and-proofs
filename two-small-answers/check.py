#!/usr/bin/env python3
"""python3 check.py     both answers from the definitions, a few seconds, standard library"""
from itertools import combinations


def distances(n, edges):
    near = [[b for e in edges for b in e if v in e and b != v] for v in range(n)]; table = []
    for s in range(n):
        d = {s: 0}; queue = [s]
        for v in queue:
            for w in near[v]:
                if w not in d: d[w] = d[v] + 1; queue.append(w)
        table.append([d[v] for v in range(n)])
    return table


def dimension(n, edges):
    """the least number of vertices such that the distances to them tell all vertices apart: every set is tried"""
    d = distances(n, edges)
    return next((k, s) for k in range(1, n) for s in combinations(range(n), k) if len({tuple(d[a][v] for a in s) for v in range(n)}) == n)


def with_pendants(n, edges, outer): return n + len(outer), edges + [(v, n + i) for i, v in enumerate(outer)]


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


wheel = [(i, (i + 1) % 5) for i in range(5)] + [(i, 5) for i in range(5)]
print('pyramid over a pentagon:', dimension(6, wheel)[0], '-> with pendant edges at the triangle 0 1 5:', dimension(*with_pendants(6, wheel, [0, 1, 5])), '; at the pentagon:', dimension(*with_pendants(6, wheel, [0, 1, 2, 3, 4]))[0])
assert dimension(6, wheel)[0] == 2 and dimension(*with_pendants(6, wheel, [0, 1, 5]))[0] == 3 and dimension(*with_pendants(6, wheel, [0, 1, 2, 3, 4]))[0] == 2
hexagon = [(i, (i + 1) % 6) for i in range(6)] + [(0, 6), (1, 6), (2, 6), (3, 7), (4, 7), (5, 7), (6, 7)]
print('hexagon around two vertices:', dimension(8, hexagon)[0], '-> with pendant edges at the hexagon:', dimension(*with_pendants(8, hexagon, range(6))))
assert dimension(8, hexagon)[0] == 2 and dimension(*with_pendants(8, hexagon, range(6)))[0] == 3

petersen = {(0, 1), (1, 2), (2, 3), (3, 4), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9), (5, 7), (7, 9), (6, 9), (6, 8), (5, 8)}
missing = petersen - {(0, 1), (3, 8)} | {(0, 3), (1, 8)}
for name, holes in (('complement of the Petersen graph', petersen), ('after the switch', missing)):
    cc, cp, mcp = clique_numbers(10, [e for e in combinations(range(10), 2) if e not in holes]); print(f'{name}: cc = {cc[0]}, cp = {cp[0]}, mcp = {mcp[0]}\n   cliques {" ".join(cp[1])}\n   maximal cliques {" ".join(mcp[1])}')
assert (cc[0], cp[0], mcp[0]) == (9, 9, 10)
print('ALL CHECKS PASSED')
